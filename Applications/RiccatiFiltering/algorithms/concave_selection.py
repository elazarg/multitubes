#!/usr/bin/env python3
"""Which fixed point of a max-coupled network of concave maps is a stable equilibrium.

Each vertex v takes x_v = max(floor_v, max over edges e: u -> v of f_e(x_u)), where every edge
map f_e is a continuous, concave, nondecreasing self-map of [0, oo) from a small vocabulary of
families with rational parameters (square root, saturating exponential, logarithm, Hill with
exponent at most one, nonnegative Mobius, affine, minimum of affine pieces). The script computes
the least fixed point x*, the activation generators as seeded raised majorants, the greatest
finite fixed point y_max as their join, and the class of y_max from the gains of the closed
walks inside its zero set: exponentially stable (all gains below one), asymptotically but not
exponentially stable (largest gain exactly one) or unstable (a gain above one). Every other
finite fixed point is unstable. Optionally it lists all finite fixed points with their classes.

Zero sets, gains, the hypothesis NR0 and all classifications are exact (rational arithmetic and
combinatorics). Positive values are computed in 50-digit decimals and certified by their
Bellman residual; see the tolerances below and the note concave-selection.md.
"""

from __future__ import annotations

import json
import math
import sys
from collections import deque
from collections.abc import Iterator, Mapping, Sequence
from dataclasses import dataclass, field
from decimal import Decimal, getcontext
from fractions import Fraction
from pathlib import Path
from typing import Any

from max_coupled_networks import strong_components
from stable_equilibrium import Verdict, cycle_test, heaviest_cycle

PREC = 50
getcontext().prec = PREC
INF = math.inf                    # exact gains, slopes and limits at infinity
DINF = Decimal("Infinity")        # decimal values
ONE = Decimal(1)

# Tolerances, all relative to max(1, |value|):
TOL_IMPROVE = Decimal(10) ** -42  # policy improvement: switch only on a gain above this
TOL_FIX = Decimal(10) ** -40      # certificate: Bellman residual of every reported fixed point
TOL_TIGHT = Decimal(10) ** -35    # numeric multiplier test: an edge is tight within this
TOL_ONE = Decimal(10) ** -30      # numeric multiplier test: products within this of 1 count as 1
TOL_SAME = Decimal(10) ** -30     # two computed fixed points are the same within this
MAX_ROUNDS = 10_000               # policy iteration rounds before giving up


def dec(q: Fraction) -> Decimal:
    return Decimal(q.numerator) / Decimal(q.denominator)


def rational(value: Any) -> Fraction:
    return Fraction(str(value))


def scale(value: Decimal) -> Decimal:
    return max(ONE, abs(value))


# ----------------------------------------------------------------------------- edge families

class EdgeMap:
    """A continuous, concave, nondecreasing self-map of [0, oo) with rational parameters.

    Attributes, all exact: zero_pres (f(0) = 0), zero_map (f = 0), slope0 (right derivative at
    0, a Fraction or INF; for a zero-preserving map this is its gain), init_linear (f is linear
    on some [0, eps]), asym (limiting slope at infinity), top (limit at infinity, the value at
    oo), holder (an exponent alpha with f(x) - f(0) = O(x^alpha) at 0). Evaluation: f / fD in
    floats / decimals, dR, dL / dRD, dLD one-sided derivatives (left ones for x > 0), and
    delta_at(y), a float function d -> f(y + d) - f(y) without cancellation, used by the
    checker's simulation in deviation coordinates.
    """

    kind = "?"
    init_linear = False
    holder = Fraction(1)

    def setup(self, value0: Fraction) -> None:
        self.value0 = value0
        self.value0f, self.value0D = float(value0), dec(value0)
        self.zero_pres = value0 == 0
        self.topD = DINF if self.top == INF else dec(self.top)
        self.gain = (Fraction(0) if self.zero_map else self.slope0) if self.zero_pres else None

    def fD(self, x: Decimal) -> Decimal:
        if x == 0:
            return self.value0D
        if x.is_infinite():
            return self.topD
        return self._fD(x)

    def f(self, x: float) -> float:
        return self.value0f if x <= 0 else self._f(x)

    def dLD(self, x: Decimal) -> Decimal:
        return self.dRD(x)

    def dL(self, x: float) -> float:
        return self.dR(x)

    def spec(self) -> dict[str, Any]:
        return {self.kind: [str(p) if not isinstance(p, tuple) else [str(q) for q in p]
                            for p in self.params()]}

    def __repr__(self) -> str:
        return f"{self.kind}{tuple(str(p) for p in self.params())}"


def _check(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


class Sqrt(EdgeMap):
    """a (sqrt(x + s^2) - s) + b, a, s, b >= 0; s = 0 gives a sqrt(x) + b, infinite slope at 0."""

    kind = "sqrt"

    def __init__(self, a: Any, s: Any, b: Any = 0) -> None:
        self.a, self.s, self.b = rational(a), rational(s), rational(b)
        _check(min(self.a, self.s, self.b) >= 0, "sqrt needs a, s, b >= 0")
        self.af, self.sf, self.bf = float(self.a), float(self.s), float(self.b)
        self.aD, self.sD, self.bD = dec(self.a), dec(self.s), dec(self.b)
        self.zero_map = self.a == 0 and self.b == 0
        self.slope0 = Fraction(0) if self.a == 0 else INF if self.s == 0 else self.a / (2 * self.s)
        self.asym, self.top = Fraction(0), (INF if self.a > 0 else self.b)
        self.holder = Fraction(1, 2) if self.s == 0 and self.a > 0 else Fraction(1)
        self.setup(self.b)

    def params(self) -> tuple:
        return (self.a, self.s, self.b)

    def _f(self, x: float) -> float:
        return self.af * x / (math.sqrt(x + self.sf * self.sf) + self.sf) + self.bf

    def _fD(self, x: Decimal) -> Decimal:
        return self.aD * x / ((x + self.sD * self.sD).sqrt() + self.sD) + self.bD

    def dR(self, x: float) -> float:
        if x <= 0 and self.s == 0:
            return INF if self.a > 0 else 0.0
        return self.af / (2 * math.sqrt(x + self.sf * self.sf))

    def dRD(self, x: Decimal) -> Decimal:
        root = (x + self.sD * self.sD).sqrt()
        return (DINF if self.a > 0 else Decimal(0)) if root == 0 else self.aD / (2 * root)

    def delta_at(self, y: Decimal):
        yf, a, s2 = float(y), self.af, self.sf * self.sf
        r0 = math.sqrt(yf + s2)
        if r0 == 0.0:
            return lambda d: a * math.sqrt(d) if d > 0 else 0.0
        return lambda d: a * d / (math.sqrt(max(yf + d + s2, 0.0)) + r0)


class Exp(EdgeMap):
    """a (1 - exp(-k x)) + b, a, k, b >= 0: saturating at a + b, gain a k."""

    kind = "exp"

    def __init__(self, a: Any, k: Any, b: Any = 0) -> None:
        self.a, self.k, self.b = rational(a), rational(k), rational(b)
        _check(min(self.a, self.k, self.b) >= 0, "exp needs a, k, b >= 0")
        self.af, self.kf, self.bf = float(self.a), float(self.k), float(self.b)
        self.aD, self.kD, self.bD = dec(self.a), dec(self.k), dec(self.b)
        self.zero_map = (self.a == 0 or self.k == 0) and self.b == 0
        self.slope0, self.asym, self.top = self.a * self.k, Fraction(0), self.a + self.b
        self.setup(self.b)

    def params(self) -> tuple:
        return (self.a, self.k, self.b)

    def _f(self, x: float) -> float:
        return -self.af * math.expm1(-self.kf * x) + self.bf

    def _fD(self, x: Decimal) -> Decimal:
        return self.aD * (1 - (-self.kD * x).exp()) + self.bD

    def dR(self, x: float) -> float:
        return self.af * self.kf * math.exp(-self.kf * x)

    def dRD(self, x: Decimal) -> Decimal:
        return self.aD * self.kD * (-self.kD * x).exp()

    def delta_at(self, y: Decimal):
        c, k = self.af * math.exp(-self.kf * float(y)), self.kf
        return lambda d: -c * math.expm1(-k * d)


class Log(EdgeMap):
    """a log(1 + k x) + b, a, k, b >= 0: unbounded, gain a k."""

    kind = "log"

    def __init__(self, a: Any, k: Any, b: Any = 0) -> None:
        self.a, self.k, self.b = rational(a), rational(k), rational(b)
        _check(min(self.a, self.k, self.b) >= 0, "log needs a, k, b >= 0")
        self.af, self.kf, self.bf = float(self.a), float(self.k), float(self.b)
        self.aD, self.kD, self.bD = dec(self.a), dec(self.k), dec(self.b)
        self.zero_map = (self.a == 0 or self.k == 0) and self.b == 0
        self.slope0, self.asym = self.a * self.k, Fraction(0)
        self.top = INF if self.a * self.k > 0 else self.b
        self.setup(self.b)

    def params(self) -> tuple:
        return (self.a, self.k, self.b)

    def _f(self, x: float) -> float:
        return self.af * math.log1p(self.kf * x) + self.bf

    def _fD(self, x: Decimal) -> Decimal:
        return self.aD * (1 + self.kD * x).ln() + self.bD

    def dR(self, x: float) -> float:
        return self.af * self.kf / (1 + self.kf * x)

    def dRD(self, x: Decimal) -> Decimal:
        return self.aD * self.kD / (1 + self.kD * x)

    def delta_at(self, y: Decimal):
        den, a, k = 1 + self.kf * float(y), self.af, self.kf
        return lambda d: a * math.log1p(k * d / den)


class Hill(EdgeMap):
    """a x^h / (K^h + x^h) + b with K > 0, 0 < h <= 1, a, b >= 0; infinite slope at 0 if h < 1."""

    kind = "hill"

    def __init__(self, a: Any, K: Any, h: Any, b: Any = 0) -> None:
        self.a, self.K, self.h, self.b = rational(a), rational(K), rational(h), rational(b)
        _check(self.a >= 0 and self.K > 0 and 0 < self.h <= 1 and self.b >= 0,
               "hill needs a, b >= 0, K > 0 and 0 < h <= 1")
        self.af, self.Kf, self.hf, self.bf = (float(v) for v in (self.a, self.K, self.h, self.b))
        self.Khf = self.Kf ** self.hf
        self.aD, self.KD, self.hD, self.bD = (dec(v) for v in (self.a, self.K, self.h, self.b))
        self.KhD = self.KD if self.h == 1 else (self.hD * self.KD.ln()).exp()
        self.zero_map = self.a == 0 and self.b == 0
        self.slope0 = Fraction(0) if self.a == 0 else self.a / self.K if self.h == 1 else INF
        self.asym, self.top = Fraction(0), self.a + self.b
        self.holder = self.h if self.a > 0 else Fraction(1)
        self.setup(self.b)

    def params(self) -> tuple:
        return (self.a, self.K, self.h, self.b)

    def _powD(self, x: Decimal) -> Decimal:
        return x if self.h == 1 else (self.hD * x.ln()).exp()

    def _f(self, x: float) -> float:
        u = x ** self.hf
        return self.af * u / (self.Khf + u) + self.bf

    def _fD(self, x: Decimal) -> Decimal:
        u = self._powD(x)
        return self.aD * u / (self.KhD + u) + self.bD

    def dR(self, x: float) -> float:
        if x <= 0:
            return 0.0 if self.a == 0 else INF if self.h < 1 else self.af / self.Kf
        u = x ** self.hf
        return self.af * self.hf * self.Khf * u / x / (self.Khf + u) ** 2

    def dRD(self, x: Decimal) -> Decimal:
        if x <= 0:
            return Decimal(0) if self.a == 0 else DINF if self.h < 1 else self.aD / self.KD
        u = self._powD(x)
        return self.aD * self.hD * self.KhD * u / x / (self.KhD + u) ** 2

    def delta_at(self, y: Decimal):
        a, Kh, h, yf = self.af, self.Khf, self.hf, float(y)
        if yf <= 0:
            return lambda d: a * d ** h / (Kh + d ** h) if d > 0 else 0.0
        u0 = float(self._powD(y))

        def change(d: float) -> float:
            if d <= -yf:
                return -a * u0 / (Kh + u0)
            du = u0 * math.expm1(h * math.log1p(d / yf))
            return a * Kh * du / ((Kh + u0 + du) * (Kh + u0))
        return change


class Mobius(EdgeMap):
    """(a x + b) / (c x + d) with a, b, c >= 0, d > 0 and a d >= b c."""

    kind = "mobius"

    def __init__(self, a: Any, b: Any, c: Any, d: Any) -> None:
        self.a, self.b, self.c, self.d = (rational(v) for v in (a, b, c, d))
        _check(min(self.a, self.b, self.c) >= 0 and self.d > 0
               and self.a * self.d >= self.b * self.c,
               "mobius needs a, b, c >= 0, d > 0 and a d >= b c")
        self.af, self.bf, self.cf, self.df = (float(v) for v in (self.a, self.b, self.c, self.d))
        self.aD, self.bD, self.cD, self.dD = (dec(v) for v in (self.a, self.b, self.c, self.d))
        self.det = self.a * self.d - self.b * self.c
        self.detf, self.detD = float(self.det), dec(self.det)
        self.zero_map = self.a == 0 and self.b == 0
        self.slope0 = self.det / self.d ** 2
        self.asym = self.a / self.d if self.c == 0 else Fraction(0)
        self.top = (self.a / self.c if self.c > 0 else INF if self.a > 0 else self.b / self.d)
        self.init_linear = self.b == 0 and self.c == 0
        self.setup(self.b / self.d)

    def params(self) -> tuple:
        return (self.a, self.b, self.c, self.d)

    def _f(self, x: float) -> float:
        return (self.af * x + self.bf) / (self.cf * x + self.df)

    def _fD(self, x: Decimal) -> Decimal:
        return (self.aD * x + self.bD) / (self.cD * x + self.dD)

    def dR(self, x: float) -> float:
        return self.detf / (self.cf * x + self.df) ** 2

    def dRD(self, x: Decimal) -> Decimal:
        return self.detD / (self.cD * x + self.dD) ** 2

    def delta_at(self, y: Decimal):
        yf, c, d, det = float(y), self.cf, self.df, self.detf
        den0 = c * yf + d
        return lambda e: det * e / ((c * (yf + e) + d) * den0)


class Affine(EdgeMap):
    """a x + b with a, b >= 0."""

    kind = "affine"

    def __init__(self, a: Any, b: Any = 0) -> None:
        self.a, self.b = rational(a), rational(b)
        _check(self.a >= 0 and self.b >= 0, "affine needs a, b >= 0")
        self.af, self.bf, self.aD, self.bD = float(self.a), float(self.b), dec(self.a), dec(self.b)
        self.zero_map = self.a == 0 and self.b == 0
        self.slope0, self.asym = self.a, self.a
        self.top = INF if self.a > 0 else self.b
        self.init_linear = self.b == 0
        self.setup(self.b)

    def params(self) -> tuple:
        return (self.a, self.b)

    def _f(self, x: float) -> float:
        return self.af * x + self.bf

    def _fD(self, x: Decimal) -> Decimal:
        return self.aD * x + self.bD

    def dR(self, x: float) -> float:
        return self.af

    def dRD(self, x: Decimal) -> Decimal:
        return self.aD

    def delta_at(self, y: Decimal):
        a = self.af
        return lambda d: a * d


class PiecewiseLinear(EdgeMap):
    """min over pieces of (a_i x + b_i), a_i, b_i >= 0: concave, piecewise linear, nonsmooth."""

    kind = "pl"

    def __init__(self, pieces: Sequence[Sequence[Any]]) -> None:
        self.pieces = [(rational(a), rational(b)) for a, b in pieces]
        _check(bool(self.pieces) and all(a >= 0 and b >= 0 for a, b in self.pieces),
               "pl needs a nonempty list of pieces [a, b] with a, b >= 0")
        self.pf = [(float(a), float(b)) for a, b in self.pieces]
        self.pD = [(dec(a), dec(b)) for a, b in self.pieces]
        low = min(b for _, b in self.pieces)
        self.slope0 = min(a for a, b in self.pieces if b == low)
        self.zero_map = low == 0 and self.slope0 == 0
        self.asym = min(a for a, _ in self.pieces)
        self.top = INF if self.asym > 0 else min(b for a, b in self.pieces if a == 0)
        self.init_linear = low == 0
        self.setup(low)

    def params(self) -> tuple:
        return tuple(self.pieces)

    def spec(self) -> dict[str, Any]:
        return {"pl": [[str(a), str(b)] for a, b in self.pieces]}

    def _f(self, x: float) -> float:
        return min(a * x + b for a, b in self.pf)

    def _fD(self, x: Decimal) -> Decimal:
        return min(a * x + b for a, b in self.pD)

    def _active(self, x: Decimal) -> list[Decimal]:
        value = self.fD(x)
        return [a for a, b in self.pD if a * x + b - value <= TOL_IMPROVE * scale(value)]

    def _activef(self, x: float) -> list[float]:
        value = self.f(x)
        return [a for a, b in self.pf if a * x + b - value <= 1e-12 * max(1.0, abs(value))]

    def dR(self, x: float) -> float:
        return min(self._activef(x))

    def dL(self, x: float) -> float:
        return max(self._activef(x))

    def dRD(self, x: Decimal) -> Decimal:
        return min(self._active(x))

    def dLD(self, x: Decimal) -> Decimal:
        return max(self._active(x))

    def delta_at(self, y: Decimal):
        value = self.fD(y)
        gaps = []
        for (a, b), (af, _) in zip(self.pD, self.pf):
            gap = a * y + b - value
            gaps.append((0.0 if gap <= TOL_IMPROVE * scale(value) else float(gap), af))
        return lambda d: min(g + a * d for g, a in gaps)


def beverton_holt(R: Any, M: Any, q: Any = 0) -> EdgeMap:
    """R x / (1 + x / M) + q, or R x + q without a capacity."""
    R, q = rational(R), rational(q)
    if M is None:
        return Affine(R, q)
    M = rational(M)
    return Mobius(R + q / M, q, 1 / M, 1)


FAMILIES = {"sqrt": Sqrt, "exp": Exp, "log": Log, "hill": Hill, "mobius": Mobius,
            "affine": Affine}


def edge_map(spec: Mapping[str, Any]) -> EdgeMap:
    for key, family in FAMILIES.items():
        if key in spec:
            return family(*spec[key])
    if "pl" in spec:
        return PiecewiseLinear(spec["pl"])
    if "beverton_holt" in spec:
        return beverton_holt(*spec["beverton_holt"])
    raise ValueError(f"edge {spec.get('id')} has no map; use one of "
                     f"{sorted(FAMILIES) + ['pl', 'beverton_holt']}")


# ---------------------------------------------------------------------------------- networks

@dataclass(slots=True)
class Edge:
    source: int
    target: int
    mapping: EdgeMap
    name: str


class Net:
    """Vertices 0..n-1 with names, rational floors and concave edge maps."""

    def __init__(self, names: Sequence[str], floors: Sequence[Any], edges: Sequence[Edge]):
        self.names = list(names)
        self.n = len(self.names)
        self.floors = [rational(x) for x in floors]
        if min(self.floors, default=Fraction(0)) < 0:
            raise ValueError("floors must be nonnegative")
        self.ff = [float(x) for x in self.floors]
        self.fD = [dec(x) for x in self.floors]
        self.edges = list(edges)
        self.incoming: list[list[int]] = [[] for _ in range(self.n)]
        for index, edge in enumerate(self.edges):
            self.incoming[edge.target].append(index)

    @classmethod
    def from_json(cls, request: Mapping[str, Any]) -> "Net":
        names = list(request.get("vertices", []))
        floors_in = request.get("floors", {})

        def vertex(name: str) -> int:
            if name not in names:
                names.append(name)
            return names.index(name)

        edges = []
        for index, spec in enumerate(request.get("edges", [])):
            source, target = vertex(spec["source"]), vertex(spec["target"])
            edges.append(Edge(source, target, edge_map(spec), str(spec.get("id", f"e{index}"))))
        for name in floors_in:
            vertex(name)
        return cls(names, [floors_in.get(name, 0) for name in names], edges)

    def to_json(self) -> dict[str, Any]:
        return {"vertices": self.names,
                "floors": {name: str(x) for name, x in zip(self.names, self.floors) if x},
                "edges": [{"id": e.name, "source": self.names[e.source],
                           "target": self.names[e.target], **e.mapping.spec()}
                          for e in self.edges]}

    def bellman(self, x: Sequence[Decimal]) -> list[Decimal]:
        out = list(self.fD)
        for edge in self.edges:
            value = edge.mapping.fD(x[edge.source])
            if value > out[edge.target]:
                out[edge.target] = value
        return out

    def residual(self, x: Sequence[Decimal]) -> Decimal:
        """max_v |B(x)_v - x_v| / max(1, x_v) over finite coordinates."""
        worst = Decimal(0)
        for v, value in enumerate(self.bellman(x)):
            if not x[v].is_infinite() and not value.is_infinite():
                worst = max(worst, abs(value - x[v]) / scale(x[v]))
            elif value != x[v]:
                return DINF
        return worst

    def reach(self, starts: Sequence[int], allowed: set[int]) -> set[int]:
        """Vertices reached from starts along nonzero edges inside allowed."""
        seen, queue = set(starts), deque(starts)
        while queue:
            v = queue.popleft()
            for edge in self.edges:
                if (edge.source == v and edge.target in allowed and edge.target not in seen
                        and not edge.mapping.zero_map):
                    seen.add(edge.target)
                    queue.append(edge.target)
        return seen


# ------------------------------------------------------------------- least fixed points above

def compose(maps: Sequence[EdgeMap], x: Decimal) -> Decimal:
    for m in maps:
        x = m.fD(x)
    return x


def compose_slope(maps: Sequence[EdgeMap], x: Decimal) -> Decimal:
    """Left derivative of the composite at x > 0 by the chain rule."""
    slopes = []
    for m in maps:
        slopes.append(m.dLD(x) if x > 0 else m.dRD(x))
        x = m.fD(x)
    if any(s == 0 for s in slopes):
        return Decimal(0)
    product = ONE
    for s in slopes:
        product *= s
    return product


def asymptotic_slope(maps: Sequence[EdgeMap]) -> Fraction:
    product = Fraction(1)
    for m in maps:
        product *= m.asym
    return product


def least_root(maps: Sequence[EdgeMap], start: Decimal) -> Decimal:
    """Least t >= start with h(t) = t for the concave composite h, given h(start) >= start.

    If h(start) does not exceed start, that is start. Otherwise g = h - id is concave with
    g(start) > 0: if the limiting slope of h is at least one, g never returns to 0 and the root
    is oo; else g has exactly one zero after start, bracketed by doubling, narrowed by bisection
    and refined by Newton's method from the right with left derivatives (monotone for concave g).
    """
    if start.is_infinite():
        return DINF
    if compose(maps, start) - start <= TOL_IMPROVE * scale(start):
        return start
    if asymptotic_slope(maps) >= 1:
        return DINF
    lo, hi = start, max(2 * start, ONE)
    for _ in range(4000):
        if compose(maps, hi) < hi:
            break
        lo, hi = hi, 2 * hi
    else:
        raise RuntimeError("no upper bracket for a cycle fixed point")
    for _ in range(400):
        if hi - lo <= Decimal(10) ** -12 * scale(hi):
            break
        mid = (lo + hi) / 2
        if compose(maps, mid) >= mid:
            lo = mid
        else:
            hi = mid
    t = hi
    for _ in range(100):
        g = compose(maps, t) - t
        if g >= 0:
            break
        slope = compose_slope(maps, t) - 1
        if slope >= 0 or slope.is_infinite():
            t = (lo + t) / 2
            continue
        new = t - g / slope
        if new < lo:
            new = (lo + t) / 2
        if abs(t - new) <= Decimal(10) ** -45 * scale(t):
            return new
        t = new
    return t


def _evaluate(net: Net, policy: Sequence[int], lower: Sequence[Decimal],
              previous: Sequence[Decimal], switched: set[int]) -> list[Decimal]:
    """Least fixed point above previous of the operator of a policy (a floor or one edge per
    vertex): each cycle of the functional graph takes the least fixed point of its composite
    above its base value, at a switched vertex; trees are propagated."""
    n = net.n
    pred = [None if policy[v] < 0 else net.edges[policy[v]].source for v in range(n)]
    x: list[Decimal | None] = [None] * n
    state = [0] * n
    for start in range(n):
        path, w = [], start
        while w is not None and state[w] == 0:
            state[w] = 1
            path.append(w)
            w = pred[w]
        if w is not None and state[w] == 1:
            forward = path[path.index(w):][::-1]
            bases = [v for v in forward if v in switched]
            base = bases[0] if bases else forward[0]
            i = forward.index(base)
            order = forward[i:] + forward[:i]
            maps = [net.edges[policy[v]].mapping for v in order[1:] + order[:1]]
            value = least_root(maps, previous[base]) if bases else previous[base]
            x[base] = value
            for v, m in zip(order[1:], maps):
                value = m.fD(value)
                x[v] = value
        for q in path:
            state[q] = 2
    for v in range(n):
        stack, w = [], v
        while x[w] is None and pred[w] is not None:
            stack.append(w)
            w = pred[w]
        if x[w] is None:
            x[w] = lower[w]
        while stack:
            q = stack.pop()
            x[q] = net.edges[policy[q]].mapping.fD(x[pred[q]])  # type: ignore[arg-type]
    return x  # type: ignore[return-value]


def least_fixed_point(net: Net, lower: Sequence[Decimal]) -> list[Decimal]:
    """The least fixed point of x -> max(lower, B(x)) by policy iteration in decimals.

    Improvement switches a vertex to an edge whose value exceeds the current one by more than
    TOL_IMPROVE (relative); evaluation is _evaluate. Exact zeros stay exact, because maps that fix
    0 return an exact 0 there, so the zero set of the result is computed without rounding."""
    x, policy = list(lower), [-1] * net.n
    for _ in range(MAX_ROUNDS):
        switched: dict[int, int] = {}
        for v in range(net.n):
            if x[v].is_infinite():
                continue
            best, threshold = None, x[v] + TOL_IMPROVE * scale(x[v])
            for k in net.incoming[v]:
                value = net.edges[k].mapping.fD(x[net.edges[k].source])
                if value > threshold and (best is None or value > best[0]):
                    best = (value, k)
            if best is not None:
                switched[v] = best[1]
        if not switched:
            return x
        for v, k in switched.items():
            policy[v] = k
        x = _evaluate(net, policy, lower, x, set(switched))
    raise RuntimeError("policy iteration did not terminate")


def positive_support(net: Net) -> set[int]:
    """The vertices where x* > 0, exactly: those reached along nonzero edges from a positive
    floor or from the target of an edge with f(0) > 0."""
    starts = [v for v in range(net.n) if net.floors[v] > 0]
    starts += [e.target for e in net.edges if not e.mapping.zero_pres]
    return net.reach(sorted(set(starts)), set(range(net.n)))


# ------------------------------------------------------------------- exact cycle tests

def _cycle_through(arc: tuple[int, int, int], arcs: Sequence[tuple[int, int, int]]) -> list[int]:
    """A cycle (edge indices) through arc, inside the given arcs, by breadth-first search."""
    source, target, index = arc
    back: dict[int, tuple[int, int]] = {target: (-1, -1)}
    queue = deque([target])
    while queue and source not in back:
        v = queue.popleft()
        for s, t, i in arcs:
            if s == v and t not in back:
                back[t] = (s, i)
                queue.append(t)
    path, v = [], source
    while v != target:
        v, i = back[v]
        path.append(i)
    return [index] + path[::-1]


def gain_product(net: Net, cycle: Sequence[int]) -> Fraction | float:
    gains = [net.edges[i].mapping.gain for i in cycle]
    if any(g == 0 for g in gains):
        return Fraction(0)
    if any(g == INF for g in gains):
        return INF
    product = Fraction(1)
    for g in gains:
        product *= g
    return product


def exact_cycle_class(vertices: Sequence[int], arcs: Sequence[tuple[int, int, int]],
                      weight: Mapping[int, Fraction | float], *,
                      degenerate: bool = True) -> Verdict:
    """Whether a cycle of arcs has weight product above one, exactly one, or none, with exact
    weights (Fractions, or INF for an infinite slope at 0). An infinite weight on an arc inside a
    strongly connected component gives a cycle of infinite product; other infinite arcs lie on
    no cycle and are dropped. The rest is multiplicative Bellman-Ford (stable_equilibrium)."""
    components = strong_components(sorted(vertices), arcs)
    where = {v: c for c, members in enumerate(components) for v in members}
    for arc in arcs:
        if weight[arc[2]] == INF and where[arc[0]] == where[arc[1]]:
            inner = [a for a in arcs if where[a[0]] == where[arc[0]] == where[a[1]]]
            return Verdict("unstable", _cycle_through(arc, inner), None)
    finite = [a for a in arcs if weight[a[2]] != INF]
    verdict = cycle_test(vertices, finite, weight, Fraction(1), degenerate)  # type: ignore
    return verdict


def check_nr0(net: Net, cycle_limit: int = 200_000) -> Verdict:
    """NR0: no simple cycle of zero-preserving edges that are linear near 0 has gain product
    exactly 1. Returns status "holds", or "fails" with a witness cycle. Per strongly connected
    component: if every cycle product is below one, or every one above one, it holds; a product
    exactly one at the maximum or at the minimum is found by Bellman-Ford on the critical arcs;
    only components with products on both sides of one are searched cycle by cycle."""
    arcs = [(e.source, e.target, i) for i, e in enumerate(net.edges)
            if e.mapping.zero_pres and e.mapping.init_linear and not e.mapping.zero_map]
    gains = {i: net.edges[i].mapping.gain for _, _, i in arcs}
    for component in strong_components(sorted(range(net.n)), arcs):
        members = set(component)
        inner = [a for a in arcs if a[0] in members and a[1] in members]
        if not inner:
            continue
        top = cycle_test(component, inner, gains, Fraction(1))
        if top.status == "degenerate":
            return Verdict("fails", top.cycle, Fraction(1))
        if top.status == "stable":
            continue
        inverse = {i: 1 / g for i, g in gains.items()}
        bottom = cycle_test(component, inner, inverse, Fraction(1))
        if bottom.status == "degenerate":
            return Verdict("fails", bottom.cycle, Fraction(1))
        if bottom.status == "stable":
            continue
        for count, cycle in enumerate(simple_cycles(component, inner)):
            if count > cycle_limit:
                raise ValueError("NR0 could not be decided within the cycle limit")
            if gain_product(net, cycle) == 1:
                return Verdict("fails", cycle, Fraction(1))
    return Verdict("holds")


def simple_cycles(vertices: Sequence[int],
                  arcs: Sequence[tuple[int, int, int]]) -> Iterator[list[int]]:
    """Each simple cycle once (edge indices), rooted at its least vertex."""
    for base in sorted(vertices):
        stack = [(base, [], {base})]
        while stack:
            v, path, seen = stack.pop()
            for s, t, i in arcs:
                if s != v:
                    continue
                if t == base:
                    yield path + [i]
                elif t > base and t not in seen:
                    stack.append((t, path + [i], seen | {t}))


def zero_set_test(net: Net, zero: Sequence[int], *, gain_one: bool = True) -> Verdict:
    """The class of a finite fixed point from the closed walks inside its zero set Z: their edges
    fix 0, and their gains (slopes at 0) multiply. Status "unstable" (some gain product above
    one), "degenerate" (largest exactly one: asymptotically, not exponentially stable) or
    "stable" (exponentially stable). gain_one=False (gain exactly one ignored) is a deliberately
    wrong variant, kept for the checker's mutation test."""
    members = set(zero)
    arcs = [(e.source, e.target, i) for i, e in enumerate(net.edges)
            if e.source in members and e.target in members and not e.mapping.zero_map]
    for _, _, i in arcs:
        if not net.edges[i].mapping.zero_pres:
            raise ValueError("an edge inside the zero set does not fix 0: not a lax section")
    weight = {i: net.edges[i].mapping.gain for _, _, i in arcs}
    verdict = exact_cycle_class(sorted(members), arcs, weight, degenerate=gain_one)
    if verdict.cycle is not None:
        verdict.product = gain_product(net, verdict.cycle)
    return verdict


def multiplier_test(net: Net, y: Sequence[Decimal], *, slopes_at_point: bool = True) -> Verdict:
    """Numeric cross-check of the class of a finite fixed point by the slope products of its
    tight closed walks: at a source with value 0 the exact right slope at 0, at a positive source
    the left derivative at the point. Tight edges from a positive value to 0 are zero maps, and a
    cycle with slope products of positive arcs never mixes the two kinds, so the zero-set arcs
    are tested exactly and the positive arcs in decimals, with products within TOL_ONE of 1
    counted as 1. slopes_at_point=False (slopes taken at 0) is a deliberately wrong variant, kept
    for the checker's mutation test."""
    exact_arcs, exact_w, approx_arcs, approx_w = [], {}, [], {}
    for i, e in enumerate(net.edges):
        u, v, m = e.source, e.target, e.mapping
        if m.zero_map or abs(m.fD(y[u]) - y[v]) > TOL_TIGHT * scale(y[v]):
            continue
        if y[u] == 0:
            if y[v] == 0:
                exact_arcs.append((u, v, i))
                exact_w[i] = m.gain
            continue  # from 0 to a positive value: on no cycle of positive slopes
        if y[v] == 0:
            continue
        slope = m.dLD(y[u]) if slopes_at_point else m.dRD(Decimal(0))
        if slope != 0:
            approx_arcs.append((u, v, i))
            approx_w[i] = slope
    verdict = exact_cycle_class(sorted(range(net.n)), exact_arcs, exact_w)
    if verdict.status == "unstable":
        return verdict
    infinite = [a for a in approx_arcs if approx_w[a[2]].is_infinite()]
    inflated = {i: w * (1 + TOL_ONE) for i, w in approx_w.items() if not w.is_infinite()}
    components = strong_components(sorted(range(net.n)), approx_arcs)
    for component in components:
        members = set(component)
        inner = [a for a in approx_arcs if a[0] in members and a[1] in members]
        hot = [a for a in inner if a in infinite]
        if hot:
            return Verdict("unstable", _cycle_through(hot[0], inner), DINF)
        if not inner:
            continue
        cycle, _ = heaviest_cycle(component, inner, inflated, ONE)
        if cycle is not None:
            product = ONE
            for i in cycle:
                product *= approx_w[i]
            if product > 1 + TOL_ONE:
                return Verdict("unstable", cycle, product)
            if verdict.status == "stable":
                verdict = Verdict("degenerate", cycle, product)
    return verdict


# ------------------------------------------------------------------------------ selection

@dataclass(slots=True)
class Generator:
    """The least lax section positive on an activation component, a seeded raised majorant."""

    component: list[int]
    cycle: list[int]
    gain: Fraction | float
    seed: Decimal
    values: list[Decimal]
    finite: bool
    reach: set[int]


@dataclass(slots=True)
class Selection:
    status: str  # "finite", "no finite fixed point" or "NR0 fails"
    nr0: Verdict
    least: list[Decimal]
    least_zero: list[int]
    generators: list[Generator] = field(default_factory=list)
    candidate: list[Decimal] | None = None
    candidate_zero: list[int] = field(default_factory=list)
    zero_set: Verdict | None = None
    multiplier: Verdict | None = None
    residuals: dict[str, Decimal] = field(default_factory=dict)


def growth_cycle(net: Net, component: Sequence[int],
                 arcs: Sequence[tuple[int, int, int]]) -> list[int] | None:
    """A closed walk with gain product above one inside a component, or None."""
    members = set(component)
    inner = [a for a in arcs if a[0] in members and a[1] in members]
    if not inner:
        return None
    verdict = exact_cycle_class(component, inner, {i: net.edges[i].mapping.gain
                                                   for _, _, i in inner})
    return verdict.cycle if verdict.status == "unstable" else None


def certified_seed(maps: Sequence[EdgeMap], gain: Fraction | float) -> Decimal:
    """A seed s > 0 with h(s) >= s (1 + margin), margin = min(gain - 1, 1) / 2, found by halving.
    Then h > id on (0, s] (the positive set of h - id is an initial segment), so the raised
    majorant with seed s is the least lax section positive at the base."""
    margin = Decimal("0.5") if gain == INF else dec(min(gain - 1, Fraction(1)) / 2)  # type: ignore
    s = ONE
    for _ in range(4000):
        if compose(maps, s) >= s * (1 + margin):
            return s
        s /= 2
    raise RuntimeError("no seed found below a closed walk of gain above one")


def join(*points: Sequence[Decimal]) -> list[Decimal]:
    return [max(values) for values in zip(*points)]


def analyze(net: Net, *, least_candidate: bool = False) -> Selection:
    """x*, the activation generators, the greatest finite fixed point and its class.

    least_candidate=True (offering x* instead of the greatest finite fixed point) is a
    deliberately wrong variant, kept for the checker's mutation test."""
    nr0 = check_nr0(net)
    positive = positive_support(net)
    least = least_fixed_point(net, net.fD)
    least_zero = sorted(set(range(net.n)) - positive)
    if sorted(v for v in range(net.n) if least[v] == 0) != least_zero:
        raise RuntimeError("the decimal zero set of x* differs from the exact one")
    result = Selection("finite", nr0, least, least_zero)
    if any(value.is_infinite() for value in least):
        result.status = "no finite fixed point"
        return result
    result.residuals["least"] = net.residual(least)
    if nr0.status != "holds":
        result.status = "NR0 fails"
        return result
    zero = set(least_zero)
    arcs = [(e.source, e.target, i) for i, e in enumerate(net.edges)
            if e.source in zero and e.target in zero and not e.mapping.zero_map]
    for component in strong_components(sorted(zero), arcs):
        cycle = growth_cycle(net, component, arcs)
        if cycle is None:
            continue
        base = net.edges[cycle[0]].source
        maps = [net.edges[i].mapping for i in cycle]
        gain = gain_product(net, cycle)
        seed = certified_seed(maps, gain)
        lower = list(net.fD)
        lower[base] = max(lower[base], seed)
        values = least_fixed_point(net, lower)
        finite = not any(value.is_infinite() for value in values)
        reach = net.reach(component, zero)
        if finite:
            support = {v for v in range(net.n) if values[v] > 0}
            if support != positive | reach:
                raise RuntimeError("the decimal support of a generator differs from the exact one")
            result.residuals[f"generator {len(result.generators)}"] = net.residual(values)
        result.generators.append(Generator(sorted(component), cycle, gain, seed, values, finite,
                                           reach))
    chosen = [] if least_candidate else [g for g in result.generators if g.finite]
    result.candidate = join(least, *(g.values for g in chosen))
    result.candidate_zero = sorted(zero - set().union(*(g.reach for g in chosen)))
    if sorted(v for v in range(net.n) if result.candidate[v] == 0) != result.candidate_zero:
        raise RuntimeError("the decimal zero set of the candidate differs from the exact one")
    result.residuals["greatest"] = net.residual(result.candidate)
    for key, value in result.residuals.items():
        if value > TOL_FIX:
            raise RuntimeError(f"residual of {key} is {value:.3e}, above {TOL_FIX:.0e}")
    result.zero_set = zero_set_test(net, result.candidate_zero)
    result.multiplier = multiplier_test(net, result.candidate)
    return result


def finite_fixed_points(net: Net, result: Selection
                        ) -> Iterator[tuple[list[int], list[Decimal], list[int]]]:
    """All finite fixed points as joins of x* with downsets of the finite generators, ordered
    by A_K <= A_K' when K is reached from K'; with polynomial delay. Yields (generator indices,
    values, zero set)."""
    finite = [i for i, g in enumerate(result.generators) if g.finite]
    gens = result.generators
    below = {i: [j for j in finite if j != i and gens[j].component[0] in gens[i].reach]
             for i in finite}
    order = sorted(finite, key=lambda i: len(below[i]))
    chosen: list[int] = []
    zero = set(result.least_zero)

    def extend(position: int) -> Iterator[tuple[list[int], list[Decimal], list[int]]]:
        if position == len(order):
            values = join(result.least, *(gens[i].values for i in chosen))
            covered = set().union(*(gens[i].reach for i in chosen))
            yield sorted(chosen), values, sorted(zero - covered)
            return
        yield from extend(position + 1)
        item = order[position]
        if all(lower in chosen for lower in below[item]):
            chosen.append(item)
            yield from extend(position + 1)
            chosen.pop()

    if result.status == "finite":
        yield from extend(0)


# ---------------------------------------------------------------------------------- report

CLASS_NAMES = {"stable": "exponentially stable",
               "degenerate": "asymptotically stable, not exponentially",
               "unstable": "unstable"}


def show(value: Decimal | Fraction | float | None) -> str | None:
    if value is None:
        return None
    if isinstance(value, Fraction):
        return str(value)
    if value == INF or (isinstance(value, Decimal) and value.is_infinite()):
        return "infinity"
    if value == 0:
        return "0"
    text = f"{Decimal(value):.25g}"
    return text.rstrip("0").rstrip(".") if "." in text and "e" not in text else text


def vector(net: Net, values: Sequence[Decimal]) -> dict[str, str | None]:
    return {name: show(value) for name, value in zip(net.names, values)}


def verdict_report(net: Net, verdict: Verdict) -> dict[str, Any]:
    out: dict[str, Any] = {"class": CLASS_NAMES[verdict.status]}
    if verdict.cycle is not None:
        out["witness"] = {"cycle": [net.edges[i].name for i in verdict.cycle],
                          "product": show(verdict.product)}  # type: ignore[arg-type]
    return out


def report(net: Net, result: Selection, limit: int = 64) -> dict[str, Any]:
    out: dict[str, Any] = {"status": result.status,
                           "least_fixed_point": vector(net, result.least)}
    if result.nr0.status != "holds":
        out["nr0_witness"] = [net.edges[i].name for i in result.nr0.cycle or []]
    if result.status != "finite":
        return out
    out["generators"] = [
        {"component": [net.names[v] for v in g.component],
         "growth_walk": [net.edges[i].name for i in g.cycle], "gain": show(g.gain),
         "seed": show(g.seed), "finite": g.finite,
         "values": vector(net, g.values) if g.finite else None}
        for g in result.generators]
    assert result.candidate is not None and result.zero_set is not None
    out["greatest_finite_fixed_point"] = {
        "values": vector(net, result.candidate),
        "zero_set": [net.names[v] for v in result.candidate_zero],
        "zero_set_test": verdict_report(net, result.zero_set),
        "multiplier_test": verdict_report(net, result.multiplier)}  # type: ignore[arg-type]
    out["stable_equilibrium"] = (vector(net, result.candidate)
                                 if result.zero_set.status != "unstable" else None)
    out["residuals"] = {key: "0" if value == 0 else f"{value:.2e}"
                        for key, value in result.residuals.items()}
    if limit > 0:
        listed, total = [], 0
        for chosen, values, zero in finite_fixed_points(net, result):
            total += 1
            if total <= limit:
                listed.append({"generators": chosen, "values": vector(net, values),
                               **verdict_report(net, zero_set_test(net, zero))})
        out["finite_fixed_points_count"] = total
        out["finite_fixed_points"] = listed
    return out


NORTH = [{"id": "n1->n2", "source": "n1", "target": "n2", "sqrt": [3, 1, 0]},
         {"id": "n2->n1", "source": "n2", "target": "n1", "hill": [6, 2, "1/2"]}]
SOUTH = [{"id": "s1->s2", "source": "s1", "target": "s2", "exp": [4, "1/2", 0]},
         {"id": "s2->s1", "source": "s2", "target": "s1", "log": ["3/2", 1, 0]}]
LINK = [{"id": "n2->s1", "source": "n2", "target": "s1", "mobius": ["1/4", 0, 1, 1]}]
KINKS = [{"id": "a->b", "source": "a", "target": "b", "pl": [["1/2", "1/2"], ["1/8", "7/8"]]},
         {"id": "b->a", "source": "b", "target": "a", "pl": [["1/2", "1/2"], ["1/4", "3/4"]]},
         {"id": "c->c", "source": "c", "target": "c", "pl": [[3, 0], ["1/2", 1]]},
         {"id": "c->a", "source": "c", "target": "a", "pl": [["1/2", 0], [0, "1/2"]]}]

DEMOS: dict[str, dict[str, Any]] = {
    "regions": {"edges": NORTH + SOUTH + LINK},
    "runaway": {"edges": NORTH + SOUTH + LINK + [
        {"id": "weed->weed", "source": "weed", "target": "weed", "affine": [2, 0]}]},
    "log loop": {"edges": [{"id": "loop", "source": "u", "target": "u", "log": [1, 1, 0]}]},
    "dormant gain one": {"floors": {"p": 1}, "edges": [
        {"id": "p->p", "source": "p", "target": "p", "exp": [2, 1, "1/2"]},
        {"id": "q->q", "source": "q", "target": "q", "mobius": [1, 0, 1, 1]}]},
    "kinks": {"edges": KINKS},
    "identity near 0": {"floors": {"u": 1}, "edges": [
        {"id": "loop", "source": "u", "target": "u", "pl": [[1, 0], ["1/2", "1/2"]]}]},
}


def main() -> None:
    arguments = sys.argv[1:]
    limit = 64
    if "--limit" in arguments:
        position = arguments.index("--limit")
        limit = int(arguments[position + 1])
        del arguments[position:position + 2]
    if len(arguments) > 1 or arguments == ["--help"]:
        print("usage: python3 concave_selection.py [network.json | -] [--limit N]")
        return
    if not arguments:
        for name, request in DEMOS.items():
            net = Net.from_json(request)
            print(f"# {name}")
            print(json.dumps(report(net, analyze(net), limit)))
        return
    request = (json.load(sys.stdin) if arguments[0] == "-" else
               json.loads(Path(arguments[0]).read_text()))
    net = Net.from_json(request)
    print(json.dumps(report(net, analyze(net), limit), indent=2))


if __name__ == "__main__":
    main()
