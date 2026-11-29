#!/usr/bin/env python3
"""Strongly polynomial least fixed points of max-coupled nonnegative Mobius networks.

Each vertex v takes x_v = max(floor_v, max over edges e: u -> v of E_e(x_u)), where
E_e(y) = min(cap_e, max(floor_e, T_e(y))) clamps a nonnegative Mobius map T_e (no clamp by
default).  The least fixed point in [0, oo]^V is computed without policy iteration: a positivity
reduction, a decision oracle "x*_v <= xi" by n rounds of backward residual relaxation, and
Megiddo's parametric search over that oracle.  The number of exact operations is polynomial in
the numbers of vertices and edges alone.  A mirror pass computes greatest fixed points of
min-coupled networks.
"""

from __future__ import annotations

import json
import math
import sys
from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass
from enum import Enum
from fractions import Fraction
from pathlib import Path
from typing import Any

from max_coupled_networks import (DEMOS, INF, ZERO, Mobius, Number, Surd, compare, edge_map,
                                  nonnegative, sign, sign_surd)


class Bound(Enum):
    """Residual values outside [0, oo]."""

    NONE = "none"  # sup of the empty set: no y in [0, oo] has T(y) <= z
    ALL = "all"    # inf of the empty set: no y in [0, oo] has T(y) >= z


NEG, TOP = Bound.NONE, Bound.ALL


def compare_extended(first: Any, second: Any) -> int:
    """Order NEG < finite values < INF < TOP."""
    def rank(value: Any) -> int:
        return 0 if value is NEG else 3 if value is TOP else 2 if value is INF else 1
    if rank(first) != rank(second) or rank(first) != 1:
        return (rank(first) > rank(second)) - (rank(first) < rank(second))
    return compare(first, second)


def apply_matrix(a: Fraction, b: Fraction, c: Fraction, d: Fraction, value: Surd) -> Surd:
    """(a*value + b)/(c*value + d) for arbitrary rationals; the denominator must not vanish."""
    top_p, top_q = a * value.p + b, a * value.q
    bottom_p, bottom_q = c * value.p + d, c * value.q
    if bottom_q == 0:
        return Surd.make(top_p / bottom_p, top_q / bottom_p, value.r)
    norm = bottom_p * bottom_p - bottom_q * bottom_q * value.r
    return Surd.make((top_p * bottom_p - top_q * bottom_q * value.r) / norm,
                     (top_q * bottom_p - top_p * bottom_q) / norm, value.r)


def at_infinity(mapping: Mobius) -> Number:
    """T(oo), the continuous extension."""
    if mapping.c > 0:
        return Surd(mapping.a / mapping.c)
    return INF if mapping.a > 0 else Surd(mapping.b / mapping.d)


def threshold(holonomy: Mobius) -> Number:
    """pi(h) = inf{t > 0 : h(t) <= t}, with inf of the empty set oo.

    For t > 0, h(t) > t exactly when t < pi(h), and pi(h) is a fixed point when 0 < pi(h) < oo.
    """
    alpha, beta, gamma, delta = holonomy.a, holonomy.b, holonomy.c, holonomy.d
    if beta > 0:
        if gamma > 0:
            return Surd.make((alpha - delta) / (2 * gamma), 1 / (2 * gamma),
                             (alpha - delta) ** 2 + 4 * beta * gamma)
        return Surd(beta / (delta - alpha)) if alpha < delta else INF
    if alpha > delta:
        return Surd((alpha - delta) / gamma) if gamma > 0 else INF
    return ZERO


# --- Networks ------------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class Edge:
    source: int
    target: int
    mapping: Mobius
    name: str
    floor: Fraction = Fraction(0)
    cap: Fraction | None = None  # None: no cap.

    def __call__(self, value: Number) -> Number:
        image = self.mapping(value)
        if compare(image, Surd(self.floor)) < 0:
            image = Surd(self.floor)
        if self.cap is not None and compare(image, Surd(self.cap)) > 0:
            image = Surd(self.cap)
        return image

    def at_zero(self) -> Fraction:
        value = max(self.floor, self.mapping.b / self.mapping.d)
        return value if self.cap is None else min(self.cap, value)

    def positive_on_positives(self) -> bool:
        """E(y) > 0 for y > 0 (all-or-nothing for subhomogeneous maps)."""
        return (self.cap is None or self.cap > 0) and (
            self.floor > 0 or self.mapping.b > 0 or self.mapping.a > 0)

    def residual(self, value: Any) -> Any:
        """E#(z) = sup{y in [0, oo] : E(y) <= z}; NEG when no y qualifies."""
        if value is INF or value is NEG:
            return value
        if self.cap is not None and compare(value, Surd(self.cap)) >= 0:
            return INF
        m = self.mapping
        if compare(value, Surd(max(self.floor, m.b / m.d))) < 0:
            return NEG
        if compare(value, at_infinity(m)) >= 0:
            return INF
        # Here T is strictly increasing and T(0) <= z < T(oo): invert it.
        return apply_matrix(m.d, -m.b, -m.c, m.a, value)


def parse_cap(value: Any) -> Fraction | None:
    return None if value in (None, "infinity") else nonnegative(value)


class Network:
    def __init__(self, vertices: Sequence[str], edges: Iterable[Edge],
                 floors: Sequence[Fraction]):
        self.vertices = list(vertices)
        self.edges = list(edges)
        self.floors = list(floors)
        self.incoming: list[list[int]] = [[] for _ in self.vertices]
        self.outgoing: list[list[int]] = [[] for _ in self.vertices]
        for index, edge in enumerate(self.edges):
            self.incoming[edge.target].append(index)
            self.outgoing[edge.source].append(index)

    @classmethod
    def from_json(cls, request: Mapping[str, Any]) -> Network:
        names = list(request.get("vertices", []))
        for edge in request["edges"]:
            for end in (edge["source"], edge["target"]):
                if end not in names:
                    names.append(end)
        position = {name: index for index, name in enumerate(names)}
        floors = [Fraction(0)] * len(names)
        for name, value in request.get("floors", {}).items():
            floors[position[name]] = nonnegative(value)
        edges = [Edge(position[e["source"]], position[e["target"]], edge_map(e),
                      str(e.get("id", index)), nonnegative(e.get("floor", 0)),
                      parse_cap(e.get("cap")))
                 for index, e in enumerate(request["edges"])]
        return cls(names, edges, floors)

    def bellman(self, values: Sequence[Number]) -> list[Number]:
        result: list[Number] = []
        for vertex, incoming in enumerate(self.incoming):
            best: Number = Surd(self.floors[vertex])
            for index in incoming:
                candidate = self.edges[index](values[self.edges[index].source])
                if compare(candidate, best) > 0:
                    best = candidate
            result.append(best)
        return result


@dataclass(slots=True)
class Stats:
    oracle_calls: int = 0
    residual_evaluations: int = 0  # Numeric residuals inside oracle calls.
    comparisons: int = 0           # Symbolic comparisons in the parametric runs.
    critical_points: int = 0
    # With track_fields set, record how numbers arise: critical points must be p + q sqrt(r)
    # with rational p, q, r, and every value inside an oracle call at a level p + q sqrt(D)
    # must lie in Q(sqrt(D)) (rational when the level is rational).
    track_fields: bool = False
    surds_checked: int = 0
    field_violations: int = 0
    largest_bits: int = 0               # Of any numerator or denominator met while tracking.
    denominator_roots_inside: int = 0   # Zeros of a bound's denominator inside (lo, hi).


def bit_size(value: Surd) -> int:
    return max(max(abs(x.numerator).bit_length(), x.denominator.bit_length())
               for x in (value.p, value.q, value.r))


def is_quadratic_surd(value: Any) -> bool:
    """value = p + q*sqrt(r) with rational p, q and rational r >= 0."""
    return (isinstance(value, Surd) and all(isinstance(x, Fraction)
                                            for x in (value.p, value.q, value.r))
            and value.r >= 0)


def record_field(stats: Stats | None, level: Any, values: Iterable[Any]) -> None:
    if stats is None or not stats.track_fields:
        return
    for value in values:
        if isinstance(value, Surd):
            stats.surds_checked += 1
            stats.largest_bits = max(stats.largest_bits, bit_size(value))
            if not is_quadratic_surd(value) or (value.q != 0 and (
                    not isinstance(level, Surd) or level.q == 0 or value.r != level.r)):
                stats.field_violations += 1


# --- Positivity reduction ------------------------------------------------------------------


def positive_support(network: Network) -> list[int]:
    """P = {v : x*_v > 0}, the closure of the positive floors and constants under positive edges."""
    positive = [floor > 0 for floor in network.floors]
    for edge in network.edges:
        if edge.at_zero() > 0:
            positive[edge.target] = True
    stack = [v for v, flag in enumerate(positive) if flag]
    while stack:
        vertex = stack.pop()
        for index in network.outgoing[vertex]:
            edge = network.edges[index]
            if not positive[edge.target] and edge.positive_on_positives():
                positive[edge.target] = True
                stack.append(edge.target)
    return [v for v, flag in enumerate(positive) if flag]


def reduce_positive(network: Network) -> tuple[Network, list[int]]:
    """Restrict to P; an edge entering P from outside becomes the floor E_e(0)."""
    kept = positive_support(network)
    position = {v: i for i, v in enumerate(kept)}
    floors = [network.floors[v] for v in kept]
    edges = []
    for edge in network.edges:
        if edge.target not in position:
            continue
        if edge.source in position:
            edges.append(Edge(position[edge.source], position[edge.target], edge.mapping,
                              edge.name, edge.floor, edge.cap))
        else:
            target = position[edge.target]
            floors[target] = max(floors[target], edge.at_zero())
    return Network([network.vertices[v] for v in kept], edges, floors), kept


# --- The decision oracle -------------------------------------------------------------------


def oracle(network: Network, vertex: int, level: Number, stats: Stats | None = None) -> bool:
    """Decide x*_vertex <= level on a network whose least fixed point is positive everywhere.

    Backward residual relaxation from the bound `level` at `vertex`: the answer is yes exactly
    when the bounds stabilize within n rounds and dominate the floors.
    """
    if stats is not None:
        stats.oracle_calls += 1
    if level is INF:
        return True
    n = len(network.vertices)
    bound: list[Any] = [INF] * n
    bound[vertex] = level
    for _ in range(n):
        new = list(bound)
        for edge in network.edges:
            candidate = edge.residual(bound[edge.target])
            if stats is not None:
                stats.residual_evaluations += 1
            if compare_extended(candidate, new[edge.source]) < 0:
                new[edge.source] = candidate
        record_field(stats, level, new)
        if any(value is NEG for value in new):
            return False
        if all(compare_extended(x, y) == 0 for x, y in zip(new, bound)):
            return all(compare_extended(Surd(f), x) <= 0 for f, x in zip(network.floors, bound))
        bound = new
    return False


# --- Parametric search ---------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class Fractional:
    """xi -> (al*xi + be)/(ga*xi + de), with coprime integer coefficients."""

    al: Fraction
    be: Fraction
    ga: Fraction
    de: Fraction

    @classmethod
    def make(cls, al: Any, be: Any, ga: Any, de: Any) -> Fractional:
        entries = [Fraction(x) for x in (al, be, ga, de)]
        scale = math.lcm(*(x.denominator for x in entries))
        integers = [int(x * scale) for x in entries]
        divisor = math.gcd(*integers) or 1
        return cls(*(Fraction(x, divisor) for x in integers))


def constant(value: Fraction) -> Fractional:
    return Fractional.make(0, value, 0, 1)


IDENTITY = Fractional.make(1, 0, 0, 1)


def roots(a: Fraction, b: Fraction, c: Fraction) -> list[Surd]:
    """Real roots of a*x^2 + b*x + c (none for the zero polynomial)."""
    if a == 0:
        return [] if b == 0 else [Surd(-c / b)]
    discriminant = b * b - 4 * a * c
    if discriminant < 0:
        return []
    if discriminant == 0:
        return [Surd(-b / (2 * a))]
    return [Surd.make(-b / (2 * a), s / (2 * a), discriminant) for s in (-1, 1)]


def sign_left_of(poly: tuple[Fraction, Fraction, Fraction], point: Number) -> int:
    """Sign of a*x^2 + b*x + c just below `point` (for large x when point is INF).

    P(t - eps) = P(t) - eps P'(t) + eps^2 P''(t)/2: the first nonzero of P(t), -P'(t), P''(t).
    """
    a, b, c = poly
    if point is INF:
        return sign(a) if a != 0 else sign(b) if b != 0 else sign(c)
    p, q, r = point.p, point.q, point.r
    for u, s in ((a * (p * p + q * q * r) + b * p + c, 2 * a * p * q + b * q),
                 (-(2 * a * p + b), -(2 * a * q)),
                 (2 * a, Fraction(0))):
        value = sign_surd(u, s, r)
        if value != 0:
            return value
    return 0


class ParametricSearch:
    """Run the oracle on the unknown level xi = x*_v, resolving each comparison numerically.

    Invariant: oracle(lo) is no and oracle(hi) is yes, so lo < x*_v <= hi.
    """

    def __init__(self, network: Network, vertex: int, stats: Stats):
        self.network, self.vertex, self.stats = network, vertex, stats
        self.lo: Number = ZERO
        self.hi: Number = INF
        self.answers: dict[tuple[Fraction, Fraction, Fraction], bool] = {}

    def ask(self, point: Surd) -> bool:
        return oracle(self.network, self.vertex, point, self.stats)

    def resolve(self, point: Surd) -> None:
        if self.stats.track_fields:
            self.stats.surds_checked += 1
            if not is_quadratic_surd(point):
                self.stats.field_violations += 1
            self.stats.largest_bits = max(self.stats.largest_bits, bit_size(point))
        if compare(self.lo, point) < 0 and compare(point, self.hi) < 0:
            self.stats.critical_points += 1
            key = (point.p, point.q, point.r)
            if key not in self.answers:
                self.answers[key] = self.ask(point)
            if self.answers[key]:
                self.hi = point
            else:
                self.lo = point

    def sign(self, f: Fractional, g: Fractional) -> int:
        """Sign of f(xi) - g(xi), constant on (lo, hi) once the critical points are resolved."""
        self.stats.comparisons += 1
        a = f.al * g.ga - g.al * f.ga
        b = f.al * g.de + f.be * g.ga - g.al * f.de - g.be * f.ga
        c = f.be * g.de - g.be * f.de
        # Every bound has a positive denominator on (lo, hi), so the denominators' zeros lie
        # outside it and only the at most two roots of the numerator matter (d = 2).  The
        # zeros are still passed to resolve, which ignores points outside (lo, hi).
        for point in roots(Fraction(0), f.ga, f.de) + roots(Fraction(0), g.ga, g.de):
            if compare(self.lo, point) < 0 and compare(point, self.hi) < 0:
                self.stats.denominator_roots_inside += 1
            self.resolve(point)
        for point in roots(a, b, c):
            self.resolve(point)
        if a == b == c == 0:
            return 0
        zero = Fraction(0)
        return (sign_left_of((a, b, c), self.hi) * sign_left_of((zero, f.ga, f.de), self.hi)
                * sign_left_of((zero, g.ga, g.de), self.hi))

    def smaller(self, first: Any, second: Any) -> Any:
        if first is NEG or second is NEG:
            return NEG
        if first is INF:
            return second
        if second is INF:
            return first
        return first if self.sign(first, second) <= 0 else second

    def residual(self, edge: Edge, f: Any) -> Any:
        if f is INF or f is NEG:
            return f
        if edge.cap is not None and self.sign(f, constant(edge.cap)) >= 0:
            return INF
        m = edge.mapping
        if self.sign(f, constant(max(edge.floor, m.b / m.d))) < 0:
            return NEG
        if m.a == 0 or (m.c > 0 and self.sign(f, constant(m.a / m.c)) >= 0):
            return INF
        return Fractional.make(m.d * f.al - m.b * f.ga, m.d * f.be - m.b * f.de,
                               -m.c * f.al + m.a * f.ga, -m.c * f.be + m.a * f.de)

    def same(self, first: Any, second: Any) -> bool:
        if not isinstance(first, Fractional) or not isinstance(second, Fractional):
            return first is second
        return self.sign(first, second) == 0

    def run(self) -> Number:
        network, n = self.network, len(self.network.vertices)
        bound: list[Any] = [INF] * n
        bound[self.vertex] = IDENTITY
        outcome = False
        for _ in range(n):
            new = list(bound)
            for edge in network.edges:
                new[edge.source] = self.smaller(new[edge.source],
                                                self.residual(edge, bound[edge.target]))
            if any(value is NEG for value in new):
                break
            if all(self.same(x, y) for x, y in zip(new, bound)):
                outcome = all(value is INF or self.sign(constant(floor), value) <= 0
                              for floor, value in zip(network.floors, bound))
                break
            bound = new
        # The oracle's answer is constant on (lo, hi); "yes" would put x*_v at or below lo.
        if outcome:
            raise RuntimeError("parametric run answered yes on (lo, hi)")
        return self.hi


@dataclass(slots=True)
class Solution:
    values: list[Number]
    stats: Stats


def solve(network: Network, stats: Stats | None = None) -> Solution:
    """Least fixed point in [0, oo]^V: x*_v = 0 off the positive support, hi of a search on it.

    Each vertex has its own search over the rational data of the reduced network; no search
    reads another vertex's value.
    """
    stats = stats if stats is not None else Stats()
    reduced, kept = reduce_positive(network)
    values: list[Number] = [ZERO] * len(network.vertices)
    for index, vertex in enumerate(kept):
        values[vertex] = ParametricSearch(reduced, index, stats).run()
    return Solution(values, stats)


# --- Mirror: greatest fixed points of min-coupled networks ---------------------------------


def left_residual(mapping: Mobius, value: Any) -> Any:
    """T_flat(z) = inf{y in [0, oo] : T(y) >= z}; TOP when no y qualifies."""
    if value is TOP:
        return TOP
    if value is INF:
        return INF if at_infinity(mapping) is INF else TOP
    if compare(value, Surd(mapping.b / mapping.d)) <= 0:
        return ZERO
    if mapping.a * mapping.d == mapping.b * mapping.c:  # Constant map.
        return TOP
    if mapping.c > 0:
        position = compare(value, Surd(mapping.a / mapping.c))
        if position > 0:
            return TOP
        if position == 0:
            return INF
    return apply_matrix(mapping.d, -mapping.b, -mapping.c, mapping.a, value)


class MinNetwork:
    """x_w = min(ceiling_w, min over edges e: v -> w of T_e(x_v)); ceilings may be INF."""

    def __init__(self, vertices: Sequence[str], edges: Iterable[Edge],
                 ceilings: Sequence[Number]):
        self.vertices = list(vertices)
        self.edges = list(edges)
        self.ceilings = list(ceilings)

    @classmethod
    def from_json(cls, request: Mapping[str, Any]) -> MinNetwork:
        network = Network.from_json({**request, "floors": {}})
        if any(e.floor or e.cap is not None for e in network.edges):
            raise ValueError("edge clamps are supported for max-coupled networks only")
        ceilings: list[Number] = [INF] * len(network.vertices)
        position = {name: index for index, name in enumerate(network.vertices)}
        for name, value in request.get("ceilings", {}).items():
            cap = parse_cap(value)
            ceilings[position[name]] = INF if cap is None else Surd(cap)
        return cls(network.vertices, network.edges, ceilings)

    def bellman(self, values: Sequence[Number]) -> list[Number]:
        result = list(self.ceilings)
        for edge in self.edges:
            candidate = edge.mapping(values[edge.source])
            if compare(candidate, result[edge.target]) < 0:
                result[edge.target] = candidate
        return result


def reduce_finite(network: MinNetwork) -> tuple[MinNetwork, list[int]]:
    """I = {w : x_w = oo} is the largest set of uncapped vertices fed only from I by unbounded
    edges.  Restrict to the rest; an edge from I becomes the ceiling T_e(oo)."""
    infinite = {w for w, c in enumerate(network.ceilings) if c is INF}
    changed = True
    while changed:
        changed = False
        for edge in network.edges:
            if edge.target in infinite and (edge.source not in infinite
                                            or at_infinity(edge.mapping) is not INF):
                infinite.discard(edge.target)
                changed = True
    kept = [w for w in range(len(network.vertices)) if w not in infinite]
    position = {w: i for i, w in enumerate(kept)}
    ceilings = [network.ceilings[w] for w in kept]
    edges = []
    for edge in network.edges:
        if edge.target not in position:
            continue
        if edge.source in position:
            edges.append(Edge(position[edge.source], position[edge.target], edge.mapping,
                              edge.name))
        elif at_infinity(edge.mapping) is not INF:
            top = at_infinity(edge.mapping)
            target = position[edge.target]
            if compare(top, ceilings[target]) < 0:
                ceilings[target] = top
    return MinNetwork([network.vertices[w] for w in kept], edges, ceilings), kept


def oracle_min(network: MinNetwork, vertex: int, level: Number,
               stats: Stats | None = None) -> bool:
    """Decide x_vertex >= level on a network whose greatest fixed point is finite everywhere."""
    if stats is not None:
        stats.oracle_calls += 1
    if level is INF:
        return False
    n = len(network.vertices)
    bound: list[Any] = [ZERO] * n
    bound[vertex] = level
    for _ in range(n):
        new = list(bound)
        for edge in network.edges:
            candidate = left_residual(edge.mapping, bound[edge.target])
            if compare_extended(candidate, new[edge.source]) > 0:
                new[edge.source] = candidate
        record_field(stats, level, new)
        if any(compare_extended(x, c) > 0 for x, c in zip(new, network.ceilings)):
            return False
        if all(compare_extended(x, y) == 0 for x, y in zip(new, bound)):
            return True
        bound = new
    return False


class MinParametricSearch(ParametricSearch):
    """The mirror search: oracle(lo) is yes and oracle(hi) is no, so lo <= x_v < hi."""

    def ask(self, point: Surd) -> bool:
        return not oracle_min(self.network, self.vertex, point, self.stats)

    def larger(self, first: Any, second: Any) -> Any:
        if first is TOP or second is TOP:
            return TOP
        if first is INF or second is INF:
            return INF
        return first if self.sign(first, second) >= 0 else second

    def left_residual(self, mapping: Mobius, f: Any) -> Any:
        if f is TOP or f is INF:
            return left_residual(mapping, f)
        if self.sign(f, constant(mapping.b / mapping.d)) <= 0:
            return constant(Fraction(0))
        if mapping.a * mapping.d == mapping.b * mapping.c:
            return TOP
        if mapping.c > 0:
            position = self.sign(f, constant(mapping.a / mapping.c))
            if position > 0:
                return TOP
            if position == 0:
                return INF
        m = mapping
        return Fractional.make(m.d * f.al - m.b * f.ga, m.d * f.be - m.b * f.de,
                               -m.c * f.al + m.a * f.ga, -m.c * f.be + m.a * f.de)

    def below(self, value: Any, ceiling: Number) -> bool:
        if value is TOP:
            return False
        if ceiling is INF:
            return True
        if value is INF:
            return False
        return self.sign(value, constant(ceiling.p)) <= 0

    def run(self) -> Number:
        network, n = self.network, len(self.network.vertices)
        bound: list[Any] = [constant(Fraction(0))] * n
        bound[self.vertex] = IDENTITY
        outcome = False
        for _ in range(n):
            new = list(bound)
            for edge in network.edges:
                new[edge.source] = self.larger(new[edge.source],
                                               self.left_residual(edge.mapping,
                                                                  bound[edge.target]))
            if not all(self.below(x, c) for x, c in zip(new, network.ceilings)):
                break
            if all(self.same(x, y) for x, y in zip(new, bound)):
                outcome = True
                break
            bound = new
        # "Yes" (x_v >= xi) on (lo, hi) would put x_v at or above hi.
        if outcome:
            raise RuntimeError("mirror parametric run answered yes on (lo, hi)")
        return self.lo


def solve_min(network: MinNetwork, stats: Stats | None = None) -> Solution:
    """Greatest fixed point of a min-coupled network in [0, oo]^V."""
    stats = stats if stats is not None else Stats()
    reduced, kept = reduce_finite(network)
    values: list[Number] = [INF] * len(network.vertices)
    for index, vertex in enumerate(kept):
        values[vertex] = MinParametricSearch(reduced, index, stats).run()
    return Solution(values, stats)


# --- Examples and reporting ----------------------------------------------------------------

EXAMPLES: dict[str, dict[str, Any]] = {
    **DEMOS,
    "capped outage": {
        "vertices": ["drift", "tracker", "logger"],
        "edges": [
            {"id": "drift->drift", "source": "drift", "target": "drift",
             "riccati": [1, "1/4", None], "cap": 5},
            {"id": "drift->tracker", "source": "drift", "target": "tracker",
             "riccati": [2, 1, 3]},
            {"id": "tracker->logger", "source": "tracker", "target": "logger",
             "riccati": [2, 0, None]},
        ],
    },
    "min-coupled probe": {
        "coupling": "min",
        "vertices": ["hub", "probe"],
        "ceilings": {"probe": 2},
        "edges": [
            {"id": "hub->hub", "source": "hub", "target": "hub", "riccati": [2, 1, 3]},
            {"id": "hub->probe", "source": "hub", "target": "probe", "riccati": [1, 1, None]},
        ],
    },
}


def canonical(value: Surd) -> Surd:
    """The same number with sqrt of an integer whose small square factors are pulled out."""
    if value.q == 0:
        return value
    radicand = value.r.numerator * value.r.denominator
    outside = Fraction(1, value.r.denominator)
    factor = 2
    while factor <= 10_000 and factor * factor <= radicand:
        while radicand % (factor * factor) == 0:
            radicand //= factor * factor
            outside *= factor
        factor += 1
    return Surd(value.p, value.q * outside, Fraction(radicand))


def show(value: Number) -> dict[str, str]:
    if value is INF:
        return {"exact": "infinity", "approx": "inf"}
    return {"exact": str(canonical(value)), "approx": value.decimal()}


def run_request(request: Mapping[str, Any]) -> dict[str, Any]:
    if request.get("coupling", "max") == "min":
        network: Network | MinNetwork = MinNetwork.from_json(request)
        solution = solve_min(network)  # type: ignore[arg-type]
        kind = "greatest fixed point"
    else:
        network = Network.from_json(request)
        solution = solve(network)
        kind = "least fixed point"
    return {
        "fixed point": kind,
        "values": {name: show(v) for name, v in zip(network.vertices, solution.values)},
        "oracle_calls": solution.stats.oracle_calls,
        "critical_points": solution.stats.critical_points,
        "comparisons": solution.stats.comparisons,
    }


def main() -> None:
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    if len(sys.argv) > 2 or sys.argv[1:] == ["--help"]:
        print("usage: python3 strongly_polynomial_networks.py [network.json | -]")
        return
    if len(sys.argv) == 1:
        for name, request in EXAMPLES.items():
            print(f"# {name}")
            print(json.dumps(run_request(request)))
        return
    request = (json.load(sys.stdin) if sys.argv[1] == "-" else
               json.loads(Path(sys.argv[1]).read_text()))
    print(json.dumps(run_request(request), indent=2))


if __name__ == "__main__":
    main()
