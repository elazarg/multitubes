#!/usr/bin/env python3
"""Independent check of trust_states.py, in probability coordinates throughout.

The checker never uses the odds chart, the generators or the selection theorem. It parses the
trust networks itself and has its own exact arithmetic in quadratic fields. For each network it

* enumerates every policy (direct evidence or one incoming endorsement per agent), takes every
  fixed point in [0, 1] of every policy cycle, propagates, and keeps the vectors satisfying the
  max equation exactly: these are all the self-consistent states;
* confirms by exact substitution every state the solver lists, and compares the sets, the
  count, the least state and the greatest state without certainty;
* classifies each state by brute force on its linearization in probability coordinates (largest
  derivative product over simple cycles of tight endorsements among uncertain agents; and, among
  certain agents, whether each is reached from direct certainty or from a tight simple cycle with
  derivative product at p = 1 below one) and compares with the solver;
* iterates p <- B(p) in 50-digit decimals from small perturbations that keep beliefs in [0, 1]
  and requires the outcome to agree with every non-degenerate class;
* checks that at most one state is not unstable and that it is the solver's activated state;
* on networks in which every closed walk contains a fallible relay, solves exactly at
  theta0 +- j h (j = 1..6, h = 1e-7) by its own policy iteration, confirms each solution by exact
  substitution, recovers c1, c2, c3 on each side from the Vandermonde system, and compares them
  with the solver's germs of beliefs and of odds.

Six deliberately wrong variants of the solver must each be caught. Exits non-zero on any
mismatch.
"""

from __future__ import annotations

import itertools
import random
import sys
import time
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
from typing import Any

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import trust_states as ts  # noqa: E402

FAILURES: list[str] = []
STATS: Counter = Counter()


def fail(message: str) -> None:
    FAILURES.append(message)
    print(f"MISMATCH: {message}")


# ------------------------------------------------------------- exact numbers p + q sqrt(r)

def sign(x: F) -> int:
    return (x > 0) - (x < 0)


def root_of(x: F) -> F | None:
    a, b = isqrt(x.numerator), isqrt(x.denominator)
    return F(a, b) if a * a == x.numerator and b * b == x.denominator else None


def sign1(u: F, s: F, d: F) -> int:
    """Sign of u + s sqrt(d)."""
    if s == 0 or d == 0:
        return sign(u)
    if sign(u) in (0, sign(s)):
        return sign(s)
    return sign(u) * sign(u * u - s * s * d)


def sign2(u: F, s: F, d: F, t: F, e: F) -> int:
    """Sign of u + s sqrt(d) + t sqrt(e)."""
    first, second = sign1(u, s, d), sign(t) if e else 0
    if first == 0 or second == 0 or first == second:
        return first or second
    bigger = sign1(u * u + s * s * d - t * t * e, 2 * u * s, d)  # |u + s sqrt d| vs |t| sqrt e
    return first if bigger > 0 else second if bigger < 0 else 0


class Q:
    """p + q sqrt(r) with r >= 0 not a rational square when q != 0."""

    __slots__ = ("p", "q", "r")

    def __init__(self, p: Any, q: Any = 0, r: Any = 0):
        p, q, r = F(p), F(q), F(r)
        if q and r:
            root = root_of(r)
            if root is not None:
                p, q, r = p + q * root, F(0), F(0)
        else:
            q, r = F(0), F(0)
        self.p, self.q, self.r = p, q, r

    def _field(self, other: Q) -> F:
        if self.q and other.q and self.r != other.r:
            raise ArithmeticError("arithmetic across two quadratic fields")
        return self.r or other.r

    def __add__(self, other: Q) -> Q:
        return Q(self.p + other.p, self.q + other.q, self._field(other))

    def __sub__(self, other: Q) -> Q:
        return Q(self.p - other.p, self.q - other.q, self._field(other))

    def __mul__(self, other: Q) -> Q:
        r = self._field(other)
        return Q(self.p * other.p + self.q * other.q * r, self.p * other.q + self.q * other.p, r)

    def inverse(self) -> Q:
        norm = self.p * self.p - self.q * self.q * self.r
        return Q(self.p / norm, -self.q / norm, self.r)

    def cmp(self, other: Q) -> int:
        if not (self.q and other.q) or self.r == other.r:
            return sign1(self.p - other.p, self.q - other.q, self.r or other.r)
        return sign2(self.p - other.p, self.q, self.r, -other.q, other.r)

    def dec(self) -> Decimal:
        if not self.q:
            return Decimal(self.p.numerator) / Decimal(self.p.denominator)
        return (Decimal(self.p.numerator) / Decimal(self.p.denominator)
                + Decimal(self.q.numerator) / Decimal(self.q.denominator)
                * (Decimal(self.r.numerator) / Decimal(self.r.denominator)).sqrt())

    def __repr__(self) -> str:
        return f"{self.p}" + (f" + {self.q}*sqrt({self.r})" if self.q else "")


ZERO, ONE = Q(0), Q(1)


def image(m: tuple[F, F, F, F], x: Q) -> Q:
    a, b, c, d = m
    return (Q(a) * x + Q(b)) * (Q(c) * x + Q(d)).inverse()


def maximum(values: list[Q]) -> Q:
    best = values[0]
    for value in values[1:]:
        if value.cmp(best) > 0:
            best = value
    return best


# ----------------------------------------------------------------- networks, own parsing

def poly_at(value: Any, theta: F) -> F:
    coefficients = value if isinstance(value, list) else [value]
    return sum((F(c) * theta ** k for k, c in enumerate(coefficients)), F(0))


class Net:
    """A trust network at one parameter value, as probability maps (a, b, c, d)."""

    def __init__(self, request: dict[str, Any], theta: F | None = None):
        theta = F(request.get("theta0", 0)) if theta is None else theta
        names = list(request.get("agents", []))
        for spec in request["endorsements"]:
            for end in (spec["from"], spec["to"]):
                if end not in names:
                    names.append(end)
        self.names = names
        index = {name: i for i, name in enumerate(names)}
        self.n = len(names)
        self.evidence = [F(0)] * self.n
        for name, value in request.get("evidence", {}).items():
            self.evidence[index[name]] = poly_at(value, theta)
        self.edges: list[tuple[int, int, tuple[F, F, F, F]]] = []
        for spec in request["endorsements"]:
            if "bayes" in spec:
                L = poly_at(spec["bayes"], theta)
                m = (L, F(0), L - 1, F(1))
            elif "flip" in spec:
                e = poly_at(spec["flip"], theta)
                m = (1 - 2 * e, e, F(0), F(1))
            elif "discount" in spec:
                m = (poly_at(spec["discount"], theta), F(0), F(0), F(1))
            else:
                t, a = (poly_at(x, theta) for x in spec["forget"])
                m = (t, (1 - t) * a, F(0), F(1))
            self.edges.append((index[spec["from"]], index[spec["to"]], m))
        self.incoming = [[k for k, (_, t, _) in enumerate(self.edges) if t == v]
                         for v in range(self.n)]

    def bellman(self, y: list[Q]) -> list[Q]:
        return [maximum([Q(self.evidence[v])] + [image(self.edges[k][2], y[self.edges[k][0]])
                                                  for k in self.incoming[v]])
                for v in range(self.n)]

    def is_fixed(self, y: list[Q]) -> bool:
        return all(a.cmp(b) == 0 for a, b in zip(self.bellman(y), y))

    def bellman_dec(self, y: list[Decimal]) -> list[Decimal]:
        out = []
        for v in range(self.n):
            best = self.dec_evidence[v]
            for k in self.incoming[v]:
                s, _, (a, b, c, d) = self.dec_edges[k]
                x = y[s]
                value = (a * x + b) / (c * x + d)
                if value > best:
                    best = value
            out.append(min(best, Decimal(1)))
        return out

    def prepare_decimal(self) -> None:
        def dec(x: F) -> Decimal:
            return Decimal(x.numerator) / Decimal(x.denominator)
        self.dec_evidence = [dec(x) for x in self.evidence]
        self.dec_edges = [(s, t, tuple(dec(x) for x in m)) for s, t, m in self.edges]


def holonomy_roots(m: tuple[F, F, F, F]) -> list[Q] | None:
    """Fixed points in [0, 1] of p -> (a p + b)/(c p + d); None for the identity."""
    a, b, c, d = m
    if b == 0 and c == 0 and a == d:
        return None
    if c == 0:
        roots = [] if a == d else [Q(b / (d - a))]
    else:
        disc = (d - a) ** 2 + 4 * b * c
        roots = [] if disc < 0 else [Q((a - d) / (2 * c), sg / (2 * c), disc) for sg in (-1, 1)]
    return [x for x in roots if x.cmp(ZERO) >= 0 and x.cmp(ONE) <= 0]


def compose(first: tuple[F, F, F, F], second: tuple[F, F, F, F]) -> tuple[F, F, F, F]:
    a, b, c, d = first
    e, f, g, h = second
    return (a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h)


def policy_cycles(net: Net, policy: tuple) -> list[list[int]]:
    """Cycles of the functional graph v <- source of policy[v], as vertex lists [b, pred b, ...]."""
    pred = [None if k is None else net.edges[k][0] for k in policy]
    state, cycles = [0] * net.n, []
    for start in range(net.n):
        chain, v = [], start
        while v is not None and state[v] == 0:
            state[v] = 1
            chain.append(v)
            v = pred[v]
        if v is not None and state[v] == 1:
            cycles.append(chain[chain.index(v):])
        for w in chain:
            state[w] = 2
    return cycles


def propagate(net: Net, policy: tuple, known: dict[int, Q]) -> list[Q]:
    values = dict(known)

    def value(v: int) -> Q:
        stack = []
        while v not in values:
            stack.append(v)
            if policy[v] is None:
                break
            v = net.edges[policy[v]][0]
        for w in reversed(stack):
            k = policy[w]
            values[w] = Q(net.evidence[w]) if k is None else image(net.edges[k][2],
                                                                   values[net.edges[k][0]])
        return values[stack[0]] if stack else values[v]

    return [value(v) for v in range(net.n)]


def cycle_holonomy(net: Net, policy: tuple, cycle: list[int]) -> tuple[F, F, F, F]:
    """Holonomy at cycle[0]: T_pi(c0) o T_pi(c1) o ... with c_{i+1} = pred(c_i)."""
    m = (F(1), F(0), F(0), F(1))
    for v in cycle:
        m = compose(m, net.edges[policy[v]][2])
    return m


def enumerate_states(net: Net) -> list[list[Q]]:
    """Every fixed point, by policies; raises on an identity cycle (a possible continuum)."""
    found: list[list[Q]] = []
    options = [[None] + net.incoming[v] for v in range(net.n)]
    for policy in itertools.product(*options):
        cycles = policy_cycles(net, policy)
        roots = []
        for cycle in cycles:
            r = holonomy_roots(cycle_holonomy(net, policy, cycle))
            if r is None:
                raise ArithmeticError("identity holonomy")
            roots.append(r)
        for choice in itertools.product(*roots):
            y = propagate(net, policy, {cycle[0]: x for cycle, x in zip(cycles, choice)})
            if net.is_fixed(y) and not any(same(y, z) for z in found):
                found.append(y)
    return found


def same(y: list[Q], z: list[Q]) -> bool:
    return all(a.cmp(b) == 0 for a, b in zip(y, z))


def leq(y: list[Q], z: list[Q]) -> bool:
    return all(a.cmp(b) <= 0 for a, b in zip(y, z))


# ------------------------------------------------------------------ brute-force linearization

def derivative(m: tuple[F, F, F, F], x: Decimal) -> Decimal:
    a, b, c, d = (Decimal(v.numerator) / Decimal(v.denominator) for v in m)
    return (a * d - b * c) / (c * x + d) ** 2


def simple_cycles(vertices: list[int], arcs: list[tuple[int, int, Decimal]]) -> list[list[int]]:
    out = []
    for base in vertices:
        stack = [(base, [], {base})]
        while stack:
            v, path, seen = stack.pop()
            for k, (s, t, _) in enumerate(arcs):
                if s != v:
                    continue
                if t == base:
                    out.append(path + [k])
                elif t not in seen and t > base:
                    stack.append((t, path + [k], seen | {t}))
    return out


BAND = Decimal(10) ** -40


def brute_class(net: Net, y: list[Q]) -> str:
    with localcontext() as ctx:
        ctx.prec = 60
        yd = [x.dec() for x in y]
        certain = {v for v in range(net.n) if y[v].cmp(ONE) == 0}
        tight = [(s, t, m) for s, t, m in net.edges if image(m, y[s]).cmp(y[t]) == 0]
        # Uncertain block: largest derivative product over simple cycles of tight endorsements.
        arcs = [(s, t, derivative(m, yd[s])) for s, t, m in tight
                if s not in certain and t not in certain]
        worst = Decimal(0)
        for cycle in simple_cycles(sorted(set(range(net.n)) - certain), arcs):
            product = Decimal(1)
            for k in cycle:
                product *= arcs[k][2]
            worst = max(worst, product)
        finite = "stable" if worst < 1 - BAND else "unstable" if worst > 1 + BAND else \
            "degenerate"
        # Certain block: support by direct certainty or by a tight cycle with product < 1.
        level = {v: 0 for v in certain}
        for v in certain:
            if net.evidence[v] == 1:
                level[v] = 2
        inner = []
        for s, t, m in tight:
            if t in certain:
                if s in certain:
                    inner.append((s, t, derivative(m, Decimal(1))))
                else:
                    level[t] = 2  # A constant endorsement onto certainty: absorbing.
        for cycle in simple_cycles(sorted(certain), inner):
            product = Decimal(1)
            for k in cycle:
                product *= inner[k][2]
            rank = 2 if product < 1 - BAND else 1 if product <= 1 + BAND else 0
            for k in cycle:
                level[inner[k][0]] = max(level[inner[k][0]], rank)
        changed = True
        while changed:
            changed = False
            for s, t, _ in inner:
                if level[s] > level[t]:
                    level[t], changed = level[s], True
        cert = ("unstable" if any(x == 0 for x in level.values()) else
                "degenerate" if any(x == 1 for x in level.values()) else "stable")
        both = {finite, cert}
        return "unstable" if "unstable" in both else "degenerate" if "degenerate" in both \
            else "stable"


# ---------------------------------------------------------------------- perturbation runs

START, RETURNED, ESCAPED = Decimal(10) ** -12, Decimal(10) ** -30, Decimal(10) ** -5


def simulate(net: Net, y: list[Q], rng: random.Random, steps: int) -> str:
    """'returned' if every perturbation returns, 'escaped' if one leaves, else 'inconclusive'."""
    with localcontext() as ctx:
        ctx.prec = 50
        net.prepare_decimal()
        star = [x.dec() for x in y]
        kinds = ["top" if x.cmp(ONE) == 0 else "bottom" if x.cmp(ZERO) == 0 else "inside"
                 for x in y]
        patterns = [[1] * net.n, [-1] * net.n] + [[rng.choice((-1, 1)) for _ in range(net.n)]
                                                  for _ in range(2)]
        outcomes = []
        for signs in patterns:
            x = []
            for v in range(net.n):
                size = START * Decimal(rng.randint(5, 15)) / 10
                step = -size if kinds[v] == "top" else size if kinds[v] == "bottom" else \
                    signs[v] * size
                x.append(star[v] + step)
            outcome = "inconclusive"
            for _ in range(steps):
                x = net.bellman_dec(x)
                distance = max(abs(a - b) for a, b in zip(x, star))
                if distance < RETURNED:
                    outcome = "returned"
                    break
                if distance > ESCAPED:
                    outcome = "escaped"
                    break
            outcomes.append(outcome)
            if outcome == "escaped":
                return "escaped"
        return "returned" if all(o == "returned" for o in outcomes) else "inconclusive"


# -------------------------------------------------------------------------- comparisons

def to_q(value: Any) -> Q:
    return Q(value.p, value.q, value.r)


class Truth:
    """What the checker establishes for one network, without the solver."""

    def __init__(self, request: dict[str, Any]):
        self.request = request
        self.net = Net(request)
        self.states = enumerate_states(self.net)
        self.classes = [brute_class(self.net, y) for y in self.states]
        self.least = next(y for y in self.states if all(leq(y, z) for z in self.states))
        finite = [y for y in self.states if all(x.cmp(ONE) < 0 for x in y)]
        self.greatest_finite = None
        if finite:
            top = [maximum([y[v] for y in finite]) for v in range(self.net.n)]
            self.greatest_finite = top
            if not any(same(top, y) for y in finite):
                fail("the join of the states without certainty is not one of them")


def compare(analysis: ts.TrustAnalysis, truth: Truth) -> list[str]:
    """Mismatches between the solver's analysis and the checker's enumeration."""
    out = []
    net = truth.net
    status = "finite" if analysis.structure.finite else "continuum"
    if status != "finite":
        return ["solver reports a continuum where enumeration found none"]
    states = [[to_q(p) for p in ts.probabilities(s.values)] for s in analysis.states]
    for y in states:
        if not net.is_fixed(y):
            out.append(f"listed state {y} fails exact substitution")
    if analysis.count != len(truth.states) or len(states) != analysis.count:
        out.append(f"count {analysis.count} != enumerated {len(truth.states)}")
    for y in truth.states:
        if not any(same(y, z) for z in states):
            out.append(f"state {y} missing from the solver's list")
    least = [to_q(p) for p in ts.probabilities(analysis.structure.least.values)]
    if not same(least, truth.least):
        out.append("least state differs")
    for s, y in zip(analysis.states, states):
        k = next((i for i, z in enumerate(truth.states) if same(y, z)), None)
        if k is not None and s.verdict.status != truth.classes[k]:
            out.append(f"class of {y}: solver {s.verdict.status}, brute force "
                       f"{truth.classes[k]}")
    gf = analysis.greatest_finite
    if (gf is None) != (truth.greatest_finite is None):
        out.append("existence of a state without certainty differs")
    elif gf is not None:
        values = [to_q(p) for p in ts.probabilities(gf.values)]
        if not same(values, truth.greatest_finite):
            out.append("greatest state without certainty differs")
        k = next((i for i, z in enumerate(truth.states) if same(values, z)), None)
        if k is None:
            out.append("greatest state without certainty is not a fixed point")
        else:
            if gf.verdict.status != truth.classes[k]:
                out.append("class of the greatest state without certainty differs")
            if analysis.zero_set is not None and analysis.zero_set.status != truth.classes[k]:
                out.append("zero-set test disagrees with the brute-force class")
    # Theorem C: every state but the activated one is unstable; the stable state is unique.
    activated = [to_q(p) for p in ts.probabilities(analysis.activated.values)]
    if not any(same(activated, z) for z in truth.states):
        out.append("activated state is not a fixed point")
    for y, c in zip(truth.states, truth.classes):
        if c != "unstable" and not same(y, activated):
            out.append(f"state {y} other than the activated one is {c}")
    brute_stable = [y for y, c in zip(truth.states, truth.classes) if c == "stable"]
    if len(brute_stable) > 1:
        out.append("two stable states")
    solver_stable = (None if analysis.stable is None else
                     [to_q(p) for p in ts.probabilities(analysis.stable.values)])
    if (solver_stable is None) != (not brute_stable) or (
            solver_stable is not None and not same(solver_stable, brute_stable[0])):
        out.append("stable state differs")
    return out


def check_states(request: dict[str, Any], label: str, rng: random.Random, simulate_steps: int,
                 mutants: bool) -> None:
    trust = ts.TrustNetwork.from_json(request)
    try:
        truth = Truth(request)
    except ArithmeticError:
        STATS["networks skipped (identity holonomy)"] += 1
        return
    analysis = ts.analyze(trust, limit=10 ** 6)
    for message in compare(analysis, truth):
        fail(f"{label}: {message}")
    STATS["networks"] += 1
    STATS[f"networks with {min(len(truth.states), 5)}{'+' if len(truth.states) >= 5 else ''}"
          f" states"] += 1
    for y, c in zip(truth.states, truth.classes):
        certain = any(x.cmp(ONE) == 0 for x in y)
        STATS[f"states {'with' if certain else 'without'} certainty: {c}"] += 1
        if simulate_steps and c != "degenerate":
            outcome = simulate(truth.net, y, rng, simulate_steps)
            STATS[f"simulations: {outcome}"] += 1
            if (c, outcome) in (("stable", "escaped"), ("unstable", "returned")):
                fail(f"{label}: state {y} is {c} but its perturbations {outcome}")
    if analysis.stable is not None:
        certain = any(v is ts.INF for v in analysis.stable.values)
        STATS[f"stable state {'with' if certain else 'without'} certainty"] += 1
        if certain and analysis.greatest_finite is not None:
            STATS["stable state above an unstable greatest state without certainty"] += 1
    if mutants:
        variants = {
            "certainty always stable": dict(support="none"),
            "certainty gains inverted": dict(support="inverted"),
            "greatest finite state selected": dict(selection="greatest finite"),
            "certainty generators dropped": dict(keep_top=False),
            "evidence read as odds": dict(evidence_chart=False),
        }
        for name, flags in variants.items():
            try:
                wrong = ts.analyze(trust, limit=10 ** 6, **flags)  # type: ignore[arg-type]
                caught = bool(compare(wrong, truth))
            except (ValueError, AssertionError, ArithmeticError, StopIteration):
                caught = True
            STATS[f"mutant caught: {name}"] += caught


# ---------------------------------------------------------------------------- germ checks

def solve_exact(net: Net) -> list[Q]:
    """Least fixed point by Howard policy iteration in probability coordinates."""
    policy: list[int | None] = [None] * net.n
    values = [Q(x) for x in net.evidence]
    while True:
        improved, changed = list(policy), False
        for v in range(net.n):
            best = values[v]
            for k in net.incoming[v]:
                candidate = image(net.edges[k][2], values[net.edges[k][0]])
                if candidate.cmp(best) > 0:
                    best, improved[v], changed = candidate, k, True
        if not changed:
            return values
        policy = improved
        known = {}
        for cycle in policy_cycles(net, tuple(policy)):
            roots = holonomy_roots(cycle_holonomy(net, tuple(policy), cycle))
            if roots is None:
                raise ArithmeticError("identity holonomy")
            above = [x for x in roots if x.cmp(values[cycle[0]]) >= 0]
            least = above[0]
            for x in above[1:]:
                if x.cmp(least) < 0:
                    least = x
            known[cycle[0]] = least
        values = propagate(net, tuple(policy), known)


def yates(net: Net) -> bool:
    """Every simple cycle has an endorsement with T(0) > 0, and no zero map lies on one."""
    arcs = [(s, t, Decimal(0)) for s, t, _ in net.edges]
    for cycle in simple_cycles(list(range(net.n)), arcs):
        if all(net.edges[k][2][1] == 0 for k in cycle):
            return False
    return True


def vandermonde(samples: list[Decimal], c0: Decimal, h: Decimal) -> list[Decimal]:
    """c1..c6 from f(jh) - c0 = sum_i c_i (jh)^i, j = 1..6 (h may be negative)."""
    size = len(samples)
    rows = [[(j * h) ** i for i in range(1, size + 1)] + [samples[j - 1] - c0]
            for j in range(1, size + 1)]
    for col in range(size):
        pivot = max(range(col, size), key=lambda r: abs(rows[r][col]))
        rows[col], rows[pivot] = rows[pivot], rows[col]
        for r in range(size):
            if r != col:
                factor = rows[r][col] / rows[col][col]
                rows[r] = [a - factor * b for a, b in zip(rows[r], rows[col])]
    return [rows[i][size] / rows[i][i] for i in range(size)]


def check_germs(request: dict[str, Any], label: str, mutants: bool) -> None:
    trust = ts.TrustNetwork.from_json(request)
    base = Net(request)
    if not yates(base):
        fail(f"{label}: germ family member violates the fallible-relay condition")
        return
    result = ts.sensitivity(trust, 3)
    x0 = solve_exact(base)
    if any(x.cmp(ONE) == 0 for x in x0):
        if result.status != "no finite equilibrium":
            fail(f"{label}: solver status {result.status} with a certain agent")
        STATS["germ networks with a certain agent"] += 1
        return
    if result.status != "finite":
        fail(f"{label}: solver status {result.status}: {result.reason}")
        return
    theta0 = trust.theta0
    h = F(1, 10 ** 7)
    with localcontext() as ctx:
        ctx.prec = 120
        sides = {}
        for side, sgn in (("right", 1), ("left", -1)):
            samples = []
            for j in range(1, 7):
                net = Net(request, theta0 + sgn * j * h)
                y = solve_exact(net)
                if not net.is_fixed(y):
                    fail(f"{label}: sample solve fails exact substitution")
                samples.append([x.dec() for x in y])
            sides[side] = samples
        hd = Decimal(1) / Decimal(10 ** 7)
        wrong = ts.sensitivity(trust, 3, chart=False) if mutants else None
        caught = False
        for v in range(base.n):
            c0 = x0[v].dec()
            odds0 = c0 / (1 - c0)
            for side, sgn in (("right", 1), ("left", -1)):
                germ = result.right[v] if side == "right" else result.left[v]
                odds = (result.result.right if side == "right" else result.result.left)
                odds_germ = odds.coefficients[v]
                fit = vandermonde([s[v] for s in sides[side]], c0, sgn * hd)
                fit_odds = vandermonde([s[v] / (1 - s[v]) for s in sides[side]], odds0,
                                       sgn * hd)
                if abs(germ[0].value(100) - c0) > Decimal(10) ** -60:
                    fail(f"{label}: c0 of {base.names[v]} differs")
                for k in range(1, 4):
                    scale = max(Decimal(1), abs(fit[k - 1]))
                    if abs(germ[k].value(100) - fit[k - 1]) > Decimal(10) ** -10 * scale:
                        fail(f"{label}: {side} c{k} of {base.names[v]}: solver "
                             f"{germ[k].decimal()}, samples {fit[k - 1]:.15g}")
                    if wrong is not None:
                        bad = (wrong.right if side == "right" else wrong.left)[v][k]
                        caught |= abs(bad.value(100) - fit[k - 1]) > Decimal(10) ** -10 * scale
                    scale = max(Decimal(1), abs(fit_odds[k - 1]))
                    if abs(odds_germ[k].value(100) - fit_odds[k - 1]) > \
                            Decimal(10) ** -10 * scale:
                        fail(f"{label}: odds {side} c{k} of {base.names[v]} differs")
            STATS["germ agents"] += 1
            right, left = result.right[v], result.left[v]
            if right[1] != left[1]:
                STATS["germ agents without a derivative"] += 1
            elif right[2:] != left[2:]:
                STATS["germ agents differentiable, sides differing at order 3"] += 1
        if mutants:
            STATS["mutant caught: odds germs as belief germs"] += caught
    STATS["germ networks"] += 1


# ------------------------------------------------------------------------------- families

BAYES = ["1/3", "1/2", "2/3", "3/4", "4/3", "3/2", "2", "5/2", "3"]
DISCOUNT = ["1/2", "2/3", "3/4", "9/10"]
FLIP = ["1/20", "1/10", "1/5", "1/4", "1/3"]
RETAIN = ["1/2", "3/4", "9/10"]
BASE = ["0", "1/4", "1/2", "3/4", "1"]
EVIDENCE = ["1/10", "1/5", "1/3", "1/2", "3/4"]


def endorsement(rng: random.Random, u: str, v: str, kinds: str = "bdfg") -> dict[str, Any]:
    kind = rng.choice(kinds)
    spec: dict[str, Any] = {"from": u, "to": v}
    if kind == "b":
        spec["bayes"] = rng.choice(BAYES)
    elif kind == "d":
        spec["discount"] = rng.choice(DISCOUNT)
    elif kind == "f":
        spec["flip"] = rng.choice(FLIP)
    else:
        spec["forget"] = [rng.choice(RETAIN), rng.choice(BASE)]
    return spec


def lossless(request: dict[str, Any]) -> bool:
    """Some simple cycle of Bayes updates whose likelihood ratios multiply to one."""
    net = Net(request)
    arcs = [(s, t, Decimal(0)) for s, t, _ in net.edges]
    for cycle in simple_cycles(list(range(net.n)), arcs):
        specs = [request["endorsements"][k] for k in cycle]
        if all("bayes" in s for s in specs):
            product = F(1)
            for s in specs:
                product *= F(s["bayes"])
            if product == 1:
                return True
    return False


def random_network(rng: random.Random) -> dict[str, Any]:
    n = rng.randint(2, 5)
    agents = [f"a{i}" for i in range(n)]
    edges = [endorsement(rng, rng.choice(agents), rng.choice(agents),
                         rng.choice(["bbddfg", "bbbd", "bdfg"]))
             for _ in range(rng.randint(n, min(8, 2 * n + 1)))]
    evidence = {a: rng.choice(EVIDENCE + ["1"] * (rng.random() < 0.1)) for a in agents
                if rng.random() < 0.4}
    return {"agents": agents, "evidence": evidence, "endorsements": edges}


def rings_network(rng: random.Random) -> dict[str, Any]:
    """Weakly linked dormant echo chambers, runaway Bayes rings and skeptical memories."""
    edges, agents, count = [], [], rng.randint(2, 3)
    for i in range(count):
        style = rng.choice(["dormant", "runaway", "skeptic", "neutral"])
        size = 2 if style == "neutral" else rng.randint(1, 2)
        members = [f"l{i}_{j}" for j in range(size)]
        agents += members
        for j in range(size):
            u, v = members[j], members[(j + 1) % size]
            if style == "dormant":
                edges.append({"from": u, "to": v, "bayes": rng.choice(["2", "3", "5/2"])}
                             if j == 0 else {"from": u, "to": v, "discount": rng.choice(DISCOUNT)})
            elif style == "runaway":
                edges.append({"from": u, "to": v, "bayes": rng.choice(["3/2", "2", "4/3"])})
            elif style == "skeptic":
                edges.append({"from": u, "to": v, "bayes": rng.choice(["1/2", "2/3", "3/4"])})
            else:  # A disbelief-preserving closed walk of gain exactly one: degenerate.
                edges.append({"from": u, "to": v, "bayes": "2"} if j == 0 else
                             {"from": u, "to": v, "discount": "1/2"})
    for _ in range(rng.randint(1, 3)):
        edges.append(endorsement(rng, rng.choice(agents), rng.choice(agents)))
    evidence = {a: rng.choice(EVIDENCE + ["1"]) for a in agents if rng.random() < 0.25}
    return {"agents": agents, "evidence": evidence, "endorsements": edges}


def yates_network(rng: random.Random) -> dict[str, Any]:
    while True:
        request = random_network(rng)
        request["evidence"] = {a: v for a, v in request["evidence"].items() if v != "1"}
        if yates(Net(request)):
            return request


def parametrize(rng: random.Random, request: dict[str, Any], theta0: F) -> dict[str, Any]:
    """Make one parameter (an error rate, a likelihood ratio, a retention or evidence) vary."""
    request = dict(request, theta0=str(theta0))
    edges = [dict(e) for e in request["endorsements"]]
    slope = F(rng.choice([1, -1, 2, -2, 1, -1])) / rng.choice([1, 2, 4])

    def poly(value: str) -> list[str]:
        return [str(F(value) - slope * theta0), str(slope)]

    choices = [k for k, e in enumerate(edges) if "flip" in e or "bayes" in e
               or "discount" in e]
    if choices and rng.random() < 0.8:
        k = rng.choice(choices)
        key = next(key for key in ("flip", "bayes", "discount") if key in edges[k])
        edges[k][key] = poly(edges[k][key])
    elif request["evidence"]:
        name = rng.choice(sorted(request["evidence"]))
        request["evidence"] = dict(request["evidence"], **{name: poly(request["evidence"][name])})
    request["endorsements"] = edges
    return request


def copies_network(rng: random.Random) -> dict[str, Any]:
    """Two copies of an owner-relay component feeding one agent w. Theta enters the relay's
    error rate in both copies, identically through order k - 1 and differently at order k (or
    identically at every order), so that w has ties broken at order k."""
    order = rng.choice([1, 2, 3, None])
    e0, slope = F(rng.choice(FLIP)), rng.choice(["1/2", "-1/2", "1", "-1"])
    p0 = rng.choice(EVIDENCE)
    back = endorsement(rng, "r", "o", "bdf")
    extra = rng.random() < 0.5
    ratio, error = rng.choice(BAYES), rng.choice(FLIP)  # Shared by both copies.
    agents, edges, evidence = [], [], {}
    for copy in ("x", "y"):
        o, r, q = f"{copy}o", f"{copy}r", f"{copy}q"
        agents += [o, r] + ([q] if extra else [])
        evidence[o] = p0
        coefficients = [str(e0), slope]
        if copy == "y" and order is not None:
            coefficients = coefficients + ["0"] * (order - len(coefficients) + 1)
            coefficients[order] = str(F(coefficients[order]) + rng.choice([1, -1]))
        edges.append({"from": o, "to": r, "flip": coefficients})
        edges.append(dict(back, **{"from": r, "to": o}))
        if extra:
            edges.append({"from": r, "to": q, "bayes": ratio})
            edges.append({"from": q, "to": o, "flip": error})
        edges.append({"from": r, "to": "w", "bayes": "3/2"})
    return {"agents": agents + ["w"], "evidence": evidence, "endorsements": edges, "theta0": 0}


def targeted() -> list[tuple[str, dict[str, Any]]]:
    demos = [(f"demo {name}", request) for name, request in ts.DEMOS.items()
             if name != "reciprocal"]
    return demos + [
        ("certainty from evidence", {"agents": ["a", "b"], "evidence": {"a": "1"},
                                     "endorsements": [{"from": "a", "to": "b", "bayes": "1/2"},
                                                      {"from": "b", "to": "b", "bayes": "1/3"}]}),
        ("supported certainty", {"agents": ["a"], "evidence": {"a": "1/10"},
                                 "endorsements": [{"from": "a", "to": "a", "bayes": "2"}]}),
        ("drift toward certainty", {"agents": ["a", "b"], "endorsements": [
            {"from": "a", "to": "b", "forget": ["1/2", "1"]},
            {"from": "b", "to": "a", "bayes": "1/3"}]}),
        ("neutral drift toward certainty", {"agents": ["a", "b"], "endorsements": [
            {"from": "a", "to": "b", "forget": ["1/2", "1"]},
            {"from": "b", "to": "a", "bayes": "1/2"}]}),
        ("degenerate dormant closed walk", {"agents": ["a", "b"], "endorsements": [
            {"from": "a", "to": "b", "bayes": "2"}, {"from": "b", "to": "a", "discount": "1/2"},
            {"from": "a", "to": "a", "flip": "1/10"}]}),
    ]


def check_continuum() -> None:
    """The reciprocal demo: a continuum confirmed by exact substitution of a family."""
    request = ts.DEMOS["reciprocal"]
    analysis = ts.analyze(ts.TrustNetwork.from_json(request))
    net = Net(request)
    if analysis.structure.finite or analysis.stable is not None:
        fail("reciprocal: solver misses the continuum or claims a selection")
    for p in (F(1, 3), F(1, 2), F(9, 10)):
        right = 2 * p / (p + 1)
        y = [Q(p), Q(right), Q(F(1, 4) + right / 2)]
        if not net.is_fixed(y):
            fail(f"reciprocal: the state with left = {p} is not fixed")
    for state in analysis.states:
        if not net.is_fixed([to_q(x) for x in ts.probabilities(state.values)]):
            fail("reciprocal: a listed join is not a fixed point")
    STATS["continuum networks confirmed"] += 1


def check_poset(rng: random.Random) -> None:
    """The hardness reduction: skeptical self-loops bayes(1/2) on the elements of a poset and
    an endorsement bayes(1/2) from j to i whenever i < j. The states are the certainty sets
    closed downward, so their number is the number of downsets of the poset."""
    n = rng.randint(3, 6)
    less = {(i, j) for i in range(n) for j in range(i + 1, n) if rng.random() < 0.4}
    for _ in range(n):  # Transitive closure.
        less |= {(i, k) for i, j in less for j2, k in less if j == j2}
    agents = [f"e{i}" for i in range(n)]
    edges = [{"from": a, "to": a, "bayes": "1/2"} for a in agents]
    edges += [{"from": agents[j], "to": agents[i], "bayes": "1/2"} for i, j in sorted(less)]
    request = {"agents": agents, "endorsements": edges}
    downsets = sum(all(not (j in chosen and i not in chosen) for i, j in less)
                   for chosen in (set(c) for k in range(n + 1)
                                  for c in itertools.combinations(range(n), k)))
    analysis = ts.analyze(ts.TrustNetwork.from_json(request), limit=0)
    if analysis.count != downsets:
        fail(f"poset reduction: {analysis.count} states, {downsets} downsets")
    check_states(request, f"poset {sorted(less)}", rng, 0, False)
    STATS["poset reductions"] += 1


def main() -> None:
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    quick = "--quick" in sys.argv
    rng = random.Random(20261128)
    start = time.time()
    counts = (150, 120, 40, 30) if quick else (1200, 600, 200, 120)
    steps = 1500 if quick else 4000
    for label, request in targeted():
        check_states(request, label, rng, steps, True)
    check_continuum()
    for _ in range(10 if quick else 40):
        check_poset(rng)
    for i in range(counts[0]):
        request = random_network(rng)
        if lossless(request):
            STATS["networks skipped (lossless Bayes ring)"] += 1
            continue
        check_states(request, f"random {i}", rng, steps if i % 3 == 0 else 0, True)
    for i in range(counts[1]):
        request = rings_network(rng)
        if lossless(request):
            STATS["networks skipped (lossless Bayes ring)"] += 1
            continue
        check_states(request, f"rings {i}", rng, steps if i % 2 == 0 else 0, True)
    states_time = time.time() - start
    check_germs(ts.DEMOS["introducers"], "demo introducers", True)
    for i in range(counts[2]):
        theta0 = rng.choice([F(0), F(0), F(1, 7)])
        check_germs(parametrize(rng, yates_network(rng), theta0), f"relays {i}", True)
    for i in range(counts[3]):
        check_germs(copies_network(rng), f"copies {i}", True)
    print(f"Checked in {time.time() - start:.1f}s (states {states_time:.1f}s):")
    for key in sorted(STATS):
        print(f"  {key}: {STATS[key]}")
    names = ["certainty always stable", "certainty gains inverted",
             "greatest finite state selected", "certainty generators dropped",
             "evidence read as odds", "odds germs as belief germs"]
    for name in names:
        if STATS[f"mutant caught: {name}"] == 0:
            fail(f"mutant {name} was never caught")
    if FAILURES:
        print(f"{len(FAILURES)} mismatches.")
        sys.exit(1)
    print("All checks passed.")


if __name__ == "__main__":
    main()
