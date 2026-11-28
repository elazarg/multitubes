#!/usr/bin/env python3
"""Independent check of equilibrium_sensitivity.py.

Ground truth comes from exact equilibria at theta0 + j*h for j = +-1, ..., +-6, computed by the
strategy iteration of max_coupled_networks. Each one is confirmed as a fixed point by substitution
in 140-digit decimals; under the Yates hypothesis the finite fixed point is unique, so the
substitution certifies it. One-sided Taylor coefficients are read off by solving the 6 x 6
Vandermonde system of the samples on each side, with truncation error O(h^(7 - m)) at order m.
The checker never forms jets, tight subgraphs or the order-by-order systems.

Networks are drawn from five families: prescribed polynomial trajectories with ties of every
order up to three by design; disjoint copies of an irrational component that agree to a chosen
order, feeding common vertices; generic random networks; components with equilibria in
different quadratic fields meeting at a vertex through edges constant at theta0; and small
graphs on which the Yates test is compared with brute force over simple cycles. Two
deliberately broken variants of the solver must be caught. Exits non-zero on any mismatch.
"""

from __future__ import annotations

import random
import sys
import time
from collections import Counter
from decimal import Decimal, getcontext
from fractions import Fraction as F
from math import comb

import equilibrium_sensitivity as es
import max_coupled_networks as mcn

getcontext().prec = 140
SAMPLES = 6
STEP = F(1, 10**7)
ORDER = 3
TOLERANCE = Decimal(10) ** -10
FAILURES: list[str] = []
MUTANTS = {"no refinement": {"use_refinement": False}, "max on the left": {"alternate": False}}


def fail(message: str) -> None:
    FAILURES.append(message)
    print(f"MISMATCH: {message}")


def dec(value: F) -> Decimal:
    return Decimal(value.numerator) / Decimal(value.denominator)


def surd_value(value: mcn.Surd) -> Decimal:
    return dec(value.p) + dec(value.q) * dec(value.r).sqrt()


def num_value(value: es.Num) -> Decimal:
    """Evaluate the solver's sum of coefficients times square roots with own decimals."""
    total = Decimal(0)
    for mask, coefficient in value.terms.items():
        total += dec(coefficient) * dec(value.field.products[mask]).sqrt()
    return total


def close(first: Decimal, second: Decimal, tolerance: Decimal = TOLERANCE) -> bool:
    return abs(first - second) <= tolerance * (1 + abs(first))


# ------------------------------------------------------------------------------ polynomials

def evaluate(p: list[F], theta: F) -> F:
    value = F(0)
    for coefficient in reversed(p):
        value = value * theta + coefficient
    return value


def shifted(p: list[F], by: F) -> list[F]:
    """Coefficients of p(x + by) in powers of x."""
    return [sum((p[j] * comb(j, i) * by ** (j - i) for j in range(i, len(p))), F(0))
            for i in range(len(p))]


def add(p: list[F], q: list[F]) -> list[F]:
    size = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(size)]


def mul(p: list[F], q: list[F]) -> list[F]:
    if not p or not q:
        return []
    out = [F(0)] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i + j] += x * y
    return out


def scale(p: list[F], factor: F) -> list[F]:
    return [factor * c for c in p]


# ------------------------------------------------------------------------------- instances

class Instance:
    """Edges (source, target, (a, b, c, d)) and floors, all polynomials in theta."""

    def __init__(self, n: int, theta0: F, edges, floors, family: str):
        self.n, self.theta0, self.edges, self.floors, self.family = n, theta0, edges, floors, family

    def request(self) -> dict:
        def text(p):
            return [str(c) for c in p] if p else "0"
        return {"theta0": str(self.theta0), "vertices": [f"v{i}" for i in range(self.n)],
                "floors": {f"v{v}": text(f) for v, f in enumerate(self.floors) if f},
                "edges": [{"id": f"e{i}", "source": f"v{s}", "target": f"v{t}",
                           "map": [text(p) for p in matrix]}
                          for i, (s, t, matrix) in enumerate(self.edges)]}

    def network_at(self, theta: F) -> mcn.Network:
        edges = [mcn.Edge(s, t, mcn.Mobius.make(*(evaluate(p, theta) for p in matrix)), str(i))
                 for i, (s, t, matrix) in enumerate(self.edges)]
        return mcn.Network([str(v) for v in range(self.n)], edges,
                           [max(F(0), evaluate(f, theta)) for f in self.floors])

    def substitution_holds(self, theta: F, values: list[Decimal]) -> bool:
        for v in range(self.n):
            best = max(Decimal(0), dec(evaluate(self.floors[v], theta)))
            for s, t, matrix in self.edges:
                if t == v:
                    a, b, c, d = (dec(evaluate(p, theta)) for p in matrix)
                    best = max(best, (a * values[s] + b) / (c * values[s] + d))
            if not close(best, values[v], Decimal(10) ** -120):
                return False
        return True


def inverse_vandermonde(size: int) -> list[list[Decimal]]:
    rows = [[F(j) ** i for i in range(1, size + 1)] + [F(int(k == j - 1)) for k in range(size)]
            for j in range(1, size + 1)]
    for col in range(size):
        pivot = rows[col][col]
        rows[col] = [x / pivot for x in rows[col]]
        for r in range(size):
            if r != col and rows[r][col]:
                factor = rows[r][col]
                rows[r] = [x - factor * y for x, y in zip(rows[r], rows[col])]
    return [[dec(x) for x in row[size:]] for row in rows]


VINV = inverse_vandermonde(SAMPLES)


def solve_exactly(inst: Instance, theta: F) -> list[Decimal] | None:
    solution = mcn.solve(inst.network_at(theta))
    if any(value is mcn.INF for value in solution.values):
        return None
    values = [surd_value(value) for value in solution.values]
    if not inst.substitution_holds(theta, values):
        fail(f"{inst.family}: exact solve at {theta} is not a fixed point")
    return values


def one_sided(inst: Instance, center: list[Decimal], sign: int) -> list[list[Decimal]] | None:
    """Coefficients c_1..c_SAMPLES of x*(theta0 + sign * t) - x*(theta0) in powers of sign*t."""
    samples = []
    for j in range(1, SAMPLES + 1):
        values = solve_exactly(inst, inst.theta0 + sign * j * STEP)
        if values is None:
            return None
        samples.append(values)
    h = dec(STEP) * sign
    out = []
    for v in range(inst.n):
        y = [samples[j][v] - center[v] for j in range(SAMPLES)]
        u = [sum(VINV[i][j] * y[j] for j in range(SAMPLES)) for i in range(SAMPLES)]
        out.append([u[i] / h ** (i + 1) for i in range(SAMPLES)])
    return out


# ------------------------------------------------------------------------------- the check

def germs_match(result: es.Sensitivity, center, right, left, order: int) -> bool:
    for v in range(len(center)):
        for side, truth in ((result.right, right), (result.left, left)):
            for m in range(1, order + 1):
                if not close(num_value(side.coefficients[v][m]), truth[v][m - 1]):
                    return False
    return True


def check(inst: Instance, stats: Counter, order: int = ORDER) -> None:
    network = es.ParametricNetwork.from_json(inst.request())
    started = time.perf_counter()
    result = es.analyze(network, order)
    stats["solver seconds"] += time.perf_counter() - started
    center = solve_exactly(inst, inst.theta0)
    if center is None:
        if result.status != "no finite equilibrium":
            fail(f"{inst.family}: infinite equilibrium reported as {result.status}")
        stats["no finite equilibrium"] += 1
        return
    if result.status != "finite":
        fail(f"{inst.family}: finite equilibrium reported as {result.status}: {result.reason}")
        return
    right, left = one_sided(inst, center, 1), one_sided(inst, center, -1)
    if right is None or left is None:
        fail(f"{inst.family}: equilibrium becomes infinite next to theta0")
        return
    stats[f"instances: {inst.family}"] += 1
    stats["most strategy improvements in one system"] = max(
        stats["most strategy improvements in one system"],
        *result.right.iterations, *result.left.iterations)
    for v in range(inst.n):
        stats["vertices"] += 1
        if not close(num_value(result.values[v]), center[v], Decimal(10) ** -100):
            fail(f"{inst.family}: equilibrium at v{v} differs")
        for name, side, truth in (("right", result.right, right), ("left", result.left, left)):
            for m in range(1, order + 1):
                got = num_value(side.coefficients[v][m])
                if not close(got, truth[v][m - 1]):
                    fail(f"{inst.family}: {name} coefficient {m} at v{v}: solver {got:.15g}, "
                         f"samples {truth[v][m - 1]:.15g}; request {inst.request()}")
        if len(result.tight[v]) > 1:
            stats["vertices with several tight options"] += 1
        if not close(right[v][0], left[v][0], Decimal(10) ** -8):
            stats["vertices without a derivative"] += 1
            if result.right.coefficients[v][1] == result.left.coefficients[v][1]:
                fail(f"{inst.family}: v{v} reported differentiable")
        else:
            for m in range(1, order):
                if not close(right[v][m], left[v][m], Decimal(10) ** -8):
                    stats[f"differentiable, sides first differ at order {m + 1}"] += 1
                    break
        if len(result.right.attaining[v]) > 1 or len(result.left.attaining[v]) > 1:
            stats["vertices tied through order 3 on a side"] += 1
        # Every coefficient lies in one quadratic field, even where options from several meet.
        masks = {mask for c in result.right.coefficients[v] + result.left.coefficients[v]
                 for mask in c.terms if mask}
        if len(masks) > 1:
            fail(f"{inst.family}: coefficients at v{v} need two square roots: {masks}")
        sources = {mask for option in result.tight[v] if option.kind == "edge"
                   for mask in result.values[inst.edges[option.edge][0]].terms if mask}
        if len(sources) > 1:
            stats["vertices comparing options from two quadratic fields"] += 1
    for name, flags in MUTANTS.items():
        mutant = es.analyze(network, order, **flags)
        if not germs_match(mutant, center, right, left, order):
            stats[f"mutant caught: {name}"] += 1


# -------------------------------------------------------------------------------- families

def small(rng: random.Random, low: int, high: int, dens=(1, 2, 3, 4)) -> F:
    return F(rng.randint(low, high), rng.choice(dens))


def in_theta(p_t: list[F], theta0: F) -> list[F]:
    return shifted(p_t, -theta0)  # p(theta - theta0)


def edge_through(rng: random.Random, pu: list[F], target: list[F], theta0: F):
    """A matrix polynomial in theta with T(pu(t), t) = target(t) identically, valid near 0."""
    xu, tv = pu[0], target[0]
    c0 = F(rng.randint(0, 3), rng.randint(4, 8)) / max(xu, F(1))
    a0 = c0 * tv + (tv / xu - c0 * tv) * F(rng.randint(1, 9), 10)
    a = [a0, small(rng, -2, 2), small(rng, -2, 2)]
    c = [c0, small(rng, -1, 1)] if c0 > 0 else []
    d = [F(1), small(rng, -1, 1)]
    b = add(mul(target, add(mul(c, pu), d)), scale(mul(a, pu), F(-1)))
    assert b[0] > 0 and a0 * d[0] > b[0] * c0
    return tuple(in_theta(p, theta0) for p in (a, b, c, d))


def designed(rng: random.Random) -> Instance:
    """Prescribed trajectories P_v: on the right x*(theta0 + t) = P_v(t) exactly."""
    n = rng.randint(2, 5)
    theta0 = rng.choice([F(0), F(1, 2), F(-3), F(2, 3)])
    trajectory = [[F(rng.randint(2, 12), rng.randint(1, 3))] +
                  [small(rng, -3, 3, (1, 2, 3)) for _ in range(4)] for _ in range(n)]

    def deviation(order: int) -> list[F]:
        dev = [F(0)] * 6
        dev[order + 1] = -rng.choice([F(1), F(2), F(1, 2)])  # Below the trajectory on the right.
        for i in range(order + 2, 6):
            dev[i] = rng.choice([F(-2), F(-1), F(0), F(1), F(2)])
        return dev

    specs = []
    for _ in range(rng.randint(1, 2)):
        cycle = rng.sample(range(n), rng.randint(1, n))
        bend = rng.random() < 0.4
        for i, v in enumerate(cycle):
            kind = ("dev", rng.randint(0, 2)) if bend and i == 0 else "exact"
            specs.append((v, cycle[(i + 1) % len(cycle)], kind))
    floor_kind = [None] * n
    for v in range(n):
        if not any(t == v and kind == "exact" for _, t, kind in specs):
            if rng.random() < 0.4:
                floor_kind[v] = "exact"
            else:
                specs.append((rng.randrange(n), v, "exact"))
    for _ in range(rng.randint(1, 4)):
        specs.append((rng.randrange(n), rng.randrange(n), ("dev", rng.randint(0, 2))))
    for _ in range(rng.randint(0, 2)):
        specs.append((rng.randrange(n), rng.randrange(n), "low"))
    edges = []
    for s, t, kind in specs:
        if kind == "exact":
            target = trajectory[t]
        elif kind == "low":
            target = [trajectory[t][0] * F(rng.randint(5, 9), 10), small(rng, -2, 2)]
        else:
            target = add(trajectory[t], deviation(kind[1]))
        edges.append((s, t, edge_through(rng, trajectory[s], target, theta0)))
    floors = []
    for v in range(n):
        if floor_kind[v] == "exact":
            floor = trajectory[v]
        else:
            roll = rng.random()
            floor = (add(trajectory[v], deviation(rng.randint(0, 2))) if roll < 0.3 else
                     [trajectory[v][0] * F(rng.randint(0, 9), 10), small(rng, -2, 2)]
                     if roll < 0.6 else [])
        floors.append(in_theta(floor, theta0))
    return Instance(n, theta0, edges, floors, "designed")


def random_mobius(rng: random.Random) -> tuple[F, F, F]:
    a, b, c = small(rng, 0, 6, (1, 2, 3)), small(rng, 1, 6, (1, 2, 3)), small(rng, 0, 4)
    if a <= b * c:
        a = b * c + small(rng, 1, 3, (2,))
    return a, b, c


def perturbed(rng: random.Random, coefficients, theta0: F, extra_b=None):
    """Polynomials in theta from constant (a, b, c) plus small dependence on t = theta - theta0."""
    a, b, c = coefficients
    pa = [a] + ([small(rng, -1, 1, (2, 4)) for _ in range(3)] if a > 0 else [])
    pb = [b] + [small(rng, -1, 1, (2, 4)) for _ in range(3)]
    pc = [c] + ([small(rng, -1, 1, (4, 8))] if c > 0 else [])
    if extra_b is not None:
        pb = add(pb, extra_b)
    return tuple(in_theta(p, theta0) for p in (pa, pb, pc, [F(1)]))


def finite_at(inst: Instance) -> bool:
    return all(v is not mcn.INF for v in mcn.solve(inst.network_at(inst.theta0)).values)


def copies(rng: random.Random) -> Instance:
    """Copies of one component, equal to a chosen order in theta, feeding common vertices."""
    while True:
        theta0 = rng.choice([F(0), F(1, 3), F(-1)])
        size = rng.randint(1, 3)
        base = [(rng.randrange(size), t, random_mobius(rng))
                for t in range(size) for _ in range(rng.choice([1, 1, 2]))]
        base_floors = [rng.choice([F(0), F(1, 2), F(2)]) for _ in range(size)]
        count = rng.choice([2, 3])
        dependence = [perturbed(rng, m, F(0)) for _, _, m in base]  # Shared up to the extras.
        edges, floors = [], []
        for copy in range(count):
            agree = rng.randint(0, 3)  # The copy differs from the shared dependence at agree + 1.
            for (s, t, _), shared in zip(base, dependence):
                extra = [F(0)] * (agree + 1) + [rng.choice([F(-1), F(1)]) / 4]
                a, b, c, d = shared
                edges.append((copy * size + s, copy * size + t,
                              tuple(in_theta(p, theta0) for p in (a, add(b, extra), c, d))))
            floors += [[f] for f in base_floors]
        sink, tail = count * size, count * size + 1
        joint = random_mobius(rng)
        anchor = rng.randrange(size)
        shared_joint = perturbed(rng, joint, theta0)
        for copy in range(count):
            edges.append((copy * size + anchor, sink, shared_joint))
        edges.append((sink, tail, perturbed(rng, random_mobius(rng), theta0)))
        other = rng.randrange(size)
        shared_tail = perturbed(rng, random_mobius(rng), theta0)
        for copy in range(count):
            edges.append((copy * size + other, tail, shared_tail))
        floors += [[F(rng.randint(0, 1))], []]
        floors = [in_theta(f, theta0) for f in floors]
        inst = Instance(count * size + 2, theta0, edges, floors, "copies")
        if finite_at(inst):
            return inst


def generic(rng: random.Random) -> Instance:
    while True:
        theta0 = rng.choice([F(0), F(1, 2), F(-2), F(5, 7)])
        n = rng.randint(1, 5)
        edges = []
        for _ in range(rng.randint(n, n + 4)):
            s, t = rng.randrange(n), rng.randrange(n)
            if rng.random() < 0.15:  # A constant map.
                b = small(rng, 1, 6, (1, 2, 3))
                edges.append((s, t, tuple(in_theta(p, theta0) for p in
                                          ([], [b, small(rng, -1, 1)], [], [F(1)]))))
            else:
                edges.append((s, t, perturbed(rng, random_mobius(rng), theta0)))
        floors = [in_theta([small(rng, -1, 4, (1, 2)), small(rng, -2, 2)], theta0)
                  if rng.random() < 0.6 else [] for _ in range(n)]
        inst = Instance(n, theta0, edges, floors, "generic")
        if finite_at(inst):
            return inst


def mixed(rng: random.Random) -> Instance:
    """Loops with equilibria in different quadratic fields, meeting through maps that are
    constant at theta0 but not nearby, so coefficients from different fields are compared."""
    theta0 = rng.choice([F(0), F(1, 2)])
    field = es.Field()
    loops = []
    while len(loops) < rng.choice([2, 3]):
        a, b, c = random_mobius(rng)
        if c == 0:
            continue
        p = mcn.Mobius.make(a, b, c, 1).least_fixed_point_above(mcn.ZERO)
        if p is mcn.INF or p.q == 0:
            continue
        before = len(field.radicands)
        field.sqrt(p.r)
        if len(field.radicands) > before:
            loops.append((a, b, c))
    k = len(loops)
    sink, tail = k, k + 1
    edges = [(i, i, perturbed(rng, m, theta0)) for i, m in enumerate(loops)]
    level = small(rng, 1, 4, (1, 2))
    for i in range(k):
        weight = small(rng, 1, 4, (1, 2))
        square = in_theta([F(0), F(0), weight, small(rng, -1, 1)], theta0)
        if evaluate(square, theta0 + F(1, 100)) <= 0 or evaluate(square, theta0 - F(1, 100)) <= 0:
            square = in_theta([F(0), F(0), weight], theta0)
        edges.append((i, sink, (square, [level], [], [F(1)])))
    edges.append((sink, tail, perturbed(rng, random_mobius(rng), theta0)))
    edges.append((0, tail, perturbed(rng, random_mobius(rng), theta0)))
    floors = [[] for _ in range(k)] + [[level] if rng.random() < 0.5 else [], []]
    return Instance(k + 2, theta0, edges, floors, "mixed fields")


def yates_brute_force(inst: Instance) -> bool:
    """Every simple cycle composite, from every base, positive at 0 (at theta0)."""
    matrices = [tuple(evaluate(p, inst.theta0) for p in m) for _, _, m in inst.edges]
    for base in range(inst.n):
        stack = [(base, [], {base})]
        while stack:
            v, path, seen = stack.pop()
            for i, (s, t, _) in enumerate(inst.edges):
                if s != v:
                    continue
                if t == base:
                    value = F(0)
                    for j in path + [i]:
                        a, b, c, d = matrices[j]
                        value = (a * value + b) / (c * value + d)
                    if value <= 0:
                        return False
                elif t not in seen:
                    stack.append((t, path + [i], seen | {t}))
    return True


def yates_family(rng: random.Random, stats: Counter, trials: int) -> None:
    for _ in range(trials):
        n = rng.randint(1, 4)
        edges = []
        for _ in range(rng.randint(1, n + 3)):
            roll = rng.random()
            matrix = ((F(0), F(0), F(0), F(1)) if roll < 0.1 else
                      (small(rng, 1, 3), F(0), small(rng, 0, 2), F(1)) if roll < 0.5 else
                      (small(rng, 1, 3) + 2, small(rng, 1, 3), small(rng, 0, 2), F(1)))
            edges.append((rng.randrange(n), rng.randrange(n), tuple([x] if x else []
                                                                     for x in matrix)))
        inst = Instance(n, F(0), edges, [[] for _ in range(n)], "yates")
        expected = yates_brute_force(inst)
        got = es.ParametricNetwork.from_json(inst.request()).yates_violation() is None
        stats["Yates tests"] += 1
        stats["Yates tests failing the hypothesis"] += not expected
        if got != expected:
            fail(f"Yates test: solver {got}, brute force {expected}: {inst.request()}")


def targeted(stats: Counter) -> None:
    for name, request in es.DEMOS.items():
        network = es.ParametricNetwork.from_json(request)
        inst = Instance(len(network.vertices), network.theta0,
                        [(e.source, e.target, e.matrix) for e in network.edges],
                        network.floors, f"demo {name}")
        check(inst, stats)
    rejected = 0
    for request in ({"edges": [{"source": "u", "target": "u", "map": [1, [0, 1], 0, 1]}]},
                    {"edges": [{"source": "u", "target": "u", "map": [[2, 1], 1, 1, 1]}],
                     "theta0": 0}):
        try:
            es.analyze(es.ParametricNetwork.from_json(request))
        except ValueError:
            rejected += 1
    if rejected != 1:  # b = theta is negative on the left; a = 2 + theta is fine near 0.
        fail(f"validity test rejected {rejected} of 2 requests, expected 1")
    lost = es.analyze(es.ParametricNetwork.from_json(
        {"edges": [{"source": "u", "target": "u", "map": [2, 1, 0, 1]}]}))
    dormant = es.analyze(es.ParametricNetwork.from_json(
        {"floors": {"u": 1}, "edges": [{"source": "u", "target": "u", "map": [2, 0, 1, 1]}]}))
    if lost.status != "no finite equilibrium" or dormant.status != "hypothesis fails":
        fail(f"status tests: {lost.status}, {dormant.status}")
    switch = es.analyze(es.ParametricNetwork.from_json(
        {"floors": {"u": [0, 1]}, "edges": [{"source": "u", "target": "v", "map": [1, 1, 0, 1]}]}),
        2)
    expected = {"right": [0, 1, 0], "left": [0, 0, 0]}
    for side_name, side in (("right", switch.right), ("left", switch.left)):
        if [num_value(c) for c in side.coefficients[0]] != expected[side_name]:
            fail(f"switched-on floor, {side_name} germ {side.coefficients[0]}")


def main() -> None:
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    rng = random.Random(20261128)
    started = time.perf_counter()
    stats: Counter = Counter()
    targeted(stats)
    quick = "--quick" in sys.argv
    plan = ((designed, 120 if quick else 500), (copies, 40 if quick else 200),
            (generic, 40 if quick else 200), (mixed, 15 if quick else 60))
    for family, count in plan:
        for _ in range(count):
            check(family(rng), stats)
    yates_family(rng, stats, 300 if quick else 2000)
    elapsed = time.perf_counter() - started
    print(f"Checked in {elapsed:.1f}s (solver {stats.pop('solver seconds'):.1f}s):")
    for key in sorted(stats):
        print(f"  {key}: {stats[key]}")
    for name in MUTANTS:
        if stats[f"mutant caught: {name}"] == 0:
            fail(f"broken variant '{name}' was not caught")
    if FAILURES:
        print(f"{len(FAILURES)} mismatches")
        sys.exit(1)
    print("All checks passed.")


if __name__ == "__main__":
    main()
