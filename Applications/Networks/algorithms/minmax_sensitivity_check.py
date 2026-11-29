#!/usr/bin/env python3
"""Independent check of minmax_sensitivity.py.

Ground truth: exact two-player equilibria at theta0 + j*h, j = +-1, ..., +-SAMPLES, from the nested
strategy iteration of min_max_networks, each confirmed as a fixed point of the min-max operator by
substitution in 140-digit decimals (under (K) at the sample point the finite fixed point is
unique, so the substitution certifies it).  One-sided coefficients come from the Vandermonde
system of the samples on each side.  The checker never forms jets, tight options or linearized
systems.

Families: prescribed polynomial trajectories with ties designed at Max and at Min vertices that
persist through order 0..3 and break at the next order; copies of a component agreeing to a
chosen order and feeding a common Max sink and a common Min chooser; generic random two-player
networks with floors and ceilings crossing zero; networks with tight cycles at value 0 through
both players (the second alternative of (K)); and all-tight networks whose first-order system is
an arbitrary deterministic discounted game, checked against brute force over positional
strategies (and, for encodings of mean-payoff games, against the Zwick-Paterson bound).  Also:
the all-Max case against equilibrium_sensitivity.py, the strict cycle test against brute force,
the counterexamples, and six broken variants that must be caught.  Exits non-zero on mismatch.
"""

from __future__ import annotations

import itertools
import random
import sys
import time
from collections import Counter
from decimal import Decimal, getcontext
from fractions import Fraction as F

import equilibrium_sensitivity as es
import equilibrium_sensitivity_check as esc
import max_coupled_networks as mcn
import min_max_networks as mmn
import minmax_sensitivity as ms

getcontext().prec = 140
SAMPLES = 7
STEP = F(1, 10**7)
ORDER = 4
TOLERANCE = Decimal(10) ** -10
FAILURES: list[str] = []
MUTANTS = {
    "max everywhere": {"max_everywhere": True},
    "no refinement": {"use_refinement": False},
    "no swap on the left": {"left_swap": "none"},
    "swap at Max vertices only": {"left_swap": "max"},
    "swap at Min vertices only": {"left_swap": "min"},
    "one strategy pair": {"one_pair": True},
}


def fail(message: str) -> None:
    FAILURES.append(message)
    print(f"MISMATCH: {message}"[:2000])


dec, close, num_value, surd_value = esc.dec, esc.close, esc.num_value, esc.surd_value
evaluate, small, in_theta, add, mul, scale = (esc.evaluate, esc.small, esc.in_theta, esc.add,
                                              esc.mul, esc.scale)


# ------------------------------------------------------------------------------- instances

class Instance:
    """Edges (source, target, (a, b, c, d)), players, floors and ceilings; polynomials in theta."""

    def __init__(self, n, theta0, edges, is_min, floors, ceilings, family):
        self.n, self.theta0, self.edges = n, theta0, edges
        self.is_min, self.floors, self.ceilings, self.family = is_min, floors, ceilings, family

    def request(self) -> dict:
        def text(p):
            return [str(c) for c in p] if p else "0"
        return {"theta0": str(self.theta0), "vertices": [f"v{i}" for i in range(self.n)],
                "min_vertices": [f"v{i}" for i in range(self.n) if self.is_min[i]],
                "floors": {f"v{v}": text(f) for v, f in enumerate(self.floors)
                           if f and not self.is_min[v]},
                "ceilings": {f"v{v}": text(c) for v, c in enumerate(self.ceilings)
                             if c is not None and self.is_min[v]},
                "edges": [{"id": f"e{i}", "source": f"v{s}", "target": f"v{t}",
                           "map": [text(p) for p in matrix]}
                          for i, (s, t, matrix) in enumerate(self.edges)]}

    def constant(self, v: int, theta: F):
        if self.is_min[v]:
            c = self.ceilings[v]
            return None if c is None else max(F(0), evaluate(c, theta))
        return max(F(0), evaluate(self.floors[v], theta))

    def network_at(self, theta: F) -> mmn.Network:
        edges = [mmn.Edge(s, t, mcn.Mobius.make(*(evaluate(p, theta) for p in m)), str(i))
                 for i, (s, t, m) in enumerate(self.edges)]
        constants = []
        for v in range(self.n):
            c = self.constant(v, theta)
            constants.append(mcn.INF if c is None else mcn.Surd(c))
        return mmn.Network([str(v) for v in range(self.n)], edges, self.is_min, constants)

    def substitution_holds(self, theta: F, values: list[Decimal]) -> bool:
        for v in range(self.n):
            c = self.constant(v, theta)
            best = None if c is None else dec(c)
            for s, t, matrix in self.edges:
                if t == v:
                    a, b, cc, d = (dec(evaluate(p, theta)) for p in matrix)
                    x = (a * values[s] + b) / (cc * values[s] + d)
                    if best is None:
                        best = x
                    else:
                        best = min(best, x) if self.is_min[v] else max(best, x)
            if best is None or not close(best, values[v], Decimal(10) ** -120):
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


class NotK(Exception):
    pass


def solve_exactly(inst: Instance, theta: F) -> list[Decimal] | None:
    solution = mmn.solve(inst.network_at(theta))
    if solution.status == "condition fails":
        raise NotK(f"(K) fails at {theta}")
    if solution.status != "finite":
        return None
    values = [surd_value(value) for value in solution.values]
    if not inst.substitution_holds(theta, values):
        fail(f"{inst.family}: exact solve at {theta} is not a fixed point")
    return values


def one_sided(inst: Instance, center: list[Decimal], sign: int) -> list[list[Decimal]] | None:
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

def germs_match(result: ms.Sensitivity, right, left, order: int) -> bool:
    if result.status != "finite":
        return False
    for v in range(len(right)):
        for side, truth in ((result.right, right), (result.left, left)):
            for m in range(1, order + 1):
                if not close(num_value(side.coefficients[v][m]), truth[v][m - 1]):
                    return False
    return True


def simple_cycles(n: int, arcs):
    """All simple cycles (as edge lists) of a small digraph, each once (least vertex first)."""
    out = []
    for base in range(n):
        stack = [(base, [], {base})]
        while stack:
            v, path, seen = stack.pop()
            for s, t, i in arcs:
                if s != v or t < base:
                    continue
                if t == base:
                    out.append(path + [i])
                elif t not in seen:
                    stack.append((t, path + [i], seen | {t}))
    return out


def mobius_jet(matrix, jet, fld):
    """Power series of (A x + B)/(C x + D) along x = jet; matrix holds Taylor coefficients."""
    a, b, c, d = matrix
    k = len(jet)

    def linear(p, q):
        return [sum((jet[j - i] * p[i] for i in range(j + 1)), fld(q[j])) for j in range(k)]

    top, bottom = linear(a, b), linear(c, d)
    inverse, out = bottom[0].inverse(), []
    for j in range(k):
        acc = top[j]
        for i in range(j):
            acc = acc - out[i] * bottom[j - i]
        out.append(acc * inverse)
    return out


def functional_solve(rows, fld):
    """z_w = shift_w + slope_w * z_source(w) along a functional graph of contracting cycles."""
    z = [None] * len(rows)
    for start in range(len(rows)):
        path, v = [], start
        while v is not None and z[v] is None and v not in path:
            path.append(v)
            v = rows[v][0]
        if v is not None and z[v] is None:
            shift, slope = fld(0), fld(1)
            for w in reversed(path[path.index(v):]):
                shift, slope = rows[w][1] + rows[w][2] * shift, rows[w][2] * slope
            z[v] = shift / (1 - slope)
        for w in reversed(path):
            if z[w] is None:
                u, s, t = rows[w]
                z[w] = s if u is None else s + t * z[u]
    return z


def lex_compare(first, second, side: str) -> int:
    for j, (x, y) in enumerate(zip(first, second)):
        sign = (x - y).sign() * (-1 if side == "left" and j % 2 else 1)
        if sign:
            return sign
    return 0


def pair_germs(inst: Instance, result: ms.Sensitivity, order: int, stats: Counter) -> None:
    """Germ = lex-min over Min strategies tight at theta0 of lex-max over tight Max strategies
    of the jets of strategy-pair values (Proposition L), from own power series."""
    fld, values = result.field, result.values
    series = [[(esc.shifted(p, inst.theta0) + [F(0)] * (order + 1))[:order + 1] for p in m]
              for _, _, m in inst.edges]
    slopes = []
    for i, (s, t, _) in enumerate(inst.edges):
        a, b, c, d = (fld(x[0]) for x in series[i])
        slopes.append((a * d - b * c) / ((c * values[s] + d) * (c * values[s] + d)))
    seeds = {}
    for side in ("right", "left"):
        for v in range(inst.n):
            if inst.is_min[v]:
                if inst.ceilings[v] is None:
                    continue
                p = (esc.shifted(inst.ceilings[v], inst.theta0) + [F(0)] * (order + 1))
                full = esc.shifted(inst.ceilings[v], inst.theta0)
                first = next(((j, x) for j, x in enumerate(full) if x), None)
                positive = first is not None and (first[1] > 0) == (side == "right"
                                                                    or first[0] % 2 == 0)
                seeds[side, v, "constant"] = p[:order + 1] if positive else [F(0)] * (order + 1)
            else:
                seeds[side, v, "zero"] = [F(0)] * (order + 1)
                if inst.floors[v]:
                    p = esc.shifted(inst.floors[v], inst.theta0) + [F(0)] * (order + 1)
                    seeds[side, v, "constant"] = p[:order + 1]
    tight = []
    for v in range(inst.n):
        options = []
        for key in (("right", v, "zero"), ("right", v, "constant")):
            if key in seeds:
                at0 = (F(0) if key[2] == "zero" else
                       max(F(0), evaluate(inst.ceilings[v], inst.theta0)) if inst.is_min[v]
                       else evaluate(inst.floors[v], inst.theta0))  # Floors are not clipped.
                if values[v] == at0:
                    options.append(("seed", key[2]))
        for i, (s, t, _) in enumerate(inst.edges):
            if t == v and mobius_jet(series[i], [values[s]], fld)[0] == values[v]:
                options.append(("edge", i))
        tight.append(options)
    count = 1
    for options in tight:
        count *= len(options)
    if count > 400:
        stats["pair-germ formula skipped (too many tight pairs)"] += 1
        return
    maxers = [v for v in range(inst.n) if not inst.is_min[v]]
    miners = [v for v in range(inst.n) if inst.is_min[v]]
    for side, mine in (("right", result.right), ("left", result.left)):
        table = {}
        for sigma in itertools.product(*(tight[v] for v in maxers)):
            for tau in itertools.product(*(tight[v] for v in miners)):
                choice = [None] * inst.n
                for v, c in zip(maxers + miners, sigma + tau):
                    choice[v] = c
                jets = [[values[v]] for v in range(inst.n)]
                for m in range(1, order + 1):
                    rows = []
                    for v in range(inst.n):
                        kind, data = choice[v]
                        if kind == "seed":
                            rows.append((None, fld(seeds[side, v, data][m]), fld(0)))
                        else:
                            u = inst.edges[data][0]
                            shift = mobius_jet(series[data], jets[u][:m] + [fld(0)], fld)[m]
                            rows.append((u, shift, slopes[data]))
                    for v, x in enumerate(functional_solve(rows, fld)):
                        jets[v].append(x)
                table[sigma, tau] = jets
        for v in range(inst.n):
            best = None
            for tau in itertools.product(*(tight[w] for w in miners)):
                inner = None
                for sigma in itertools.product(*(tight[w] for w in maxers)):
                    jet = table[sigma, tau][v]
                    if inner is None or lex_compare(jet, inner, side) > 0:
                        inner = jet
                if best is None or lex_compare(inner, best, side) < 0:
                    best = inner
            if any(x != y for x, y in zip(best, mine.coefficients[v])):
                fail(f"{inst.family}: pair-germ formula differs at v{v} on the {side}: "
                     f"{[str(x) for x in best]} vs {[str(x) for x in mine.coefficients[v]]}")
    stats["pair-germ formula (lexmin-lexmax over tight strategy pairs) checked"] += 1
    stats["most tight strategy pairs in one instance"] = max(
        stats["most tight strategy pairs in one instance"], count)


def check(inst: Instance, stats: Counter, order: int = ORDER, mutants: bool = True):
    request = inst.request()
    network = ms.MinMaxParametricNetwork.from_json(request)
    started = time.perf_counter()
    result = ms.analyze(network, order)
    stats["solver seconds"] += time.perf_counter() - started
    if result.status == "hypothesis fails":
        stats[f"skipped, (K) fails at theta0: {inst.family}"] += 1
        return None
    try:
        center = solve_exactly(inst, inst.theta0)
        if center is None:
            if result.status != "no finite equilibrium":
                fail(f"{inst.family}: infinite equilibrium reported as {result.status}")
            stats["no finite equilibrium"] += 1
            return None
        if result.status == "degenerate tight cycle":
            if result.k_plus:
                fail(f"{inst.family}: degenerate tight cycle under (K+): {request}")
            stats[f"skipped, degenerate tight cycle: {inst.family}"] += 1
            return None
        if result.status != "finite":
            fail(f"{inst.family}: finite equilibrium reported as {result.status}")
            return None
        right, left = one_sided(inst, center, 1), one_sided(inst, center, -1)
    except NotK as error:
        if result.k_plus:
            fail(f"{inst.family}: {error} although (K+) holds at theta0: {request}")
        stats[f"skipped, (K) fails next to theta0: {inst.family}"] += 1
        return None
    if right is None or left is None:
        fail(f"{inst.family}: equilibrium becomes infinite next to theta0")
        return None
    stats[f"instances: {inst.family}"] += 1
    for side in (result.right, result.left):
        for outer, inner in side.iterations:
            stats["most outer iterations in one system"] = max(
                stats["most outer iterations in one system"], outer)
            stats["most evaluations in one system"] = max(
                stats["most evaluations in one system"], inner)
    # (C) against brute force over the simple cycles of the tight edges.
    arcs = [(inst.edges[o.edge][0], v, o.edge) for v in range(inst.n) for o in result.tight[v]
            if o.kind == "edge"]
    if inst.n <= 7:
        for cycle in simple_cycles(inst.n, arcs):
            product = result.field(1)
            for i in cycle:
                product = product * result.slopes[i]
            if product >= 1:
                fail(f"{inst.family}: tight cycle {cycle} with slope product {product}")
            stats["tight simple cycles checked for contraction"] += 1
            if all(center[inst.edges[i][0]] == 0 for i in cycle):
                stats["tight simple cycles at value 0"] += 1
            if len({inst.is_min[inst.edges[i][1]] for i in cycle}) == 2:
                stats["tight simple cycles through both players"] += 1
    for v in range(inst.n):
        stats["vertices"] += 1
        player = "Min" if inst.is_min[v] else "Max"
        if not close(num_value(result.values[v]), center[v], Decimal(10) ** -100):
            fail(f"{inst.family}: equilibrium at v{v} differs")
        for name, side, truth in (("right", result.right, right), ("left", result.left, left)):
            for m in range(1, order + 1):
                got = num_value(side.coefficients[v][m])
                if not close(got, truth[v][m - 1]):
                    fail(f"{inst.family}: {name} coefficient {m} at v{v} ({player}): solver "
                         f"{got:.15g}, samples {truth[v][m - 1]:.15g}; request {request}")
        if len(result.tight[v]) > 1:
            stats[f"{player} vertices with several tight options"] += 1
        if len(result.right.attaining[v]) > 1 or len(result.left.attaining[v]) > 1:
            stats[f"{player} vertices tied through order {order} on a side"] += 1
        d_right, d_left = right[v][0], left[v][0]
        if not close(d_right, d_left, Decimal(10) ** -8):
            stats[f"{player} vertices without a derivative"] += 1
            convex = d_right > d_left
            stats[f"{player} vertices with a {'convex' if convex else 'concave'} kink"] += 1
            if result.right.coefficients[v][1] == result.left.coefficients[v][1]:
                fail(f"{inst.family}: v{v} reported differentiable")
        else:
            for m in range(1, order):
                if not close(right[v][m], left[v][m], Decimal(10) ** -8):
                    stats[f"differentiable, sides first differ at order {m + 1}"] += 1
                    break
        masks = {mask for c in result.right.coefficients[v] + result.left.coefficients[v]
                 for mask in c.terms if mask}
        if len(masks) > 1:
            fail(f"{inst.family}: coefficients at v{v} need two square roots: {masks}")
    pair_germs(inst, result, order, stats)
    if mutants:
        for name, flags in MUTANTS.items():
            if not germs_match(ms.analyze(network, order, **flags), right, left, order):
                stats[f"mutant caught: {name}"] += 1
    return result


# -------------------------------------------------------------------------------- families

def deviation(rng: random.Random, order: int, sign: int) -> list[F]:
    """Zero through `order`, then sign * positive at order + 1 (above or below on the right)."""
    dev = [F(0)] * 6
    dev[order + 1] = sign * rng.choice([F(1), F(2), F(1, 2)])
    for i in range(order + 2, 6):
        dev[i] = rng.choice([F(-2), F(-1), F(0), F(1), F(2)])
    return dev


def designed(rng: random.Random) -> Instance:
    """Trajectories P_v: x*(theta0 + t) = P_v(t) on the right; ties at both players by design."""
    n = rng.randint(2, 5)
    theta0 = rng.choice([F(0), F(1, 2), F(-3), F(2, 3)])
    is_min = [rng.random() < 0.5 for _ in range(n)]
    trajectory = [[F(rng.randint(2, 12), rng.randint(1, 3))] +
                  [small(rng, -3, 3, (1, 2, 3)) for _ in range(4)] for _ in range(n)]
    sign = [1 if flag else -1 for flag in is_min]  # Losing options lie above at Min vertices.
    specs = []
    for _ in range(rng.randint(1, 2)):
        cycle = rng.sample(range(n), rng.randint(1, n))
        bend = rng.random() < 0.4
        for i, v in enumerate(cycle):
            kind = ("dev", rng.randint(0, 3)) if bend and i == 0 else "exact"
            specs.append((v, cycle[(i + 1) % len(cycle)], kind))
    constant_kind = [None] * n
    for v in range(n):
        if not any(t == v and kind == "exact" for _, t, kind in specs):
            if rng.random() < 0.4:
                constant_kind[v] = "exact"
            else:
                specs.append((rng.randrange(n), v, "exact"))
    for _ in range(rng.randint(1, 5)):
        specs.append((rng.randrange(n), rng.randrange(n), ("dev", rng.randint(0, 3))))
    for _ in range(rng.randint(0, 2)):
        specs.append((rng.randrange(n), rng.randrange(n), "off"))
    edges = []
    for s, t, kind in specs:
        if kind == "exact":
            target = trajectory[t]
        elif kind == "off":
            factor = F(rng.randint(11, 19), 10) if is_min[t] else F(rng.randint(5, 9), 10)
            target = [trajectory[t][0] * factor, small(rng, -2, 2)]
        else:
            target = add(trajectory[t], deviation(rng, kind[1], sign[t]))
        edges.append((s, t, esc.edge_through(rng, trajectory[s], target, theta0)))
    floors, ceilings = [], []
    for v in range(n):
        roll = rng.random()
        if constant_kind[v] == "exact":
            constant = trajectory[v]
        elif roll < 0.3:
            constant = add(trajectory[v], deviation(rng, rng.randint(0, 3), sign[v]))
        elif roll < 0.6:
            factor = F(rng.randint(11, 19), 10) if is_min[v] else F(rng.randint(0, 9), 10)
            constant = [trajectory[v][0] * factor, small(rng, -2, 2)]
        else:
            constant = None
        poly = in_theta(constant, theta0) if constant is not None else None
        floors.append(poly if (poly and not is_min[v]) else [])
        ceilings.append(poly if is_min[v] else None)
    return Instance(n, theta0, edges, is_min, floors, ceilings, "designed")


def finite_at(inst: Instance) -> bool:
    solution = mmn.solve(inst.network_at(inst.theta0))
    return solution.status == "finite"


def copies(rng: random.Random) -> Instance:
    """Copies of one two-player component, equal to a chosen order, meeting at a Max sink and a
    Min chooser."""
    while True:
        theta0 = rng.choice([F(0), F(1, 3), F(-1)])
        size = rng.randint(1, 3)
        base = [(rng.randrange(size), t, esc.random_mobius(rng))
                for t in range(size) for _ in range(rng.choice([1, 1, 2]))]
        base_min = [rng.random() < 0.4 for _ in range(size)]
        base_constants = [rng.choice([F(0), F(1, 2), F(2)]) for _ in range(size)]
        count = rng.choice([2, 3])
        dependence = [esc.perturbed(rng, m, F(0)) for _, _, m in base]
        edges, is_min, floors, ceilings = [], [], [], []
        for copy in range(count):
            agree = rng.randint(0, 3)
            for (s, t, _), shared in zip(base, dependence):
                extra = [F(0)] * (agree + 1) + [rng.choice([F(-1), F(1)]) / 4]
                a, b, c, d = shared
                edges.append((copy * size + s, copy * size + t,
                              tuple(in_theta(p, theta0) for p in (a, add(b, extra), c, d))))
            for v in range(size):
                is_min.append(base_min[v])
                floors.append([] if base_min[v] else [base_constants[v]])
                ceilings.append([base_constants[v] + 3] if base_min[v] and rng.random() < 0.3
                                else None)
        sink, chooser, tail = count * size, count * size + 1, count * size + 2
        is_min += [False, True, rng.random() < 0.5]
        floors += [[F(rng.randint(0, 1))], [], []]
        ceilings += [None, None, None]
        anchor, other = rng.randrange(size), rng.randrange(size)
        shared_joint = esc.perturbed(rng, esc.random_mobius(rng), theta0)
        shared_choice = esc.perturbed(rng, esc.random_mobius(rng), theta0)
        for copy in range(count):
            edges.append((copy * size + anchor, sink, shared_joint))
            edges.append((copy * size + other, chooser, shared_choice))
        edges.append((sink, tail, esc.perturbed(rng, esc.random_mobius(rng), theta0)))
        edges.append((chooser, tail, esc.perturbed(rng, esc.random_mobius(rng), theta0)))
        floors = [in_theta(f, theta0) for f in floors]
        ceilings = [None if c is None else in_theta(c, theta0) for c in ceilings]
        inst = Instance(count * size + 3, theta0, edges, is_min, floors, ceilings, "copies")
        if finite_at(inst):
            return inst


def generic(rng: random.Random) -> Instance:
    while True:
        theta0 = rng.choice([F(0), F(1, 2), F(-2), F(5, 7)])
        n = rng.randint(1, 5)
        is_min = [rng.random() < 0.5 for _ in range(n)]
        edges = []
        for _ in range(rng.randint(n, n + 4)):
            s, t = rng.randrange(n), rng.randrange(n)
            if rng.random() < 0.15:
                b = small(rng, 1, 6, (1, 2, 3))
                edges.append((s, t, tuple(in_theta(p, theta0) for p in
                                          ([], [b, small(rng, -1, 1)], [], [F(1)]))))
            else:
                edges.append((s, t, esc.perturbed(rng, esc.random_mobius(rng), theta0)))
        floors = [in_theta([small(rng, -1, 4, (1, 2)), small(rng, -2, 2)], theta0)
                  if not is_min[v] and rng.random() < 0.6 else [] for v in range(n)]
        ceilings = [in_theta([small(rng, -1, 6, (1, 2)), small(rng, -2, 2)], theta0)
                    if is_min[v] and rng.random() < 0.5 else None for v in range(n)]
        inst = Instance(n, theta0, edges, is_min, floors, ceilings, "generic")
        if finite_at(inst):
            return inst


def zero_cycles(rng: random.Random) -> Instance:
    """Edges with b(theta0) = 0 and slope at most 9/10 at 0, so cycles tight at value 0 occur
    through both players; b vanishes to even order, keeping (V) on both sides."""
    while True:
        theta0 = rng.choice([F(0), F(1, 2), F(-1)])
        n = rng.randint(1, 5)
        is_min = [rng.random() < 0.5 for _ in range(n)]
        edges = []
        for _ in range(rng.randint(n, n + 4)):
            s, t = rng.randrange(n), rng.randrange(n)
            roll = rng.random()
            if roll < 0.7:
                a0, c0 = F(rng.randint(1, 9), 10), rng.choice([F(0), F(1, 2), F(1), F(2)])
                b2 = small(rng, 0, 2, (1, 2, 4))
                b = ([F(0), F(0), b2, small(rng, -2, 2)] if b2 else
                     [F(0), F(0), F(0), F(0), rng.choice([F(0), F(1, 2), F(1)])])
                a = [a0, small(rng, -1, 1, (4,))]
                c = [c0, small(rng, -1, 1, (4,))] if c0 else []
                edges.append((s, t, tuple(in_theta(p, theta0) for p in (a, b, c, [F(1)]))))
            elif roll < 0.9:
                edges.append((s, t, esc.perturbed(rng, esc.random_mobius(rng), theta0)))
            else:  # The zero map at theta0, but not nearby.
                edges.append((s, t, tuple(in_theta(p, theta0) for p in
                                          ([], [F(0), F(0), small(rng, 1, 3)], [], [F(1)]))))
        floors, ceilings = [], []
        for v in range(n):
            roll = rng.random()
            if is_min[v]:
                floors.append([])
                if roll < 0.4 and any(t == v for _, t, _ in edges):
                    ceilings.append(None)
                elif roll < 0.6:
                    ceilings.append(in_theta([small(rng, 1, 3)], theta0))
                elif roll < 0.8:
                    ceilings.append(in_theta([F(0), small(rng, -2, 2, (1, 2))], theta0))
                else:
                    ceilings.append(in_theta([F(0), F(0), small(rng, 1, 2, (1, 2))], theta0))
            else:
                ceilings.append(None)
                floors.append([] if roll < 0.4 else
                              in_theta([F(0), small(rng, -2, 2, (1, 2))], theta0) if roll < 0.7
                              else in_theta([F(0), F(0), small(rng, -1, 2, (1, 2))], theta0))
        inst = Instance(n, theta0, edges, is_min, floors, ceilings, "zero cycles")
        network = ms.MinMaxParametricNetwork.from_json(inst.request())
        if network.k_plus_violation() is None and finite_at(inst):
            return inst


def discounted_game(rng: random.Random, n: int, moves: int, discounts, rewards):
    """Network whose values are all 1 at theta0 = 0 and every edge tight there; its first-order
    system is z_v = opt over moves v -> u of (s + lambda z_u), a deterministic discounted game."""
    is_min = [rng.random() < 0.5 for _ in range(n)]
    edges, data = [], []
    for v in range(n):
        for _ in range(rng.randint(1, moves)):
            u, lam, s = rng.randrange(n), discounts(), rewards()
            edges.append((u, v, ([lam] if lam else [], [1 - lam, s], [], [F(1)])))
            data.append((u, v, lam, s))
    inst = Instance(n, F(0), edges, is_min, [[] for _ in range(n)], [None] * n, "discounted")
    return inst, data


def game_values(n: int, is_min, data, swap: bool = False) -> list[F]:
    """max over Max strategies of min over Min strategies, per vertex, by enumeration."""
    incoming = [[i for i, (_, v, _, _) in enumerate(data) if v == w] for w in range(n)]
    maxers = [v for v in range(n) if is_min[v] == swap]
    miners = [v for v in range(n) if is_min[v] != swap]

    def pair_value(choice):
        values: list[F | None] = [None] * n
        for start in range(n):
            path, v = [], start
            while values[v] is None and v not in path:
                path.append(v)
                v = data[choice[v]][0]
            if values[v] is None:  # Closed a cycle at v.
                cycle = path[path.index(v):]
                shift, slope = F(0), F(1)
                for w in reversed(cycle):
                    _, _, lam, s = data[choice[w]]
                    shift, slope = s + lam * shift, lam * slope
                values[v] = shift / (1 - slope)
            for w in reversed(path):
                if values[w] is None:
                    u, _, lam, s = data[choice[w]]
                    values[w] = s + lam * values[u]
        return values

    best = [None] * n
    for sigma in itertools.product(*(incoming[v] for v in maxers)):
        worst = [None] * n
        for tau in itertools.product(*(incoming[v] for v in miners)):
            choice = [0] * n
            for v, c in zip(maxers, sigma):
                choice[v] = c
            for v, c in zip(miners, tau):
                choice[v] = c
            values = pair_value(choice)
            worst = [x if w is None else min(w, x) for w, x in zip(worst, values)]
        best = [w if b is None else max(b, w) for b, w in zip(best, worst)]
    return best  # type: ignore[return-value]


def discounted_family(rng: random.Random, stats: Counter, trials: int, sampled: int) -> None:
    for trial in range(trials):
        n = rng.randint(2, 6)
        inst, data = discounted_game(rng, n, 3 if n <= 4 else 2,
                                     lambda: F(rng.randint(0, 9), 10),
                                     lambda: small(rng, -3, 3, (1, 2)))
        network = ms.MinMaxParametricNetwork.from_json(inst.request())
        result = ms.analyze(network, 2)
        if result.status != "finite":
            fail(f"discounted game: status {result.status}")
            continue
        for side, swap in ((result.right, False), (result.left, True)):
            truth = game_values(n, inst.is_min, data, swap)
            for v in range(n):
                if side.coefficients[v][1] != truth[v] or side.coefficients[v][2] != 0:
                    fail(f"discounted game: order-1 coefficient {side.coefficients[v][1]} at "
                         f"v{v}, game value {truth[v]}; request {inst.request()}")
            for outer, inner in side.iterations:
                stats["discounted games: most outer iterations"] = max(
                    stats["discounted games: most outer iterations"], outer)
                stats["discounted games: most evaluations"] = max(
                    stats["discounted games: most evaluations"], inner)
        stats["discounted games vs enumeration"] += 1
        if trial < sampled:
            check(inst, stats, 3)


def mean_payoff_family(rng: random.Random, stats: Counter, trials: int) -> None:
    """Zwick-Paterson (Theorem 9): with discount lambda and rewards (1 - lambda) w, the first-order
    coefficient is within 2 n (1 - lambda) W of the mean-payoff value.  With
    lambda = 1 - 1/(4 n^3 W) that is 1/(2 n^2), so the nearest rational with denominator at most
    n is the value."""
    for _ in range(trials):
        n, w_max = rng.randint(2, 5), rng.randint(1, 5)
        lam = 1 - F(1, 4 * n ** 3 * w_max)
        weights = []
        inst, data = discounted_game(rng, n, 2, lambda: lam,
                                     lambda: weights.append(rng.randint(-w_max, w_max))
                                     or (1 - lam) * weights[-1])
        result = ms.analyze(ms.MinMaxParametricNetwork.from_json(inst.request()), 1)
        # Mean-payoff values by enumeration: discount 1 replaced by cycle means.
        means = mean_payoff_values(n, inst.is_min, [(u, v, w) for (u, v, _, _), w
                                                     in zip(data, weights)])
        bound = 2 * n * (1 - lam) * w_max
        for v in range(n):
            got = result.right.coefficients[v][1]
            if not (means[v] - bound <= got <= means[v] + bound):
                fail(f"mean payoff: coefficient {got} vs value {means[v]} at v{v}")
            # The rounding of Zwick and Paterson recovers the value exactly.
            candidates = [F(p, q) for q in range(1, n + 1)
                          for p in range(-w_max * q, w_max * q + 1)]
            nearest = min(candidates, key=lambda x: abs(dec(x) - got.value(60)))
            if nearest != means[v]:
                fail(f"mean payoff: rounding gives {nearest}, value {means[v]}")
        stats["mean-payoff games recovered from first-order germs"] += 1


def mean_payoff_values(n: int, is_min, moves) -> list[F]:
    incoming = [[i for i, (_, v, _) in enumerate(moves) if v == w] for w in range(n)]
    maxers = [v for v in range(n) if not is_min[v]]
    miners = [v for v in range(n) if is_min[v]]

    def means(choice):
        out = []
        for start in range(n):
            path, v = [], start
            while v not in path:
                path.append(v)
                v = moves[choice[v]][0]
            cycle = path[path.index(v):]
            out.append(F(sum(moves[choice[w]][2] for w in cycle), len(cycle)))
        return out

    best = [None] * n
    for sigma in itertools.product(*(incoming[v] for v in maxers)):
        worst = [None] * n
        for tau in itertools.product(*(incoming[v] for v in miners)):
            choice = [0] * n
            for v, c in zip(maxers, sigma):
                choice[v] = c
            for v, c in zip(miners, tau):
                choice[v] = c
            worst = [x if w is None else min(w, x) for w, x in zip(worst, means(choice))]
        best = [w if b is None else max(b, w) for b, w in zip(best, worst)]
    return best  # type: ignore[return-value]


# ------------------------------------------------------------------- the all-Max special case

def all_max_family(rng: random.Random, stats: Counter, plan) -> None:
    """With no Min vertex the solver must reproduce equilibrium_sensitivity.py exactly."""
    for family, count in plan:
        for _ in range(count):
            inst = family(rng)
            request = inst.request()
            ours = ms.analyze(ms.MinMaxParametricNetwork.from_json(request), 3)
            theirs = es.analyze(es.ParametricNetwork.from_json(request), 3)
            if theirs.status == "hypothesis fails":
                stats["all-Max: outside the Yates class, not compared"] += 1
                continue
            if ours.status != theirs.status:
                fail(f"all-Max: status {ours.status} vs {theirs.status}: {request}")
                continue
            stats["all-Max instances compared with equilibrium_sensitivity"] += 1
            if ours.status != "finite":
                continue
            for v in range(inst.n):
                for mine, other in ((ours.right, theirs.right), (ours.left, theirs.left)):
                    for c1, c2 in zip(mine.coefficients[v], other.coefficients[v]):
                        stats["all-Max coefficients compared"] += 1
                        if not close(num_value(c1), num_value(c2), Decimal(10) ** -100):
                            fail(f"all-Max: coefficient {c1} vs {c2} at v{v}: {request}")
                    names = sorted((o.kind, o.edge) for o in mine.attaining[v])
                    their_names = sorted((o.kind, o.edge) for o in other.attaining[v])
                    if names != their_names:
                        fail(f"all-Max: attaining options differ at v{v}")


# ------------------------------------------------------------------ hypotheses and examples

def k_plus_brute_force(inst: Instance) -> bool:
    """Every simple-cycle composite, from every base, has h(0) > 0 or h'(0) < 1 at theta0."""
    matrices = [tuple(evaluate(p, inst.theta0) for p in m) for _, _, m in inst.edges]
    arcs = [(s, t, i) for i, (s, t, _) in enumerate(inst.edges)]
    for cycle in simple_cycles(inst.n, arcs):
        for shift in range(len(cycle)):
            order = cycle[shift:] + cycle[:shift]
            a, b, c, d = F(1), F(0), F(0), F(1)  # Identity; compose later edges on the left.
            for i in order:
                ea, eb, ec, ed = matrices[i]
                a, b, c, d = ea * a + eb * c, ea * b + eb * d, ec * a + ed * c, ec * b + ed * d
            if b == 0 and (a * d - b * c) / (d * d) >= 1:
                return False
    return True


def k_plus_family(rng: random.Random, stats: Counter, trials: int) -> None:
    for _ in range(trials):
        n = rng.randint(1, 4)
        edges = []
        for _ in range(rng.randint(1, n + 3)):
            roll = rng.random()
            matrix = ((F(0), F(0), F(0), F(1)) if roll < 0.1 else
                      (small(rng, 1, 4, (1, 2, 3)), F(0), small(rng, 0, 2), small(rng, 1, 3))
                      if roll < 0.7 else
                      (small(rng, 1, 3) + 2, small(rng, 1, 3), small(rng, 0, 2), F(1)))
            edges.append((rng.randrange(n), rng.randrange(n),
                          tuple([x] if x else [] for x in matrix)))
        inst = Instance(n, F(0), edges, [False] * n, [[] for _ in range(n)], [None] * n, "K+")
        expected = k_plus_brute_force(inst)
        got = ms.MinMaxParametricNetwork.from_json(inst.request()).k_plus_violation() is None
        stats["strict cycle tests"] += 1
        stats["strict cycle tests failing"] += not expected
        if got != expected:
            fail(f"(K+) test: solver {got}, brute force {expected}: {inst.request()}")


def targeted(stats: Counter) -> None:
    for name, request in ms.DEMOS.items():
        network = ms.MinMaxParametricNetwork.from_json(request)
        inst = Instance(len(network.vertices), network.theta0,
                        [(e.source, e.target, e.matrix) for e in network.edges],
                        network.is_min, network.floors, network.ceilings, f"demo {name}")
        if name != "degenerate":
            check(inst, stats)
    # Concave kink at a Max vertex: exact closed forms on each side of the designer-link demo.
    link = ms.analyze(ms.MinMaxParametricNetwork.from_json(ms.DEMOS["designer link"]), 4)
    right = [2 * (F(1, 3) ** j + (F(1, 3) ** (j - 1) if j else 0)) for j in range(5)]
    left = [2 * (F(1, 2) ** j + (F(1, 2) ** (j - 1) if j else 0)) for j in range(5)]
    if link.right.coefficients[0] != right or link.left.coefficients[0] != left:
        fail(f"designer link: {link.right.coefficients[0]} {link.left.coefficients[0]}")
    if not link.right.coefficients[0][1] < link.left.coefficients[0][1]:
        fail("designer link: expected a concave kink at the Max vertex")
    stats["exact closed forms matched (designer link)"] += 1
    # Counterexample 1: degenerate multiplier 1 on a tight cycle at 0, at a Max and a Min vertex.
    for flavour in ("max", "min"):
        request = dict(ms.DEMOS["degenerate"])
        if flavour == "min":
            request = {**request, "min_vertices": ["v"], "ceilings": {"v": 1}}
        network = ms.MinMaxParametricNetwork.from_json(request)
        result = ms.analyze(network, 2)
        if result.status != "degenerate tight cycle" or result.k_plus:
            fail(f"counterexample 1 ({flavour}): status {result.status}")
        inst = Instance(1, F(0), [(0, 0, network.edges[0].matrix)], network.is_min,
                        network.floors, network.ceilings, "counterexample 1")
        center = solve_exactly(inst, F(0))
        r, l = one_sided(inst, center, 1), one_sided(inst, center, -1)
        if not (close(r[0][0], Decimal(1)) and close(r[0][1], Decimal(0))
                and close(l[0][0], Decimal(-1)) and close(l[0][1], Decimal(0))):
            fail(f"counterexample 1 ({flavour}): x* is not |theta|: {r[0][:2]} {l[0][:2]}")
        # The order-1 system z = opt(0 [bottom or ceiling-free], 0 + 1*z) has a ray of solutions.
        series = [es.taylor(p, F(0), 1) for p in network.edges[0].matrix]
        fld = es.Field()
        shift = es.transport(series, [fld(0), fld(0)])[1]
        if not (shift == 0 and result.slopes[0] == 1):
            fail("counterexample 1: shift and slope are not 0 and 1")
        stats["counterexample 1: degenerate tight cycle, x* = |theta|, ray of solutions"] += 1
    # Counterexample 2: (K) at theta0, two finite fixed points just right of it.
    request = {"vertices": ["v"], "min_vertices": ["v"], "ceilings": {"v": 1},
               "edges": [{"source": "v", "target": "v", "map": [[1, 1], 0, 1, 1]}]}
    network = ms.MinMaxParametricNetwork.from_json(request)
    if mmn.condition_k(network.at(F(0))) is not None or network.k_plus_violation() is None:
        fail("counterexample 2: expected (K) but not (K+) at theta0")
    right_net = network.at(F(1, 100))
    if mmn.condition_k(right_net) is None or mmn.condition_k(network.at(F(-1, 100))) is not None:
        fail("counterexample 2: (K) should fail exactly on the right")
    for y in (mcn.ZERO, mcn.Surd(F(1, 100))):
        if mcn.compare(right_net.bellman([y])[0], y) != 0:
            fail(f"counterexample 2: {y} is not a fixed point at theta = 1/100")
    if ms.analyze(network, 2).status != "degenerate tight cycle":
        fail("counterexample 2: tight loop with slope 1 not flagged")
    stats["counterexample 2: (K) at theta0, two finite fixed points at theta0 + 1/100"] += 1
    # A ceiling switched on at theta0 = 0: right germ (0, 1, 0), left germ (0, 0, 0).
    switch = ms.analyze(ms.MinMaxParametricNetwork.from_json(
        {"vertices": ["u", "v"], "min_vertices": ["v"], "ceilings": {"v": [0, 1]},
         "floors": {"u": 5}, "edges": [{"source": "u", "target": "v", "map": [1, 1, 0, 1]}]}), 2)
    if (switch.right.coefficients[1] != [0, 1, 0] or switch.left.coefficients[1] != [0, 0, 0]):
        fail(f"switched-on ceiling: {switch.right.coefficients[1]} {switch.left.coefficients[1]}")
    rejected = 0
    for request in ({"edges": [{"source": "u", "target": "u", "map": [1, [0, 1], 0, 1]}]},
                    {"edges": [{"source": "u", "target": "u", "map": [[2, 1], 1, 1, 1]}]}):
        try:
            ms.analyze(ms.MinMaxParametricNetwork.from_json(request))
        except ValueError:
            rejected += 1
    if rejected != 1:
        fail(f"validity test rejected {rejected} of 2 requests, expected 1")
    statuses = [ms.analyze(ms.MinMaxParametricNetwork.from_json(r)).status for r in (
        {"vertices": ["p", "q"], "min_vertices": ["q"],
         "edges": [{"source": "p", "target": "q", "map": [2, 1, 0, 1]},
                   {"source": "q", "target": "p", "map": [1, 0, 0, 1]}]},
        {"vertices": ["v"], "min_vertices": ["v"], "ceilings": {"v": 1},
         "edges": [{"source": "v", "target": "v", "map": [2, 0, 0, 1]}]})]
    if statuses != ["no finite equilibrium", "hypothesis fails"]:
        fail(f"status tests: {statuses}")


def main() -> None:
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    rng = random.Random(20261128)
    started = time.perf_counter()
    stats: Counter = Counter()
    quick = "--quick" in sys.argv
    targeted(stats)
    plan = ((designed, 70 if quick else 400), (copies, 20 if quick else 150),
            (generic, 30 if quick else 200), (zero_cycles, 30 if quick else 200))
    for family, count in plan:
        for _ in range(count):
            check(family(rng), stats)
    discounted_family(rng, stats, 50 if quick else 400, 6 if quick else 40)
    mean_payoff_family(rng, stats, 15 if quick else 100)
    all_max_family(rng, stats, ((esc.designed, 30 if quick else 200),
                                (esc.copies, 10 if quick else 60),
                                (esc.generic, 10 if quick else 60),
                                (esc.mixed, 8 if quick else 40)))
    k_plus_family(rng, stats, 300 if quick else 2000)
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
