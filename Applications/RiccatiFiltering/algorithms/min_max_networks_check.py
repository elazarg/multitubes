#!/usr/bin/env python3
"""Exhaustive and randomized checks for min_max_networks.py and the claims of its note.

Part A works on finite chains with arbitrary monotone edge maps and enumerates every fixed
point by brute force.  It checks generation relative to one player's tight strategy, and counts
the failures of the statements that do not survive: generation through the full operator, and
closure of the fixed points under joins and meets.

Part B works on min-max networks of nonnegative Mobius maps with its own exact arithmetic in
quadratic fields.  It lists every fixed point by enumerating strategy pairs and holonomy fixed
points, and compares with the solver, with condition (K), and with the comparison of post-fixed
and pre-fixed points.  Two broken variants of the solver must be caught.

The script exits with status 1 on any mismatch.
"""

from __future__ import annotations

import itertools
import random
import sys
import time
from fractions import Fraction as F
from math import isqrt

import min_max_networks as solver

FAILURES: list[str] = []


def fail(message: str) -> None:
    FAILURES.append(message)
    if len(FAILURES) <= 10:
        print("MISMATCH:", message)


# ============================================================================================
# Part A: finite chains {0, ..., k-1}.
# A network is (n, k, edges, is_min, const) with edges (source, target, table) and const the
# floor of a Max vertex or the ceiling of a Min vertex.
# ============================================================================================


def monotone_maps(k: int) -> list[tuple[int, ...]]:
    return [t for t in itertools.product(range(k), repeat=k)
            if all(t[i] <= t[i + 1] for i in range(k - 1))]


def incoming(net):
    n, _, edges, _, _ = net
    result = [[] for _ in range(n)]
    for index, (_, target, _) in enumerate(edges):
        result[target].append(index)
    return result


def option(net, v, choice, x):
    if choice is None:
        return net[4][v]
    source, _, table = net[2][choice]
    return table[x[source]]


def bellman(net, x, inc, fixed=None):
    """B(x); vertices in `fixed` keep only their given option."""
    n, _, _, is_min, _ = net
    out = []
    for v in range(n):
        if fixed is not None and v in fixed:
            out.append(option(net, v, fixed[v], x))
            continue
        values = [option(net, v, c, x) for c in [None, *inc[v]]]
        out.append(min(values) if is_min[v] else max(values))
    return out


def fixed_points(net, inc):
    n, k = net[0], net[1]
    return [x for x in itertools.product(range(k), repeat=n)
            if tuple(bellman(net, x, inc)) == x]


def kleene(step, start):
    x = start
    while True:
        y = step(x)
        if y == x:
            return x
        x = y


def cycle_vertices(net, choice):
    n = net[0]
    pred = [None if c is None else net[2][c][0] for c in choice]
    on_cycle = set()
    for start in range(n):
        seen, v = [], start
        while v is not None and v not in seen:
            seen.append(v)
            v = pred[v]
        if v is not None:
            on_cycle.update(seen[seen.index(v):])
    return on_cycle


def check_chain_network(net, stats) -> None:
    n, k, edges, is_min, _ = net
    inc = incoming(net)
    points = fixed_points(net, inc)
    stats["networks"] += 1
    stats["fixed points"] += len(points)
    top = k - 1
    for y in points:
        tight = []
        for v in range(n):
            options = [c for c in [None, *inc[v]] if option(net, v, c, y) == y[v]]
            if not options:
                fail(f"no tight option at {v} of fixed point {y} in {net}")
                return
            tight.append(options)
        naive_ok = False
        for choice in itertools.product(*tight):
            stats["tight pairs"] += 1
            cyc = cycle_vertices(net, choice)
            # Holonomy: each cycle value is fixed by its cycle composite (tightness around it).
            for b in cyc:
                order, v = [b], net[2][choice[b]][0]
                while v != b:
                    order.append(v)
                    v = net[2][choice[v]][0]
                value = y[b]
                for w in reversed(order):
                    value = net[2][choice[w]][2][value]
                if value != y[b]:
                    fail(f"holonomy does not fix {y[b]} at {b} in {net}")
            seed_low = tuple(y[v] if v in cyc else 0 for v in range(n))
            seed_high = tuple(y[v] if v in cyc else top for v in range(n))
            tau = {v: choice[v] for v in range(n) if is_min[v]}
            sigma = {v: choice[v] for v in range(n) if not is_min[v]}
            low = kleene(lambda x: tuple(max(a, s) for a, s in
                                         zip(bellman(net, x, inc, tau), seed_low)),
                         tuple([0] * n))
            if low != y:
                fail(f"lfp(B_tau v seed) = {low} != {y} in {net}")
            high = kleene(lambda x: tuple(min(a, s) for a, s in
                                          zip(bellman(net, x, inc, sigma), seed_high)),
                          tuple([top] * n))
            if high != y:
                fail(f"gfp(B_sigma ^ seed) = {high} != {y} in {net}")
            full = kleene(lambda x: tuple(max(a, s) for a, s in
                                          zip(bellman(net, x, inc), seed_low)),
                          tuple([0] * n))
            naive_ok = naive_ok or full == y
        if not naive_ok:
            stats["full-operator generation fails"] += 1
            if stats.get("example") is None:
                stats["example"] = (net, y)
    has_min, has_max = any(is_min), not all(is_min)
    for y, z in itertools.combinations(points, 2):
        join = tuple(map(max, y, z))
        meet = tuple(map(min, y, z))
        if tuple(bellman(net, join, inc)) != join:
            stats["join not fixed"] += 1
            if not has_min:
                fail(f"max-only network with fixed points not closed under joins: {net}")
        if tuple(bellman(net, meet, inc)) != meet:
            stats["meet not fixed"] += 1
            if not has_max:
                fail(f"min-only network with fixed points not closed under meets: {net}")


def part_a(rng: random.Random, random_count: int) -> dict:
    stats = {key: 0 for key in ["networks", "fixed points", "tight pairs",
                                "full-operator generation fails", "join not fixed",
                                "meet not fixed"]}
    # Exhaustive: one vertex, up to two loops, chains of length 2 to 4.
    for k in (2, 3, 4):
        maps = monotone_maps(k)
        for loops in range(3):
            for tables in itertools.combinations_with_replacement(maps, loops):
                for flag in (False, True):
                    for const in range(k):
                        edges = [(0, 0, t) for t in tables]
                        check_chain_network((1, k, edges, [flag], [const]), stats)
    # Exhaustive: two vertices on the two-element chain, every edge set and map.
    maps = monotone_maps(2)
    slots = [(0, 0), (0, 1), (1, 0), (1, 1)]
    for present in itertools.product([None, *maps], repeat=4):
        edges = [(s, t, m) for (s, t), m in zip(slots, present) if m is not None]
        for flags in itertools.product((False, True), repeat=2):
            for consts in itertools.product(range(2), repeat=2):
                check_chain_network((2, 2, edges, list(flags), list(consts)), stats)
    exhaustive = stats["networks"]
    # Random: up to four vertices, chains up to length four, up to seven edges.
    for _ in range(random_count):
        n, k = rng.randint(2, 4), rng.randint(2, 4)
        maps = monotone_maps(k)
        edges = [(rng.randrange(n), rng.randrange(n), rng.choice(maps))
                 for _ in range(rng.randint(1, 7))]
        flags = [rng.random() < 0.5 for _ in range(n)]
        consts = [rng.randrange(k) for _ in range(n)]
        check_chain_network((n, k, edges, flags, consts), stats)
    stats["exhaustive networks"] = exhaustive
    return stats


# ============================================================================================
# Part B: Mobius networks, with independent exact arithmetic.
# A value is "inf" or a triple (p, q, r) meaning p + q*sqrt(r), r >= 0.
# ============================================================================================

INF = "inf"


def sgn(x: F) -> int:
    return (x > 0) - (x < 0)


def sign_root(a: F, b: F, r: F) -> int:
    """Sign of a + b*sqrt(r)."""
    if b == 0 or r == 0:
        return sgn(a)
    sa, sb = sgn(a), sgn(b)
    if sa == 0 or sa == sb:
        return sb
    return sa * sgn(a * a - b * b * r)


def cmp(x, y) -> int:
    if x == INF or y == INF:
        return (x == INF) - (y == INF)
    (p1, q1, r1), (p2, q2, r2) = x, y
    a = p1 - p2
    # Sign of a + q1*sqrt(r1) - q2*sqrt(r2).
    if q2 == 0 or r2 == 0:
        return sign_root(a, q1, r1)
    if q1 == 0 or r1 == 0:
        return sign_root(a, -q2, r2)
    if r1 == r2:
        return sign_root(a, q1 - q2, r1)
    left = sign_root(a, q1, r1)          # sign of X = a + q1*sqrt(r1)
    right = sgn(q2)                      # sign of Y = q2*sqrt(r2)
    if left != right:
        return 1 if left > right else -1
    if left == 0:
        return 0
    # Same nonzero sign: compare X^2 with Y^2 = q2^2 r2, X^2 = a^2 + q1^2 r1 + 2 a q1 sqrt(r1).
    bigger = sign_root(a * a + q1 * q1 * r1 - q2 * q2 * r2, 2 * a * q1, r1)
    return bigger * left


def rat(x: F):
    return (F(x), F(0), F(0))


def surd(p: F, q: F, r: F):
    """p + q*sqrt(r), reduced to a rational when r is a rational square."""
    top, bottom = isqrt(r.numerator), isqrt(r.denominator)
    if q == 0 or (top * top == r.numerator and bottom * bottom == r.denominator):
        return rat(p + q * F(top, bottom))
    return (p, q, r)


def apply(m, x):
    a, b, c, d = m
    if x == INF:
        if c > 0:
            return rat(a / c)
        return INF if a > 0 else rat(b / d)
    p, q, r = x
    if q == 0 or r == 0:
        return rat((a * p + b) / (c * p + d))
    top_p, top_q, bottom_p, bottom_q = a * p + b, a * q, c * p + d, c * q
    norm = bottom_p * bottom_p - bottom_q * bottom_q * r
    return ((top_p * bottom_p - top_q * bottom_q * r) / norm,
            (top_q * bottom_p - top_p * bottom_q) / norm, r)


def least(points):
    best = points[0]
    for point in points[1:]:
        if cmp(point, best) < 0:
            best = point
    return best


def compose(later, earlier):
    a, b, c, d = later
    e, f, g, h = earlier
    return (a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h)


def holonomy_fixed_points(h):
    """All fixed points of h in [0, oo], or None for the identity."""
    al, be, ga, de = h
    if be == 0 and ga == 0 and al == de:
        return None
    points = []
    if ga > 0:
        disc = (al - de) ** 2 + 4 * be * ga
        for s in (-1, 1):
            root = surd((al - de) / (2 * ga), F(s) / (2 * ga), disc)
            if cmp(root, rat(0)) >= 0:
                points.append(root)
    elif al != de:
        root = be / (de - al)
        if root >= 0:
            points.append(rat(root))
    if ga == 0 and al > 0:
        points.append(INF)
    unique = []
    for point in points:
        if all(cmp(point, other) != 0 for other in unique):
            unique.append(point)
    return unique


class MNet:
    def __init__(self, n, edges, is_min, const):
        self.n, self.edges, self.is_min, self.const = n, edges, is_min, const
        self.inc = [[] for _ in range(n)]
        for index, (_, t, _) in enumerate(edges):
            self.inc[t].append(index)

    def option(self, v, choice, x):
        if choice is None:
            return self.const[v]
        s, _, m = self.edges[choice]
        return apply(m, x[s])

    def bellman(self, x):
        out = []
        for v in range(self.n):
            best = self.const[v]
            for c in self.inc[v]:
                value = self.option(v, c, x)
                if (cmp(value, best) < 0) if self.is_min[v] else (cmp(value, best) > 0):
                    best = value
            out.append(best)
        return out

    def is_fixed(self, x):
        return all(cmp(a, b) == 0 for a, b in zip(self.bellman(x), x))

    def simple_cycles(self):
        """Edge-index lists of all simple cycles, each in every rotation."""
        result = []

        def extend(path, visited, start):
            v = self.edges[path[-1]][1]
            if v == start:
                result.append(list(path))
                return
            if v in visited:
                return
            for index, (s, _, _) in enumerate(self.edges):
                if s == v:
                    extend(path + [index], visited | {v}, start)
        for index, (s, _, _) in enumerate(self.edges):
            extend([index], {s}, s)
        return result

    def functional_lfp(self, choice):
        """Least fixed point when every vertex keeps the single option choice[v]."""
        pred = [None if c is None else self.edges[c][0] for c in choice]
        x = [None] * self.n
        for start in range(self.n):
            path, v = [], start
            while v is not None and v not in path and x[v] is None:
                path.append(v)
                v = pred[v]
            if v is not None and v in path:
                order, w = [v], pred[v]
                while w != v:
                    order.append(w)
                    w = pred[w]
                h = (F(1), F(0), F(0), F(1))
                for w in reversed(order):
                    h = compose(self.edges[choice[w]][2], h)
                points = holonomy_fixed_points(h)
                x[v] = rat(0) if points is None else least(points)
        for _ in range(self.n):
            for v in range(self.n):
                if x[v] is None and (pred[v] is None or x[pred[v]] is not None):
                    x[v] = self.option(v, choice[v], x)
        return x

    def all_fixed_points(self):
        """Every fixed point, by strategy pairs and holonomy fixed points; None on a continuum."""
        found = []
        for choice in itertools.product(*[[None, *self.inc[v]] for v in range(self.n)]):
            pred = [None if c is None else self.edges[c][0] for c in choice]
            cycles, seen_cycle = [], set()
            for start in range(self.n):
                path, v = [], start
                while v is not None and v not in path:
                    path.append(v)
                    v = pred[v]
                if v is not None and v not in seen_cycle:
                    cyc = path[path.index(v):]
                    seen_cycle.update(cyc)
                    cycles.append(v)
            options = []
            for base in cycles:
                # Forward order around the cycle: pred chain reversed, ending at base.
                h = (F(1), F(0), F(0), F(1))
                order, v = [base], pred[base]
                while v != base:
                    order.append(v)
                    v = pred[v]
                for w in reversed(order):
                    h = compose(self.edges[choice[w]][2], h)
                points = holonomy_fixed_points(h)
                if points is None:
                    return None
                options.append(points)
            for values in itertools.product(*options):
                x = [None] * self.n
                for base, value in zip(cycles, values):
                    x[base] = value
                for _ in range(self.n):
                    for v in range(self.n):
                        if x[v] is None and (pred[v] is None or x[pred[v]] is not None):
                            x[v] = self.option(v, choice[v], x)
                if self.is_fixed(x) and all(any(cmp(a, b) != 0 for a, b in zip(x, y))
                                            for y in found):
                    found.append(x)
        return found


def random_map(rng):
    while True:
        a, b, c = (rng.choice([F(0), F(1, 2), F(1), F(2), F(3)]) for _ in range(3))
        d = rng.choice([F(1), F(2), F(3)])
        kind = rng.random()
        if kind < 0.3:
            c = F(0)
        elif kind < 0.45:
            b = F(0)
        if a * d >= b * c:
            return (a, b, c, d)


def random_mnet(rng):
    n = rng.randint(1, 4)
    edges = [(rng.randrange(n), rng.randrange(n), random_map(rng))
             for _ in range(rng.randint(1, 6))]
    is_min = [rng.random() < 0.5 for _ in range(n)]
    const = [rng.choice([INF, INF, rat(1), rat(2), rat(F(1, 2))]) if flag else
             rng.choice([rat(0), rat(0), rat(F(1, 2)), rat(1)]) for flag in is_min]
    return MNet(n, edges, is_min, const)


def to_solver(net: MNet) -> solver.Network:
    edges = [solver.Edge(s, t, solver.Mobius.make(*m), str(i))
             for i, (s, t, m) in enumerate(net.edges)]
    const = [solver.INF if c == INF else solver.Surd(c[0]) for c in net.const]
    return solver.Network([f"v{i}" for i in range(net.n)], edges, net.is_min, const)


def from_solver(value):
    return INF if value is solver.INF else (value.p, value.q, value.r)


def satisfies_k(net: MNet) -> bool:
    for cyc in net.simple_cycles():
        h = (F(1), F(0), F(0), F(1))
        for index in cyc:
            h = compose(net.edges[index][2], h)
        al, be, ga, de = h
        if be / de > 0:
            continue
        if not (al == 0 or al < de or (al == de and ga > 0)):
            return False
    return True


def max_only_hypothesis(net: MNet) -> bool:
    """The hypothesis of the max-coupled theorem: h(0) > 0 or no positive fixed point."""
    for cyc in net.simple_cycles():
        h = (F(1), F(0), F(0), F(1))
        for index in cyc:
            h = compose(net.edges[index][2], h)
        if h[1] > 0:
            continue
        points = holonomy_fixed_points(h)
        if points is None or any(p != INF and cmp(p, rat(0)) > 0 for p in points):
            return False
    return True


def finite(x) -> bool:
    return all(v != INF for v in x)


def leq(x, y) -> bool:
    return all(cmp(a, b) <= 0 for a, b in zip(x, y))


def check_mobius(net: MNet, stats, rng, mutants) -> None:
    k_holds = satisfies_k(net)
    snet = to_solver(net)
    if (solver.condition_k(snet) is None) != k_holds:
        fail(f"condition (K) verdicts differ on {net.edges} {net.is_min}")
        return
    points = net.all_fixed_points()
    if points is None:
        stats["continuum (skipped)"] += 1
        return
    finite_points = [x for x in points if finite(x)]
    if not k_holds:
        stats["networks violating (K)"] += 1
        positive = [x for x in finite_points if all(cmp(v, rat(0)) > 0 for v in x)]
        if len(positive) >= 2:
            fail(f"two positive finite fixed points without an identity holonomy: {net.edges}")
        if len(finite_points) >= 2:
            stats["violating (K) with >= 2 finite fixed points"] += 1
            if max_only_hypothesis(net):
                stats["... of which satisfy the max-only hypothesis"] += 1
                if not any(net.is_min):
                    fail(f"max-only network with two finite fixed points: {net.edges}")
        return
    stats["networks satisfying (K)"] += 1
    if len(finite_points) > 1:
        fail(f"(K) holds but {len(finite_points)} finite fixed points: {net.edges} {net.is_min}")
        return
    started = time.perf_counter()
    result = solver.solve(snet)
    stats["solver seconds"] += time.perf_counter() - started
    stats["max outer iterations"] = max(stats["max outer iterations"], result.outer)
    stats["max inner evaluations"] = max(stats["max inner evaluations"], result.inner)
    expected = finite_points[0] if finite_points else None
    for name, mutant in mutants.items():
        out = mutant(snet)
        got = [from_solver(v) for v in out.values] if out.status == "finite" else None
        if (got is None) != (expected is None) or (
                got is not None and any(cmp(a, b) != 0 for a, b in zip(got, expected))):
            stats[f"mutant caught: {name}"] += 1
    if expected is None:
        stats["no finite fixed point"] += 1
        if result.status != "no finite fixed point":
            fail(f"solver found {result.status} but none exists: {net.edges} {net.is_min}")
        return
    stats["unique finite fixed point"] += 1
    if result.status != "finite":
        fail(f"solver says {result.status}, expected {expected}: {net.edges} {net.is_min}")
        return
    got = [from_solver(v) for v in result.values]
    if any(cmp(a, b) != 0 for a, b in zip(got, expected)):
        fail(f"solver {got} != {expected}")
        return
    # Saddle point: the solver's strategies are tight, and no deviation of either player helps.
    sigma, tau = result.sigma, result.tau
    pair = [tau[v] if net.is_min[v] else sigma[v] for v in range(net.n)]
    if any(cmp(a, b) != 0 for a, b in zip(net.functional_lfp(pair), expected)):
        fail("solver strategies do not evaluate to the fixed point")
    for v in range(net.n):
        for alt in [None, *net.inc[v]]:
            dev = list(pair)
            dev[v] = alt
            value = net.functional_lfp(dev)
            stats["saddle deviations"] += 1
            if (not leq(expected, value)) if net.is_min[v] else (not leq(value, expected)):
                fail(f"single deviation at {v} beats the saddle point: {net.edges}")
    for choice in itertools.product(*[[None, *net.inc[v]] if net.is_min[v] else [pair[v]]
                                      for v in range(net.n)]):
        stats["saddle deviations"] += 1
        if not leq(expected, net.functional_lfp(choice)):
            fail(f"Min deviation below the saddle point: {net.edges}")
    for choice in itertools.product(*[[pair[v]] if net.is_min[v] else [None, *net.inc[v]]
                                      for v in range(net.n)]):
        stats["saddle deviations"] += 1
        if not leq(net.functional_lfp(choice), expected):
            fail(f"Max deviation above the saddle point: {net.edges}")
    if not all(leq(expected, x) for x in points):
        fail(f"finite fixed point {expected} is not the least fixed point")
    # Post-fixed points lie below pre-fixed points: rational samples, Kleene iterates.
    samples = [[rat(F(rng.randint(0, 8), 2)) for _ in range(net.n)] for _ in range(30)]
    x = [rat(0)] * net.n
    for _ in range(6):
        samples.append(x)
        x = net.bellman(x)
        if not finite(x):
            break
    samples = [s for s in samples if finite(s) and all(v[1] == 0 for v in s)]
    post = [s for s in samples if leq(s, net.bellman(s))] + [expected]
    pre = [s for s in samples if leq(net.bellman(s), s)] + [expected]
    for p in post:
        for q in pre:
            stats["post/pre pairs"] += 1
            if not leq(p, q):
                fail(f"post-fixed {p} not below pre-fixed {q}")


def part_b(rng: random.Random, count: int) -> dict:
    keys = ["networks satisfying (K)", "unique finite fixed point", "no finite fixed point",
            "networks violating (K)", "violating (K) with >= 2 finite fixed points",
            "... of which satisfy the max-only hypothesis", "continuum (skipped)",
            "post/pre pairs", "saddle deviations", "max outer iterations", "max inner evaluations",
            "mutant caught: naive inner start", "mutant caught: no contracting-cycle step"]
    stats = {key: 0 for key in keys}
    stats["solver seconds"] = 0.0

    def no_cycle_step(snet):
        saved = solver.contracting_cycle
        solver.contracting_cycle = lambda *args: None
        try:
            return solver.solve(snet)
        finally:
            solver.contracting_cycle = saved
    mutants = {"naive inner start": lambda snet: solver.solve(snet, naive_inner=True),
               "no contracting-cycle step": no_cycle_step}
    # Targeted networks first: the note's examples.
    targeted = [
        MNet(1, [(0, 0, (F(2), F(0), F(0), F(1)))], [True], [rat(1)]),
        MNet(1, [(0, 0, (F(2), F(1), F(0), F(1))), (0, 0, (F(1), F(2), F(0), F(2)))],
             [True], [INF]),
        MNet(2, [(0, 1, (F(2), F(1), F(0), F(1))), (1, 0, (F(1), F(0), F(0), F(1)))],
             [False, True], [rat(0), INF]),
    ]
    for net in targeted:
        check_mobius(net, stats, rng, mutants)
    for _ in range(count):
        check_mobius(random_mnet(rng), stats, rng, mutants)
    return stats


def mean_payoff_check(rng: random.Random, count: int) -> dict:
    """Maps y -> 2^w y + 1: a finite fixed point exists iff Max loses the mean-payoff game.

    The game is played backwards along edges: the owner of a vertex picks one of its incoming
    edges, and Max wins at v when the cycle reached has weight sum >= 0.  Winning is decided by
    enumerating positional strategies (mean-payoff games are positionally determined).
    """
    stats = {"games": 0, "Max wins somewhere": 0}
    for _ in range(count):
        n = rng.randint(1, 4)
        edges = [(rng.randrange(n), v, rng.randint(-2, 2)) for v in range(n)]
        edges += [(rng.randrange(n), rng.randrange(n), rng.randint(-2, 2))
                  for _ in range(rng.randint(0, 4))]
        is_min = [rng.random() < 0.5 for _ in range(n)]
        net = MNet(n, [(s_, t, (F(2) ** w, F(1), F(0), F(1))) for s_, t, w in edges], is_min,
                   [INF if flag else rat(0) for flag in is_min])
        inc = net.inc

        def reached_sum(choice, v):
            path = []
            while v not in path:
                path.append(v)
                v = edges[choice[v]][0]
            return sum(edges[choice[u]][2] for u in path[path.index(v):])
        max_wins = False
        for v in range(n):
            sigmas = itertools.product(*[inc[u] if not is_min[u] else [None] for u in range(n)])
            for sigma in sigmas:
                taus = itertools.product(*[inc[u] if is_min[u] else [None] for u in range(n)])
                if all(reached_sum([t if is_min[u] else s_ for u, (s_, t) in
                                    enumerate(zip(sigma, tau))], v) >= 0 for tau in taus):
                    max_wins = True
                    break
            if max_wins:
                break
        status = solver.solve(to_solver(net)).status
        stats["games"] += 1
        stats["Max wins somewhere"] += max_wins
        if (status == "finite") == max_wins:
            fail(f"mean-payoff encoding: solver {status}, Max wins {max_wins}: {edges} {is_min}")
    return stats


def main() -> None:
    rng = random.Random(20261128)
    started = time.perf_counter()
    a = part_a(rng, 20000 if "--quick" not in sys.argv else 2000)
    middle = time.perf_counter()
    print(f"Part A (finite chains) in {middle - started:.1f}s:")
    example = a.pop("example", None)
    for key, value in a.items():
        print(f"  {key}: {value}")
    if example is not None:
        print(f"  first full-operator failure: network {example[0]}, fixed point {example[1]}")
    b = part_b(rng, 4000 if "--quick" not in sys.argv else 400)
    print(f"Part B (Mobius) in {time.perf_counter() - middle:.1f}s:")
    for key, value in b.items():
        print(f"  {key}: {value:.2f}" if isinstance(value, float) else f"  {key}: {value}")
    third = time.perf_counter()
    c = mean_payoff_check(rng, 3000 if "--quick" not in sys.argv else 300)
    print(f"Mean-payoff encoding in {time.perf_counter() - third:.1f}s: {c}")
    for name in ("naive inner start", "no contracting-cycle step"):
        if b[f"mutant caught: {name}"] == 0:
            fail(f"broken variant '{name}' was not caught")
    if a["full-operator generation fails"] == 0 or a["join not fixed"] == 0:
        fail("expected counterexamples to full-operator generation and join closure")
    if b["... of which satisfy the max-only hypothesis"] == 0:
        fail("expected a counterexample to the max-only hypothesis with Min vertices")
    if FAILURES:
        print(f"{len(FAILURES)} mismatches")
        sys.exit(1)
    print("All checks passed.")


if __name__ == "__main__":
    main()
