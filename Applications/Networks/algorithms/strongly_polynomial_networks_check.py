#!/usr/bin/env python3
"""Check the strongly polynomial solver against policy iteration and the lasso formula.

Each least fixed point is compared exactly with the policy-iteration solver of
max_coupled_networks.py, through both its comparison and the decimal-plus-squaring equality of
max_coupled_networks_check.py, and on small networks with the lasso formula evaluated by brute
force over simple walks and simple cycles.  The decision oracle is tested at, just below and
just above every value.  Two broken variants must be caught, clamped edges and the
min-coupled mirror are checked by exact substitution, the lasso formula and value iteration, and
the counterexamples that bound the method are replayed.  Any failure exits with status 1.

usage: python3 strongly_polynomial_networks_check.py [--quick] [--scaling]
"""

from __future__ import annotations

import math
import sys
import time
from collections import Counter
from fractions import Fraction as F
from math import isqrt
from random import Random

import max_coupled_networks as policy
from max_coupled_networks import INF, ZERO, Mobius, Surd, compare
from max_coupled_networks_check import exactly_equal
from strongly_polynomial_networks import (EXAMPLES, NEG, Edge, MinNetwork, Network,
                                          ParametricSearch, Stats, compare_extended,
                                          is_quadratic_surd, oracle, reduce_positive, solve,
                                          solve_min, threshold)


def fail(message: str) -> None:
    print(f"FAILED: {message}")
    sys.exit(1)


def same(first, second) -> bool:
    """Exact equality by the solver's comparison and by the checker's independent identity."""
    return compare(first, second) == 0 and exactly_equal(first, second)


def input_bits(net) -> int:
    """L: the largest bit length of a numerator or denominator in the input."""
    numbers = [x for e in net.edges for x in (e.mapping.a, e.mapping.b, e.mapping.c,
                                              e.mapping.d, e.floor, e.cap) if x is not None]
    numbers += list(getattr(net, "floors", []))
    numbers += [c.p for c in getattr(net, "ceilings", []) if c is not INF]
    return max([1] + [max(abs(F(x).numerator).bit_length(), F(x).denominator.bit_length())
                      for x in numbers])


def check_fields(net, values, stats: Stats, label: str, counts: Counter) -> None:
    """No nested radicals: every critical point and every value is p + q sqrt(r) with
    rational p, q, r, and every value inside an oracle call lies in the level's field.
    Comparisons need only the numerator roots (d = 2), and numbers stay O(nL) bits."""
    if stats.field_violations or not all(v is INF or is_quadratic_surd(v) for v in values):
        fail(f"{label}: a number outside a single quadratic field arose")
    if stats.denominator_roots_inside:
        fail(f"{label}: a denominator vanished inside the search interval")
    ratio = stats.largest_bits / (len(net.vertices) * input_bits(net))
    if ratio > BIT_RATIO:
        fail(f"{label}: a number of {stats.largest_bits} bits, {ratio:.1f} n L")
    counts["surds checked"] += stats.surds_checked + len(values)
    counts["largest bits / nL"] = max(counts["largest bits / nL"], round(ratio, 1))


BIT_RATIO = 30  # Generous: Lemma B gives O(nL) bits for every number.


def near(value: Surd, bits: int = 80) -> F:
    """A rational within about |q| 2^-bits of value."""
    if value.q == 0:
        return value.p
    scale = 1 << bits
    root = F(isqrt(value.r.numerator * scale * scale // value.r.denominator), scale)
    return value.p + value.q * root


# --- Random networks -----------------------------------------------------------------------


def random_map(rng: Random, kind: str | None = None) -> Mobius:
    kind = kind or rng.choice(["general", "general", "zero", "linear", "affine", "affine",
                               "const", "riccati", "bh", "zero_map"])

    def r(lo: int, hi: int) -> F:
        return F(rng.randint(lo, hi), rng.randint(1, 4))
    while True:
        if kind == "general":
            a, b, c, d = r(0, 6), r(0, 4), r(0, 3), r(1, 4)
        elif kind == "zero":      # b = 0: zero preserving
            a, b, c, d = r(1, 8), F(0), r(0, 3), r(1, 4)
        elif kind == "linear":
            a, b, c, d = r(1, 6), F(0), F(0), r(1, 4)
        elif kind == "affine":
            a, b, c, d = r(0, 5), r(0, 4), F(0), r(1, 4)
        elif kind == "const":
            a, b, c, d = F(0), r(0, 4), F(0), r(1, 3)
        elif kind == "riccati":
            g, q, rr = r(0, 5), r(0, 3), r(1, 4)
            a, b, c, d = rr * g, rr * q, g, q + rr
        elif kind == "bh":
            growth, capacity, stocking = r(0, 6), r(1, 20), r(0, 2)
            a, b, c, d = growth + stocking / capacity, stocking, 1 / capacity, F(1)
        else:                     # identically zero
            a, b, c, d = F(0), F(0), r(0, 2), F(1)
        if d > 0 and a * d >= b * c:
            return Mobius.make(a, b, c, d)


def network(n: int, arcs, floors) -> Network:
    edges = [Edge(u, w, m, str(i), *extra) for i, (u, w, m, *extra) in enumerate(arcs)]
    return Network([str(i) for i in range(n)], edges, list(floors))


def random_floors(rng: Random, n: int, zero: float = 0.5) -> list[F]:
    return [F(0) if rng.random() < zero else F(rng.randint(1, 6), rng.randint(1, 3))
            for _ in range(n)]


def random_network(rng: Random, largest: int, affine_only: bool = False) -> Network:
    n = rng.randint(1, largest)
    arcs = [(rng.randrange(n), rng.randrange(n),
             random_map(rng, rng.choice(["affine", "linear", "const"]) if affine_only else None))
            for _ in range(rng.randint(0, min(2 * n + 2, 3 * n)))]
    return network(n, arcs, random_floors(rng, n))


def finite_network(rng: Random, n: int, m: int) -> Network:
    """Mostly saturating maps, so that most values are finite and irrational."""
    arcs = []
    for _ in range(m):
        kind = rng.choice(["general", "riccati", "bh", "bh", "zero", "const"])
        t = random_map(rng, kind)
        if kind in ("general", "zero") and t.c == 0:
            t = Mobius.make(max(t.a, t.b), t.b, 1, 1)
        arcs.append((rng.randrange(n), rng.randrange(n), t))
    return network(n, arcs, random_floors(rng, n, 0.4))


def policy_values(net: Network):
    edges = [policy.Edge(e.source, e.target, e.mapping, e.name) for e in net.edges]
    solution = policy.solve(policy.Network(net.vertices, edges, net.floors))
    return solution.values, solution.iterations


# --- The lasso formula by brute force ------------------------------------------------------


def positive_by_iteration(net: Network) -> set[int]:
    """Positive support from scratch, by Kleene iteration on the 0/1 abstraction."""
    positive = [f > 0 for f in net.floors]
    changed = True
    while changed:
        changed = False
        for e in net.edges:
            if not positive[e.target] and (e.at_zero() > 0 or (positive[e.source]
                                                               and e.positive_on_positives())):
                positive[e.target] = changed = True
    return {v for v, flag in enumerate(positive) if flag}


def simple_cycles_through(n: int, edges, start: int) -> list[list[int]]:
    out = [[] for _ in range(n)]
    for i, e in enumerate(edges):
        out[e.source].append(i)
    found = []

    def extend(vertex, visited, walk):
        for i in out[vertex]:
            w = edges[i].target
            if w == start:
                found.append(walk + [i])
            elif w not in visited:
                extend(w, visited | {w}, walk + [i])
    extend(start, {start}, [])
    return found


def simple_walks_to(n: int, edges, target: int) -> list[tuple[int, list[int]]]:
    incoming = [[] for _ in range(n)]
    for i, e in enumerate(edges):
        incoming[e.target].append(i)
    found = [(target, [])]

    def extend(vertex, visited, walk):
        for i in incoming[vertex]:
            u = edges[i].source
            if u not in visited:
                found.append((u, [i] + walk))
                extend(u, visited | {u}, [i] + walk)
    extend(target, {target}, [])
    return found


def holonomy(edges, walk) -> Mobius:
    h = Mobius.make(1, 0, 0, 1)
    for i in walk:
        h = edges[i].mapping.after(h)
    return h


def transport(edges, walk, value):
    for i in walk:
        value = edges[i](value)
    return value


def larger(x, y):
    return x if compare(x, y) >= 0 else y


def lasso_values(net: Network):
    """x*_v = max over simple walks W: u -> v of T_W(s_u), where s_u is the floor joined, when
    x*_u > 0, with the thresholds pi(h_C) of the simple cycles through u."""
    n, edges, positive = len(net.vertices), net.edges, positive_by_iteration(net)
    seeds = []
    for u in range(n):
        seed = Surd(net.floors[u])
        if u in positive:
            for cycle in simple_cycles_through(n, edges, u):
                seed = larger(seed, threshold(holonomy(edges, cycle)))
        seeds.append(seed)
    values = []
    for v in range(n):
        best = ZERO
        for u, walk in simple_walks_to(n, edges, v):
            best = larger(best, transport(edges, walk, seeds[u]))
        values.append(best)
    return values


def check_oracle(net: Network, values, rng: Random, counts: Counter) -> None:
    reduced, kept = reduce_positive(net)
    for index, vertex in enumerate(kept):
        value = values[vertex]
        tests = [Surd(F(rng.randint(1, 40), rng.randint(1, 5))) for _ in range(3)]
        if value is not INF:
            tests.append(value)
            for eps in (F(1, 10**6), F(1, 10)):
                tests += [Surd(near(value) - eps), Surd(near(value) + eps)]
        for level in tests:
            if compare(level, ZERO) <= 0:
                continue
            counts["oracle tests"] += 1
            if oracle(reduced, index, level) != (compare(value, level) <= 0):
                fail(f"oracle at vertex {vertex}, level {level}, value {value}")


def check_against_policy(net: Network, label: str, rng: Random, counts: Counter,
                         lasso: bool = True) -> None:
    solution = solve(net, Stats(track_fields=True))
    check_fields(net, solution.values, solution.stats, label, counts)
    expected, iterations = policy_values(net)
    for v, (mine, theirs) in enumerate(zip(solution.values, expected)):
        if not same(mine, theirs):
            fail(f"{label}: vertex {v}: parametric {mine} against policy iteration {theirs}")
    if lasso and len(net.vertices) <= 5 and len(net.edges) <= 11:
        for v, (mine, theirs) in enumerate(zip(solution.values, lasso_values(net))):
            if not same(mine, theirs):
                fail(f"{label}: vertex {v}: parametric {mine} against lasso {theirs}")
        counts["lasso formula"] += 1
    check_oracle(net, solution.values, rng, counts)
    counts["networks"] += 1
    counts["infinite values"] += sum(x is INF for x in solution.values)
    counts["irrational values"] += sum(x is not INF and x.q != 0 for x in solution.values)
    counts["max oracle calls"] = max(counts["max oracle calls"], solution.stats.oracle_calls)
    counts["max policy improvements"] = max(counts["max policy improvements"], iterations)


def part_examples() -> None:
    for name, request in EXAMPLES.items():
        if request.get("coupling") == "min" or any("cap" in e for e in request["edges"]):
            continue
        net = Network.from_json(request)
        expected = policy.solve(policy.Network.from_json(request)).values
        if not all(same(x, y) for x, y in zip(solve(net).values, expected)):
            fail(f"example {name} disagrees with policy iteration")
    capped = solve(Network.from_json(EXAMPLES["capped outage"])).values
    if [str(x) for x in capped] != ["5", "33/14", "33/7"]:
        fail(f"capped outage gives {capped}")
    probe = solve_min(MinNetwork.from_json(EXAMPLES["min-coupled probe"])).values
    if not (same(probe[0], Surd.make(F(1, 2), F(1, 2), F(7))) and str(probe[1]) == "2"):
        fail(f"min-coupled probe gives {probe}")
    print("Examples agree with policy iteration and with their stated values.")


def part_random(rng: Random, quick: bool) -> None:
    counts: Counter = Counter()
    start = time.time()
    for count, largest in ((150, 5), (60, 8)) if quick else ((700, 5), (300, 8)):
        for k in range(count):
            check_against_policy(random_network(rng, largest, affine_only=k % 4 == 3),
                                 f"random network {k}", rng, counts)
    for n in (3, 5, 8, 12):
        for _ in range((8 if quick else 30) if n <= 8 else (3 if quick else 12)):
            check_against_policy(finite_network(rng, n, rng.randint(n, 3 * n)),
                                 "finite-biased network", rng, counts)
    print(f"Random networks agree exactly with policy iteration ({time.time() - start:.1f} s): "
          f"{dict(counts)}.")


# --- Broken variants -----------------------------------------------------------------------


def solve_without_reduction(net: Network):
    return [ParametricSearch(net, v, Stats()).run() for v in range(len(net.vertices))]


def oracle_without_stabilization(net: Network, vertex: int, level) -> bool:
    """Accept as soon as the bounds after n - 1 rounds dominate the floors."""
    bound = [INF] * len(net.vertices)
    bound[vertex] = level
    for _ in range(len(net.vertices) - 1):
        new = list(bound)
        for e in net.edges:
            candidate = e.residual(bound[e.target])
            if compare_extended(candidate, new[e.source]) < 0:
                new[e.source] = candidate
        bound = new
    return all(x is not NEG and compare(Surd(f), x) <= 0 for f, x in zip(net.floors, bound))


def part_mutations(rng: Random, quick: bool) -> None:
    trials = 120 if quick else 400
    caught_reduction = caught_stability = 0
    for _ in range(trials):
        net = finite_network(rng, rng.randint(2, 5), rng.randint(2, 9))
        good = solve(net).values
        try:
            if any(compare(a, b) != 0 for a, b in zip(good, solve_without_reduction(net))):
                caught_reduction += 1
        except RuntimeError:
            caught_reduction += 1
        reduced, kept = reduce_positive(net)
        if any(oracle_without_stabilization(reduced, i, Surd(F(k, 2))) !=
               (compare(good[v], Surd(F(k, 2))) <= 0)
               for i, v in enumerate(kept) for k in range(1, 40)):
            caught_stability += 1
    if not caught_reduction or not caught_stability:
        fail("a broken variant went undetected")
    print(f"M1, no positivity reduction: wrong on {caught_reduction}/{trials} networks. "
          f"M2, oracle without the stabilization test: wrong on {caught_stability}/{trials}.")


# --- Clamped edges -------------------------------------------------------------------------


def float_value(edge: Edge, t: float) -> float:
    m = edge.mapping
    if t > 1e300:
        t = math.inf
    if t == math.inf:
        y = float(m.a / m.c) if m.c > 0 else (math.inf if m.a > 0 else float(m.b))
    else:
        y = (float(m.a) * t + float(m.b)) / (float(m.c) * t + float(m.d))
    y = max(float(edge.floor), y)
    return y if edge.cap is None else min(float(edge.cap), y)


def float_kleene(net: Network, rounds: int):
    x = [float(f) for f in net.floors]
    for _ in range(rounds):
        new = list(x)
        for e in net.edges:
            new[e.target] = max(new[e.target], float_value(e, x[e.source]))
        if all(abs(a - b) <= 1e-15 * max(1.0, abs(a)) for a, b in zip(new, x)):
            return new, True
        x = new
    return x, False


def float_threshold(cycle_edges, big: float = 1e7) -> float:
    """inf{t > 0 : h(t) <= t} by bisection, valid because that set is an up-set."""
    def h(t):
        for e in cycle_edges:
            t = float_value(e, t)
        return t
    if h(big) > big:
        return math.inf
    lo, hi = 0.0, big
    for _ in range(200):
        mid = (lo + hi) / 2
        if mid > 0 and h(mid) <= mid:
            hi = mid
        else:
            lo = mid
    return hi


def float_lasso(net: Network) -> list[float]:
    n, edges = len(net.vertices), net.edges
    positive = positive_by_iteration(net)
    seeds = []
    for u in range(n):
        seed = float(net.floors[u])
        if u in positive:
            for cycle in simple_cycles_through(n, edges, u):
                seed = max(seed, float_threshold([edges[i] for i in cycle]))
        seeds.append(seed)
    values = []
    for v in range(n):
        best = 0.0
        for u, walk in simple_walks_to(n, edges, v):
            t = seeds[u]
            for i in walk:
                t = float_value(edges[i], t)
            best = max(best, t)
        values.append(best)
    return values


def close(a: float, b: float) -> bool:
    if a == math.inf or b == math.inf or b > 1e100:
        return a == math.inf and b > 1e6
    return abs(a - b) <= 1e-7 * max(1.0, abs(a))


def part_clamped(rng: Random, quick: bool) -> None:
    counts: Counter = Counter()
    start = time.time()
    for _ in range(150 if quick else 600):
        n = rng.randint(1, 5)
        arcs = []
        for _ in range(rng.randint(0, 3 * n)):
            low = F(0) if rng.random() < 0.7 else F(rng.randint(0, 4), rng.randint(1, 3))
            cap = None if rng.random() < 0.35 else F(rng.randint(0, 12), rng.randint(1, 3))
            if cap is not None and cap < low:
                low, cap = cap, low
            arcs.append((rng.randrange(n), rng.randrange(n), random_map(rng), low, cap))
        net = network(n, arcs, random_floors(rng, n))
        solution = solve(net, Stats(track_fields=True))
        values = solution.values
        check_fields(net, values, solution.stats, "clamped network", counts)
        if not all(compare(a, b) == 0 for a, b in zip(net.bellman(values), values)):
            fail(f"clamped network: not a fixed point {values}")
        claimed = [math.inf if v is INF else float(near(v, 60)) for v in values]
        iterate, converged = float_kleene(net, 20000)
        if converged:
            if not all(close(a, b) for a, b in zip(claimed, iterate)):
                fail(f"clamped network: value iteration gives {iterate}, solver {claimed}")
            counts["value iteration agrees"] += 1
        else:
            # Divergent values must keep growing.  Finite values must be approached from below,
            # with the gap shrinking at least like 1/k (a fixed point tangent to the identity).
            later, _ = float_kleene(net, 40000)
            if not all((a == math.inf and (iterate[i] > 1e100 or later[i] > iterate[i] + 1))
                       or (a != math.inf and iterate[i] <= a * (1 + 1e-12) + 1e-12
                           and (a - later[i] <= 0.75 * (a - iterate[i]) or
                                a - iterate[i] < 1e-6 * max(1, a)))
                       for i, a in enumerate(claimed)):
                fail(f"clamped network: slow value iteration inconsistent {claimed} {iterate}")
            counts["slow divergence"] += 1
        if len(net.edges) <= 10:
            if not all(close(a, b) for a, b in zip(claimed, float_lasso(net))):
                fail(f"clamped network: numeric lasso disagrees with {claimed}")
            counts["numeric lasso agrees"] += 1
        counts["networks"] += 1
        counts["infinite values"] += sum(v is INF for v in values)
    print(f"Clamped edges ({time.time() - start:.1f} s): {dict(counts)}.")


# --- The min-coupled mirror ----------------------------------------------------------------


def dual_threshold(h: Mobius):
    """sup{t >= 0 : h(t) >= t} for a nonnegative Mobius h."""
    alpha, beta, gamma, delta = h.a, h.b, h.c, h.d
    if gamma > 0:
        return Surd.make((alpha - delta) / (2 * gamma), 1 / (2 * gamma),
                         (alpha - delta) ** 2 + 4 * beta * gamma)
    return INF if alpha >= delta else Surd(beta / (delta - alpha))


def smaller(x, y):
    return x if compare(x, y) <= 0 else y


def mirror_lasso(net: MinNetwork) -> list:
    """On the finite part, x_w = min over simple walks W: v -> w of T_W(s_v), with s_v the
    ceiling met with the dual thresholds of the simple cycles through v."""
    n = len(net.vertices)
    infinite = [c is INF for c in net.ceilings]
    changed = True
    while changed:
        changed = False
        for e in net.edges:
            if infinite[e.target] and not (infinite[e.source] and e.mapping(INF) is INF):
                infinite[e.target], changed = False, True
    finite = [w for w in range(n) if not infinite[w]]
    position = {w: i for i, w in enumerate(finite)}
    ceilings = []
    for w in finite:
        c = net.ceilings[w]
        for e in net.edges:
            if e.target == w and infinite[e.source]:
                c = smaller(c, e.mapping(INF))
        ceilings.append(c)
    edges = [Edge(position[e.source], position[e.target], e.mapping, e.name)
             for e in net.edges if e.source in position and e.target in position]
    k = len(finite)
    seeds = []
    for v in range(k):
        seed = ceilings[v]
        for cycle in simple_cycles_through(k, edges, v):
            seed = smaller(seed, dual_threshold(holonomy(edges, cycle)))
        seeds.append(seed)
    values = [INF] * n
    for w in range(k):
        best = INF
        for v, walk in simple_walks_to(k, edges, w):
            best = smaller(best, transport(edges, walk, seeds[v]))
        values[finite[w]] = best
    return values


def float_kleene_down(net: MinNetwork, rounds: int):
    x = [math.inf if c is INF else float(near(c)) for c in net.ceilings]
    for _ in range(rounds):
        new = list(x)
        for e in net.edges:
            new[e.target] = min(new[e.target], float_value(e, x[e.source]))
        if all(a == b or abs(a - b) <= 1e-15 * max(1.0, abs(a)) for a, b in zip(new, x)):
            return new, True
        x = new
    return x, False


def part_mirror(rng: Random, quick: bool) -> None:
    counts: Counter = Counter()
    start = time.time()
    for _ in range(200 if quick else 800):
        n = rng.randint(1, 5)
        edges = [Edge(rng.randrange(n), rng.randrange(n), random_map(rng), str(i))
                 for i in range(rng.randint(0, 3 * n))]
        ceilings = [INF if rng.random() < 0.4 else Surd(F(rng.randint(0, 12), rng.randint(1, 3)))
                    for _ in range(n)]
        net = MinNetwork([str(i) for i in range(n)], edges, ceilings)
        solution = solve_min(net, Stats(track_fields=True))
        values = solution.values
        check_fields(net, values, solution.stats, "min-coupled network", counts)
        if not all(compare(a, b) == 0 for a, b in zip(net.bellman(values), values)):
            fail(f"min-coupled network: not a fixed point {values}")
        if len(edges) <= 11:
            if not all(same(a, b) for a, b in zip(values, mirror_lasso(net))):
                fail(f"min-coupled network: lasso disagrees with {values}")
            counts["exact lasso agrees"] += 1
        claimed = [math.inf if a is INF else float(near(a, 60)) for a in values]
        iterate, _ = float_kleene_down(net, 20000)
        if all((a == math.inf and b == math.inf) or (a != math.inf and b != math.inf
                                                      and abs(a - b) <= 1e-6 * max(1, a))
               for a, b in zip(claimed, iterate)):
            counts["value iteration agrees"] += 1
        else:
            # Tangent cases converge like 1/k from above: the gap must keep shrinking.
            later, _ = float_kleene_down(net, 200000)
            gap = max(b - a for a, b in zip(claimed, iterate) if a != math.inf)
            gap_later = max(b - a for a, b in zip(claimed, later) if a != math.inf)
            if not (all(b >= a - 1e-9 for a, b in zip(claimed, iterate)) and
                    gap_later <= gap / 5):
                fail(f"min-coupled network: value iteration inconsistent {claimed} {iterate}")
            counts["slow convergence"] += 1
        counts["networks"] += 1
        counts["infinite values"] += sum(a is INF for a in values)
        counts["irrational values"] += sum(a is not INF and a.q != 0 for a in values)
    print(f"Min-coupled mirror ({time.time() - start:.1f} s): {dict(counts)}.")


# --- Counterexamples -----------------------------------------------------------------------


def part_counterexamples() -> None:
    # N1: T(y) = max(0, 2y - 1) is not subhomogeneous; self-loop with floor 1/2.
    def t(y):
        return max(F(0), 2 * y - 1)
    x = F(1, 2)
    while max(F(1, 2), t(x)) != x:
        x = max(F(1, 2), t(x))
    pre_fixed = [s for s in (F(1, 2), F(1), F(3, 2), F(2)) if t(s) <= s]
    level = F(2)
    after_one_round = min(level, (level + 1) / 2)  # sup{y : T(y) <= 2} = 3/2
    if not (x == F(1, 2) and pre_fixed == [F(1, 2), F(1)] and after_one_round != level):
        fail("N1 does not behave as stated")
    # N2: a dormant loop 2y/(y + 1) at z with x*_z = 0 feeding v through 4y; floor 1 at v.
    n2 = network(2, [(1, 1, Mobius.make(2, 0, 1, 1)), (1, 0, Mobius.make(4, 0, 0, 1))],
                 [F(1), F(0)])
    reduced, kept = reduce_positive(n2)
    values = solve(n2).values
    if not (str(values[0]) == "1" and values[1] == ZERO and not oracle(n2, 0, Surd(F(1)))
            and oracle(reduced, kept.index(0), Surd(F(1)))):
        fail("N2 does not behave as stated")
    # N3: the AND-hyperedge x_v >= x_1 + x_2 under the ceiling x_v <= 1.
    def lax(y):
        return y[2] >= y[0] + y[1] and y[2] <= 1
    first, second = (F(1), F(0), F(1)), (F(0), F(1), F(1))
    join = tuple(max(p, q) for p, q in zip(first, second))
    if not (lax(first) and lax(second) and not lax(join)):
        fail("N3 does not behave as stated")
    # N5: the lax region {(s, t) : t >= T(s)} of T(y) = 2y/(y + 1) is not convex.
    m = Mobius.make(2, 0, 1, 1)
    inside = [compare(Surd(t), m(Surd(s))) >= 0
              for s, t in ((F(0), F(0)), (F(2), F(4, 3)), (F(1), F(2, 3)))]
    if inside != [True, True, False]:
        fail("N5 does not behave as stated")
    print("Counterexamples N1, N2, N3 and N5 behave as stated.")


def part_scaling(rng: Random) -> None:
    print("Oracle calls per vertex against the bound 2(n(4m + n) + n), finite-biased, m = 3n:")
    for n in (4, 8, 12, 16, 24):
        worst = 0
        for _ in range(4):
            reduced, _ = reduce_positive(finite_network(rng, n, 3 * n))
            for i in range(len(reduced.vertices)):
                stats = Stats()
                ParametricSearch(reduced, i, stats).run()
                worst = max(worst, stats.oracle_calls)
        print(f"  n = {n:2d}: at most {worst} calls, bound {2 * (n * (12 * n + n) + n)}")


def main() -> None:
    quick = "--quick" in sys.argv
    rng = Random(20261128)
    start = time.time()
    part_examples()
    part_random(rng, quick)
    part_mutations(rng, quick)
    part_clamped(rng, quick)
    part_mirror(rng, quick)
    part_counterexamples()
    if "--scaling" in sys.argv:
        part_scaling(rng)
    print(f"All checks passed in {time.time() - start:.1f} s.")


if __name__ == "__main__":
    main()
