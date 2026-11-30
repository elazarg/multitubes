#!/usr/bin/env python3
"""Check projective_charts.py against the strongly polynomial solver.

- Recognition: two loops at one vertex whose maps have disjoint fixed points admit no pole
  section; networks built with a rational pole at every vertex, affine networks built around a
  section that is positive somewhere (so the pole is oo), and networks built with an irrational
  pole section in a real quadratic field, are recognized.
- Solving: on every recognized network, the two-section solver and the elimination backend
  agree exactly with strongly_polynomial_networks.solve, including second sections that run
  through the operating interval and pole sections with irrational coordinates.
- The worked example 2x/(1 + x) with floor 1/2 converges upward to the second section.
- Two broken variants must be caught: the signed solver without its marking sweep, and with
  every mark set to infinity.

usage: python3 projective_charts_check.py [--quick]
"""

from __future__ import annotations

import sys
import time
from fractions import Fraction as Q
from random import Random

import projective_charts as pc
import strongly_polynomial_networks as sp
from max_coupled_networks import INF, Mobius, Surd, compare

POOL = [(0, 0, 0, 1), (0, 2, 0, 1), (1, 0, 0, 1), (1, 1, 0, 1), (1, 1, 1, 2),
        (1, 0, 0, 2), (2, 0, 1, 1), (3, 1, 2, 2), (2, 0, 0, 1), (4, 1, 1, 1)]


def network(n, floors, rows):
    edges = [sp.Edge(u, v, Mobius.make(*m), str(i)) for i, (u, v, m) in enumerate(rows)]
    return sp.Network(list(range(n)), edges, [Q(f) for f in floors])


def equal(xs, ys):
    return len(xs) == len(ys) and all(compare(x, y) == 0 for x, y in zip(xs, ys))


def pool_network(rng):
    """Unclamped maps from a small pool, many of them sharing the fixed points 0 or oo."""
    n = rng.randint(1, 5)
    rows = [(rng.randrange(n), rng.randrange(n), rng.choice(POOL))
            for _ in range(rng.randint(0, 2 * n + 2))]
    return network(n, [rng.randrange(3) for _ in range(n)], rows)


def rational_pole_network(rng):
    """Every edge u -> v carries the pole -1/s_u to -1/s_v, generally different poles."""
    n = rng.randint(1, 5)
    scales = [rng.randint(1, 5) for _ in range(n)]
    rows = []
    for j in range(3 * n):
        u, v = (j, (j + 1) % n) if j < n else (rng.randrange(n), rng.randrange(n))
        c = rng.randrange(3)
        d, b = c + rng.randint(1, 3), rng.randrange(4)
        a = b + d - c
        rows.append((u, v, (scales[v] * a, scales[v] * b * scales[u], c, d * scales[u])))
    return network(n, [rng.randrange(4) for _ in range(n)], rows)


def quadratic_pole_network(rng, n_max):
    """Edges k_v N k_u^{-1} with N = alpha I + beta M, M = (2t + 1)/(t + 1): the sections are
    k_v (1 -+ sqrt 5)/2, a pole section in Q(sqrt 5) and its conjugate inside (0, oo)."""
    n = rng.randint(1, n_max)
    scales = [Q(rng.randint(1, 4), rng.randint(1, 3)) for _ in range(n)]
    edges = []
    for i in range(rng.randint(n, 3 * n)):
        u, v = rng.randrange(n), rng.randrange(n)
        alpha, beta = Q(rng.randint(0, 3)), Q(rng.randint(1, 3))
        a, b, c, d = alpha + 2 * beta, beta, beta, alpha + beta
        ku, kv = scales[u], scales[v]
        edges.append(sp.Edge(u, v, Mobius.make(kv * a / ku, kv * b, c / ku, d), f"q{i}"))
    floors = [Q(rng.randint(0, 4), rng.randint(1, 2)) for _ in range(n)]
    return sp.Network(list(range(n)), edges, floors)


def affine_section_network(rng):
    """Affine edges t -> g t + (s_v - g s_u) carrying a section s with some s_v > 0, so the pole
    is oo and s is the second section: amplifying cycles above s give infinite marks, and
    contracting cycles below s give zero marks."""
    n = rng.randint(1, 5)
    sections = [Q(rng.randint(-3, 3)) for _ in range(n)]
    sections[rng.randrange(n)] = Q(rng.randint(1, 3))
    rows = []
    for _ in range(rng.randint(n, 3 * n)):
        u, v = rng.randrange(n), rng.randrange(n)
        gains = [g for g in (Q(1, 2), Q(1), Q(2), Q(3)) if sections[v] - g * sections[u] >= 0]
        if gains:
            g = rng.choice(gains)
            rows.append((u, v, (g, sections[v] - g * sections[u], 0, 1)))
    return network(n, [rng.randrange(5) for _ in range(n)], rows)


def signed_solver(mark):
    """pc.max_times with the mark of a strictly improved vertex replaced by mark(value)."""
    def less(a, b):
        if a is None or b is INF:
            return a is not b
        if a is INF or b is None:
            return False
        return a < b

    def step(values):
        nxt = values.copy()
        for u, v, gain, _ in edges_of[0]:
            x = values[u]
            if x is not None:
                y = INF if x is INF else gain * x
                if less(nxt[v], y):
                    nxt[v] = y
        return nxt

    edges_of = [None]

    def solver(floors, edges):
        edges_of[0] = edges
        labels = floors.copy()
        for _ in range(1, len(labels)):
            labels = step(labels)
        extra = step(labels)
        for v, y in extra.items():
            if less(labels[v], y):
                labels[v] = mark(y)
        for _ in range(1, len(labels)):
            labels = step(labels)
        return labels

    return solver


def marks_used(net):
    """Whether the signed solver marks some vertex infinite, and some vertex zero, on `net`."""
    seen = set()

    def record(y):
        infinite = y is INF or y > 0
        seen.add(infinite)
        return INF if infinite else 0

    original = pc.max_times
    try:
        pc.max_times = signed_solver(record)
        pc.solve(net)
    finally:
        pc.max_times = original
    return True in seen, False in seen


no_marks = signed_solver(lambda y: y)            # M1: the improved value, no limit
infinite_marks = signed_solver(lambda y: INF)    # M2: every limit infinite


def check_mutation(variant, networks):
    original = pc.max_times
    caught = 0
    try:
        pc.max_times = variant
        for net in networks:
            try:
                if not equal(pc.solve(net), sp.solve(net).values):
                    caught += 1
            except (AssertionError, TypeError, ZeroDivisionError):
                caught += 1
    finally:
        pc.max_times = original
    return caught


def main() -> int:
    quick = "--quick" in sys.argv
    start = time.time()
    rng = Random(817261)
    failures: list = []
    counts = {"recognized": 0, "two sections": 0, "irrational": 0, "unrecognized": 0,
              "infinite marks": 0, "zero marks": 0}

    disjoint = network(1, [1], [(0, 0, (1, 1, 1, 2)), (0, 0, (2, 0, 1, 1))])
    if pc.recognize(disjoint)[1][0].poles:
        failures.append(("disjoint fixed points recognized",))
    example = network(1, [Q(1, 2)], [(0, 0, (2, 0, 1, 1))])
    if not equal(pc.solve(example), [Surd(Q(1))]):
        failures.append(("worked example",))

    # The self-loop and the two-edge cycle have different finite fixed points.
    # Infinity is their only common pole. The edge 1 -> 0 puts its -1 coefficient
    # first during row normalization, where integer division once introduced a float.
    one_section = network(2, [0, 0], [(0, 1, (1, 1, 0, 1)), (1, 0, (19, 0, 0, 20)),
                                      (0, 0, (1, 0, 0, 2))])
    component = pc.recognize(one_section)[1][0]
    if component.second is not None or not equal(pc.solve(one_section), [Surd(Q(19)), Surd(Q(20))]):
        failures.append(("one-section exact elimination", one_section))

    networks = [pool_network(rng) for _ in range(250)]
    networks += [rational_pole_network(rng) for _ in range(65 if quick else 200)]
    networks += [affine_section_network(rng) for _ in range(80 if quick else 200)]
    quadratic = [quadratic_pole_network(rng, 4 if quick else 6) for _ in range(60 if quick
                                                                               else 150)]
    recognized = []
    for net in networks + quadratic:
        components = pc.recognize(net)[1]
        if not all(c.poles for c in components):
            counts["unrecognized"] += 1
            if net in quadratic or networks.index(net) >= 250:
                failures.append(("constructed pole not recognized", net))
            continue
        expected = sp.solve(net).values
        if not equal(pc.solve(net), expected):
            failures.append(("two-section solver", net))
        if len(net.vertices) <= 4 and not equal(pc.solve(net, use_second=False), expected):
            failures.append(("elimination backend", net))
        counts["recognized"] += 1
        infinite, zero = marks_used(net)
        counts["infinite marks"] += int(infinite)
        counts["zero marks"] += int(zero)
        counts["two sections"] += int(any(c.second is not None for c in components))
        counts["irrational"] += int(net in quadratic)
        recognized.append(net)

    caught_marks = check_mutation(no_marks, [example] + recognized)
    caught_infinite = check_mutation(infinite_marks, [example] + recognized)
    if not counts["infinite marks"] or not counts["zero marks"]:
        failures.append(("a kind of mark was never exercised",))
    if not caught_marks or not caught_infinite:
        failures.append(("a broken variant went undetected", caught_marks, caught_infinite))
    print(f"{counts['recognized']} recognized networks agree with the strongly polynomial solver "
          f"({counts['two sections']} with a second section, {counts['irrational']} with an "
          f"irrational pole section; {counts['infinite marks']} need an infinite mark and "
          f"{counts['zero marks']} a zero mark); {counts['unrecognized']} random networks have no "
          f"pole section.")
    print(f"M1, no marking sweep: wrong on {caught_marks}/{len(recognized) + 1} networks. "
          f"M2, every mark infinite: wrong on {caught_infinite}/{len(recognized) + 1}.")
    for failure in failures[:10]:
        print("FAILURE", failure)
    print(f"All checks passed in {time.time() - start:.1f} s." if not failures
          else f"FAILURES: {len(failures)}")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
