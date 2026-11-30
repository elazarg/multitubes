#!/usr/bin/env python3
"""Check lasso_selection.py against the strongly polynomial solver and closed-walk enumeration.

- On pinned and random clamped Mobius networks, the least fixed point agrees exactly with
  strongly_polynomial_networks.solve, and every certificate is a floor or a simple cycle whose
  threshold, carried along a simple path, attains the value.
- On networks with at most three vertices, the selected closed walk at every vertex attains the
  largest threshold over all closed walks of length at most n, found by enumeration.
- On unclamped networks, the greedy rule gives the same values and thresholds.
- The numeric primitive is called O(n^2 log(2 + n + m)) times per network.
- Two broken variants must be caught: the primitive with n - 1 rounds instead of n, and
  certificates by plain loop erasure.

usage: python3 lasso_selection_check.py [--quick]
"""

from __future__ import annotations

import math
import sys
import time
from fractions import Fraction as Q
from random import Random

import lasso_selection as ls
import strongly_polynomial_networks as sp
from max_coupled_networks import ZERO, Mobius, Surd, compare

POOL = [(0, 0, 0, 1), (0, 2, 0, 1), (1, 0, 0, 1), (1, 1, 0, 1), (1, 1, 1, 2),
        (1, 0, 0, 2), (2, 0, 1, 1), (3, 1, 2, 2), (2, 0, 0, 1), (4, 1, 1, 1)]


def network(n, floors, rows):
    edges = [sp.Edge(u, v, Mobius.make(*m), str(i), *clamp)
             for i, (u, v, m, *clamp) in enumerate(rows)]
    return sp.Network(list(range(n)), edges, [Q(f) for f in floors])


def equal(xs, ys):
    return len(xs) == len(ys) and all(compare(x, y) == 0 for x, y in zip(xs, ys))


def clamped(net):
    return any(e.floor or e.cap is not None for e in net.edges)


def pinned():
    return [
        network(1, [0], [(0, 0, (2, 0, 1, 1))]),
        network(1, [1], [(0, 0, (2, 0, 0, 1))]),
        network(1, [0], [(0, 0, (1, 1, 1, 2))]),
        network(1, [1], [(0, 0, (1, 1, 1, 2)), (0, 0, (2, 0, 1, 1))]),
        network(2, [1, 0], [(0, 0, (1, 1, 0, 1)), (0, 1, (1, 0, 1, 1))]),
        network(2, [0, 0], [(0, 0, (2, 0, 1, 1)), (1, 0, (0, 1, 0, 1))]),
        network(1, [0], [(0, 0, (2, 0, 1, 1)), (0, 0, (3, 0, 1, 1))]),
        network(1, [0], [(0, 0, (1, 1, 0, 1)), (0, 0, (2, 0, 0, 1))]),
        network(3, [1, 0, 0], [(0, 1, (2, 1, 1, 2)), (0, 2, (3, 1, 1, 2)),
                               (1, 2, (1, 0, 0, 1))]),
        network(1, [0], [(0, 0, (1, 0, 0, 1), Q(1), Q(1))]),
        # A Hamiltonian cycle whose threshold only a closed walk of length n reaches.
        network(3, [0, 0, 0], [(0, 1, (2, 0, 1, 1)), (1, 2, (1, 0, 0, 1)),
                               (2, 0, (1, 1, 0, 1))]),
        # The best closed walk at 0 is 0 -> 1 -> 1 -> 0; its threshold comes from the inner
        # loop at 1, and erasing that loop leaves the identity.
        network(3, [Q(1, 2), 0, 0], [(0, 1, (1, 0, 0, 1)), (1, 1, (2, 0, 1, 1)),
                                     (1, 0, (1, 0, 0, 1)), (1, 2, (1, 0, 0, 1))]),
    ]


def random_pool_network(rng, k):
    n = rng.randint(1, 5)
    rows = []
    for _ in range(rng.randint(0, 2 * n + 2)):
        row = (rng.randrange(n), rng.randrange(n), rng.choice(POOL))
        if k % 3 == 0:
            low = Q(rng.randrange(3))
            row += (low, rng.choice([None, low + rng.randrange(4)]))
        rows.append(row)
    return network(n, [rng.randrange(3) for _ in range(n)], rows)


def random_mobius(rng):
    while True:
        a, b, c, d = (Q(rng.randint(0, 5), rng.randint(1, 3)) for _ in range(4))
        if rng.random() < 0.3:
            c = Q(0)
        if rng.random() < 0.2:
            b = Q(0)
        if d > 0 and a * d >= b * c:
            return Mobius.make(a, b, c, d)


def random_large_network(rng, k):
    n = rng.randint(2, 7)
    edges = []
    for i in range(rng.randint(n, 3 * n)):
        edge = sp.Edge(rng.randrange(n), rng.randrange(n), random_mobius(rng), f"e{i}")
        if k % 2 == 0 and rng.random() < 0.4:
            low = Q(rng.randint(0, 3))
            edge = sp.Edge(edge.source, edge.target, edge.mapping, edge.name, low,
                           rng.choice([None, low + rng.randint(0, 4)]))
        edges.append(edge)
    floors = [Q(rng.randint(0, 3), rng.randint(1, 2)) for _ in range(n)]
    return sp.Network(list(range(n)), edges, floors)


def exhaustive(net, base):
    """The largest threshold of a closed walk at `base` of length at most n."""
    best = ZERO

    def visit(u, walk, steps):
        nonlocal best
        if u == base and compare(walk.level(), best) > 0:
            best = walk.level()
        if steps:
            for i in net.outgoing[u]:
                e = net.edges[i]
                visit(e.target, walk.extend(i, e), steps - 1)

    visit(base, ls.Walk(), len(net.vertices))
    return best


def walk_vertices(net, start, path):
    out = [start]
    for i in path:
        if net.edges[i].source != out[-1]:
            return None
        out.append(net.edges[i].target)
    return out


def certificate_ok(reduced, expected_value, target, certificate):
    base, cycle, tail = certificate
    loop = walk_vertices(reduced, base, cycle)
    path = walk_vertices(reduced, base, tail)
    if loop is None or path is None:
        return False
    if loop[-1] != base or len(set(loop[:-1])) != len(cycle):
        return False
    if path[-1] != target or len(set(path)) != len(path):
        return False
    seed = ls.trace(reduced, cycle).level() if cycle else Surd(reduced.floors[base])
    return compare(ls.propagate(reduced, tail, seed), expected_value) == 0


class Counter:
    """Counts calls of the numeric primitive."""

    def __init__(self):
        self.calls = 0
        self.original = ls.best_walk

    def __call__(self, *args):
        self.calls += 1
        return self.original(*args)


def check_network(net, counts, counter, failures):
    expected = sp.solve(net).values
    counter.calls = 0
    actual, (reduced, kept, certificates) = ls.solve(net, witnesses=True)
    if not equal(actual, expected):
        failures.append(("values", net))
        return
    n, m = len(reduced.vertices), len(reduced.edges)
    if n:
        ratio = counter.calls / (n * n * math.log2(2 + n + m))
        counts["primitive ratio"] = max(counts["primitive ratio"], ratio)
    for v, certificate in enumerate(certificates):
        if not certificate_ok(reduced, expected[kept[v]], v, certificate):
            failures.append(("certificate", net, v))
        counts["certificates"] += 1
    counts["networks"] += 1
    if clamped(net):
        counts["clamped"] += 1
    elif not equal(ls.solve(net, greedy=True), expected):
        failures.append(("greedy", net))
    if len(net.vertices) <= 3:
        for b in range(len(net.vertices)):
            best = ls.maximum_cycle_threshold(net, b)
            direct = exhaustive(net, b)
            loop = walk_vertices(net, b, best.indices())
            if compare(direct, best.level()) != 0 or loop is None or loop[-1] != b:
                failures.append(("threshold", net, b))
            if compare(direct, ls.trace(net, best.indices()).level()) != 0:
                failures.append(("selected walk", net, b))
            if not clamped(net) and \
                    compare(ls.greedy_cycle_threshold(net, b).level(), direct) != 0:
                failures.append(("greedy threshold", net, b))
            counts["enumerated vertices"] += 1


def check_switching():
    """The maximizing walk at the current level changes at each attained threshold."""
    net = network(1, [1], [(0, 0, (0, 10, 0, 1)), (0, 0, (9, 20, 0, 10)),
                           (0, 0, (99, 25, 0, 100))])
    level = Surd(Q(1, 100))
    for expected in [10, 20, 25]:
        value, walk = ls.best_walk(net, 0, level)
        if compare(value, level) <= 0:
            return False
        level = walk.level()
        if compare(level, Surd(Q(expected))) != 0:
            return False
    return compare(ls.best_walk(net, 0, level)[0], level) == 0


def short_best_walk(net, base, point):
    """Broken variant M1: n - 1 rounds miss closed walks of length n."""
    labels = [None] * len(net.vertices)
    labels[base] = (point, ls.Walk())
    for _ in net.vertices[1:]:
        updated = labels.copy()
        for i, e in enumerate(net.edges):
            old = labels[e.source]
            if old is not None:
                value = e(old[0])
                if updated[e.target] is None or compare(value, updated[e.target][0]) > 0:
                    updated[e.target] = (value, old[1].extend(i, e))
        labels = updated
    return labels[base]


def loop_erased(net, base, closed, tail):
    """Broken variant M2: erase every loop, whatever it contributes."""
    while closed and (repeat := ls.last_loop(net, closed)) is not None and repeat[0] > 0:
        i, j = repeat
        closed = closed[:i] + closed[j:]
    while (repeat := ls.last_loop(net, tail)) is not None:
        i, j = repeat
        tail = tail[:i] + tail[j:]
    return base, closed, tail


def check_mutations(networks):
    caught_rounds = caught_erasure = 0
    good_walk, good_witness = ls.best_walk, ls.simple_witness
    try:
        ls.best_walk = short_best_walk
        for net in networks:
            if not equal(ls.solve(net), sp.solve(net).values):
                caught_rounds += 1
        ls.best_walk = good_walk
        ls.simple_witness = loop_erased
        for net in networks:
            expected = sp.solve(net).values
            _, (reduced, kept, certificates) = ls.solve(net, witnesses=True)
            if any(not certificate_ok(reduced, expected[kept[v]], v, c)
                   for v, c in enumerate(certificates)):
                caught_erasure += 1
    finally:
        ls.best_walk, ls.simple_witness = good_walk, good_witness
    return caught_rounds, caught_erasure


def main() -> int:
    quick = "--quick" in sys.argv
    start = time.time()
    rng = Random(817261)
    failures: list = []
    counts = {"networks": 0, "clamped": 0, "certificates": 0, "enumerated vertices": 0,
              "primitive ratio": 0.0}
    if not check_switching():
        failures.append(("switching example",))
    networks = pinned() + [random_pool_network(rng, k) for k in range(250)]
    if not quick:
        networks += [random_large_network(rng, k) for k in range(300)]
    counter = Counter()
    ls.best_walk = counter
    try:
        for net in networks:
            check_network(net, counts, counter, failures)
    finally:
        ls.best_walk = counter.original
    caught_rounds, caught_erasure = check_mutations(networks[:150])
    if not caught_rounds or not caught_erasure:
        failures.append(("a broken variant went undetected", caught_rounds, caught_erasure))
    print(f"{counts['networks']} networks ({counts['clamped']} clamped) agree with the strongly "
          f"polynomial solver; {counts['certificates']} certificates attain their values; "
          f"{counts['enumerated vertices']} selected thresholds agree with enumeration; at most "
          f"{counts['primitive ratio']:.2f} n^2 log2(2 + n + m) primitive calls.")
    print(f"M1, primitive with n - 1 rounds: wrong on {caught_rounds}/150 networks. "
          f"M2, plain loop erasure: a certificate fails on {caught_erasure}/150.")
    for failure in failures[:10]:
        print("FAILURE", failure)
    print(f"All checks passed in {time.time() - start:.1f} s." if not failures
          else f"FAILURES: {len(failures)}")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
