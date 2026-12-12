#!/usr/bin/env python3
"""Compare recovery on clamped edges with an independent expansion into Min and Max vertices."""

from fractions import Fraction as F
from functools import cmp_to_key
from itertools import product

from minmax_recovery_core import INF, Mobius, Surd, compare, lfp_bruteforce, make_net, same, sp


def expand(data, edges, eta):
    """Expose each internal clamp, then discount once at the original target."""
    n = len(data)
    constants = list(map(F, data))
    is_min = [False, True]
    arcs = []
    for edge in edges:
        m = edge.mapping
        lo = len(constants)
        constants.extend([edge.floor, edge.cap])
        is_min.extend([False, True])
        arcs.extend([(edge.source, lo, (m.a, m.b, m.c, m.d)),
                     (lo, lo + 1, (1, 0, 0, 1)),
                     (lo + 1, edge.target, (1 - eta, 0, 0, 1))])
    for i in range(n):
        constants[i] *= 1 - eta
    # The original vertices have a positive constant and all incoming edge clamps have
    # positive lower and finite upper endpoints. The external box is therefore inactive.
    values = lfp_bruteforce(make_net(len(constants), arcs, is_min, constants))
    return values[:n]


def options(data, edges, x):
    return [Surd(F(data[1])), *(e(x[e.source]) for e in edges if e.target == 1)]


def pinned(data, edges, choice):
    keep = [e for e in edges if e.target == 0]
    if choice:
        keep.append([e for e in edges if e.target == 1][choice - 1])
    floors = [F(data[0]), F(0 if choice else data[1])]
    return sp.solve(sp.Network(["max", "min"], keep, floors)).values


def check():
    eta = F(1, 2**64)
    count = ties = irrational = 0
    for loop, back, bounds, ceiling in product(
            [(1, 0, 0, 1), (2, 1, 1, 2), (3, 1, 1, 1), (1, 1, 0, 1)],
            [(1, 0, 0, 1), (1, 1, 0, 2)],
            [(1, 1), (1, 3), (2, 5)], [1, 2, 4]):
        data = (F(1, 2), ceiling)
        edges = [sp.Edge(0, 0, Mobius.make(*loop), "loop", F(1, 4), F(6)),
                 sp.Edge(1, 0, Mobius.make(*back), "return", F(1, 4), F(4)),
                 sp.Edge(0, 1, Mobius.make(1, 0, 0, 1), "choice", *map(F, bounds))]
        x = expand(data, edges, F(0))
        w = expand(data, edges, eta)
        assert all(value is not INF and compare(Surd(eta), value) < 0
                   and compare(value, Surd(1 / eta)) < 0 for value in w)
        assert all(compare(a, b) <= 0 for a, b in zip(w, x, strict=True))
        scores = options(data, edges, w)
        best = min(scores, key=cmp_to_key(compare))
        true_scores = options(data, edges, x)
        for i, score in enumerate(scores):
            if compare(score, best) == 0:
                assert compare(true_scores[i], x[1]) == 0
                assert same(pinned(data, edges, i), x)
        count += 1
        ties += compare(*scores) == 0
        irrational += any(value.q != 0 for value in x)
    assert ties and irrational
    print(f"Clamped recovery passed on {count} networks, {ties} ties, "
          f"{irrational} with irrational least values.")


if __name__ == "__main__":
    check()
