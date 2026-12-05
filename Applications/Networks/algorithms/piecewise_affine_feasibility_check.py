#!/usr/bin/env python3
"""Differential tests against the branch product, plus exact endpoint and coupling regressions."""

from fractions import Fraction as Q
from itertools import product
from random import Random

from piecewise_affine_feasibility import Edge, affine_row, affine_witness, capped_feasible, solve


def exhaustive(n, edges):
    for selected in product(*(range(len(e.lines)) for e in edges)):
        rows = []
        for e, i in zip(edges, selected):
            rows.append(affine_row(e, e.lines[i]))
            if i:
                rows.append(({e.source: Q(-1)}, -e.knots[i-1]))
            if i < len(e.knots):
                rows.append(({e.source: Q(1)}, e.knots[i]))
        if affine_witness(n, rows) is not None:
            return True
    return False


def check(n, edges, expected):
    calls = 0

    def counted(n, rows):
        nonlocal calls
        calls += 1
        return affine_witness(n, rows)

    point = solve(n, edges, counted)
    assert (point is not None) == expected, (edges, point, expected)
    if point is not None:
        assert all(isinstance(x, Q) for x in point)
        assert all(e.value(point[e.source]) <= point[e.target] for e in edges)
    k = len({(e.source, t) for e in edges for t in e.knots})
    assert calls <= (1+k) * (1+n*(n+1)**2)
    return calls


def edge(u, v, knots, slopes, shift):
    """Fix the left ray, then determine all other intercepts by continuity."""
    knots = tuple(map(Q, knots))
    lines = [(Q(slopes[0]), Q(shift))]
    for t, slope in zip(knots, slopes[1:]):
        a, b = lines[-1]
        lines.append((Q(slope), (a-slope)*t + b))
    return Edge(u, v, knots, tuple(lines))


def main():
    check(0, [], True)
    check(3, [], True)
    check(1, [edge(0, 0, [], [1], 1)], False)
    check(1, [edge(0, 0, [], [2], 3)], True)
    # x >= 1/3 and x >= 2*x - 1/3 force a nonintegral singleton.
    q = Q(1, 3)
    fixed = [edge(0, 0, [q], [0, 0], q), edge(0, 0, [], [2], -q)]
    assert solve(1, fixed) == [q]
    # The first loop permits (-infinity,0] union [2,infinity), the second vertex only 1.
    # The two identity edges force the coordinates to agree.
    disconnected = edge(0, 0, [0, 1, 2], [1, 2, 0, 1], 0)
    pin = [edge(1, 1, [], [0], 1), edge(1, 1, [], [2], -1)]
    check(2, [disconnected, *pin], True)
    check(2, [disconnected, *pin, edge(0, 1, [], [1], 0), edge(1, 0, [], [1], 0)], False)
    # Requiring row 1 -> 0 excludes the cap at 1. Promoting 1 excludes the cap at 2.
    # An unreachable cap alone is consistent; the last promoted target decides feasibility.
    caps = [Q(0), Q(1), Q(2)]
    box = [({v: Q(1)}, t) for v, t in enumerate(caps)]
    incoming = [[({1: Q(1), 0: Q(-1)}, Q(0))], [({2: Q(1), 1: Q(-1)}, Q(0))], []]

    def query(rows):
        return affine_witness(3, rows)

    assert capped_feasible(box, incoming, caps, {0}, query)
    incoming[2].append(({}, Q(-1)))
    assert not capped_feasible(box, incoming, caps, {0}, query)
    # Even distinct, two-piece parallel edges do not cause independent branch decisions.
    parallel = [edge(0, 0, [1], [1, 0], i) for i in range(1, 65)]
    calls = check(1, parallel, True)
    assert solve(1, parallel) == [65]

    rng = Random(24051)
    feasible = 0
    for _ in range(600):
        n = rng.randint(1, 4)
        edges = []
        for _ in range(rng.randint(1, 5)):
            knots = sorted(rng.sample(range(-3, 4), rng.randrange(3)))
            slopes = rng.choices([0, Q(1, 2), 1, 2, 3], k=len(knots)+1)
            edges.append(edge(rng.randrange(n), rng.randrange(n), knots, slopes,
                              Q(rng.randint(-5, 5), rng.randint(1, 3))))
        expected = exhaustive(n, edges)
        check(n, edges, expected)
        feasible += expected
    print(f"600 differential cases: {feasible} feasible, {600-feasible} infeasible")
    print(f"64 distinct parallel edges: {calls} TVPI calls, 2^64 branch tuples")


if __name__ == "__main__":
    main()
