"""Compare the local log test to exact counts and independently enumerated corners."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from random import Random

from graph_ppt import ppt
from local_threshold import _graph, _rooted, _screen, local_test, order, ppt_interval


def signed_sum(levels, edges, k):
    """Z(x p) by enumeration, with optional negative values in p."""
    z = [Q(0)] * (k + 1)
    for mask in range(1 << len(levels)):
        size = mask.bit_count()
        if size <= k:
            term = prod(-x for i, x in enumerate(levels) if mask >> i & 1)
            term *= prod(w for i, j, w in edges if (mask >> i) & (mask >> j) & 1)
            z[size] += term
    return z


def log_direct(z):
    """Use powers of 1-Z, independently of the derivative recurrence."""
    poly = [Q(0)] * len(z)
    power = [Q(1)] + poly[1:]
    for k in range(1, len(z)):
        power = [-sum((z[i] * power[j-i] for i in range(1, j+1)), Q(0))
                 for j in range(len(z))]
        poly = [a + b / k for a, b in zip(poly, power, strict=True)]
    return poly


def least(levels, edges):
    n = len(levels)
    return min(sum(signed_sum([x*s for x, s in zip(levels, signs, strict=True)], edges, n))
               for signs in product((-1, 1), repeat=n))


def verify(levels, edges, delta, k, adaptive):
    q = [p * (1 - delta) for p in levels]
    rooted = _rooted(_graph(len(q), edges), q, k + 1)
    full = log_direct(signed_sum(q, edges, k+1))
    for i, row in enumerate(rooted):
        deleted = q.copy()
        deleted[i] = 0
        other = log_direct(signed_sum(deleted, edges, k+1))
        assert all(isinstance(x, Q) and x == a - b >= 0
                   for x, a, b in zip(row, full, other, strict=True))
    m = 1
    while delta * (1 << m) < 1:
        m += 1
    answer = all(sum(row[:k+1]) <= m for row in rooted)
    strict = least([p * (1-delta)**2 for p in q], edges) > 0
    failed = least(levels, edges) < 0
    assert strict if answer else failed
    assert strict if local_test(levels, edges, delta) else failed
    if adaptive:
        for j in (2, 4, 8):
            trial = _screen(q, [row[:j+2] for row in rooted], delta, j)
            if trial is not None:
                assert strict if trial else failed
                return trial
    return None


def main():
    # All signed simple graphs on three vertices, including zero interactions.
    rng = Random(8857)
    delta = Q(1, 2)
    k = order(delta, 2)
    counts = {True: 0, False: 0, None: 0}
    for ws in product((-1, 0, 1), repeat=3):
        edges = [(i, j, w) for (i, j), w in zip(combinations(range(3), 2), ws) if w != 1]
        for levels in [[Q(1, 8)] * 3, [Q(1)] * 3, [Q(rng.randrange(9), 8) for _ in range(3)]]:
            counts[verify(levels, edges, delta, k, True)] += 1
    assert counts[False] and counts[True]
    print("Verified 81 local comparisons. Early stopping outcomes", counts)
    for _ in range(24):
        edges = [(i, j, Q(rng.randrange(-4, 4), 4)) for i, j in combinations(range(4), 2)]
        verify([Q(rng.randrange(17), 16) for _ in range(4)], edges, delta, order(delta, 3), False)
    print("Verified 24 systems of rational pair interactions.")
    # More vertices than the truncation order. These comparisons use the local algorithm.
    edges = [(i, (i+1) % 32, -1) for i in range(32)]
    assert local_test([Q(1, 16)] * 32, edges, delta)
    assert not local_test([Q(1, 2)] * 32, edges, delta)
    for n in (4, 8, 16, 32):
        pairs = [(i, (i+1) % n) for i in range(n)]
        a, b = ppt_interval(n, pairs, Q(1, 40))
        assert b - a <= Q(1, 40) and ppt([a]*n, pairs) and not ppt([b]*n, pairs)
    assert ppt_interval(301, [(0, i) for i in range(1, 301)], Q(1, 20)) == (0, Q(1, 20))
    print("Verified the local route on a 32-cycle, four intervals and the star shortcut.")


if __name__ == "__main__":
    main()
