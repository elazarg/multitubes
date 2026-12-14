"""Check the one-angle criterion against all signed blocks and dense partial transposes."""

from fractions import Fraction as Q
from itertools import combinations, product
from random import Random

import numpy as np

from forest_dephasing_check import partial_transpose
from phase_interval import phase_interval
from phase_response_check import signed


def brute(levels, edges, pair):
    n = len(levels)
    i, j = pair
    others = [k for k in range(n) if k not in pair]
    low, high = Q(0), Q(1)
    for bits in product(range(2), repeat=len(others)):
        flips = [k for k, bit in zip(others, bits) if bit]
        a, b, c, d = (signed(levels, edges, flips+extra)
                      for extra in ([], [i], [j], [i, j]))
        if min(a+d, b+c) < 0:
            return None
        slope = ((a-d)**2-(b-c)**2)/4
        for x, y in ((a*d, slope), (b*c, -slope)):
            if y > 0:
                low = max(low, -x/y)
            elif y < 0:
                high = min(high, -x/y)
            elif x < 0:
                return None
    return (low, high) if low <= high else None


def dense(levels, edges, pair, interval):
    n = len(levels)
    tests = {Q(0), Q(1), Q(1, 5), Q(1, 2)}
    if interval:
        tests.update(interval)
    count = 0
    for u in tests:
        phase = 1-2*float(u) + 2j*np.sqrt(float(u*(1-u)))
        gates = [(a, b, -1) for a, b in edges] + [(*pair, phase)]
        expected = interval is not None and interval[0] <= u <= interval[1]
        for sides in product(range(2), repeat=n-1):
            sides = (0, *sides)
            mat = partial_transpose(list(map(float, levels)), gates, [1]*n, sides)
            passed = np.linalg.eigvalsh(mat)[0] >= -1e-10
            if expected or sides == tuple(k % 2 for k in range(n)):
                assert passed == expected, (levels, edges, pair, interval, u, sides)
            count += 1
    return count


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    path = [(0, 1), (1, 2), (2, 3)]
    rng = Random(151215)
    count = 0
    for a, result in [(Q(1, 3), (Q(0), Q(64, 207))),
                      (Q(3, 8), (Q(165359, 1430784), Q(277009, 1430784)))]:
        levels = (a, Q(1, 4), Q(1, 6), a)
        assert phase_interval(levels, path, (0, 3)) == result == brute(levels, path, (0, 3))
        count += dense(levels, path, (0, 3), result)
    for k in range(300):
        n = 2 + k % 6
        pairs = [(i, j) for i, j in combinations(range(n), 2) if (i+j) % 2]
        pair = rng.choice(pairs)
        edges = [e for e in pairs if e != pair and rng.randrange(2)]
        levels = [Q(1, rng.randrange(2, 11)) for _ in range(n)]
        if k % 3 == 0:
            levels[rng.randrange(n)] = Q(k % 2)
        interval = phase_interval(levels, edges, pair[::-1], rng.sample(range(n), n))
        assert interval == brute(levels, edges, pair), (levels, edges, pair)
        if k < 72 and n <= 5:
            count += dense(levels, edges, pair, interval)
    print('302 exact intervals and', count, 'dense partial transposes')
