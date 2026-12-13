"""Check cut-rank compression against all signed eigenvalues and variable elimination."""

from fractions import Fraction as F
from itertools import product
from random import Random

from cut_ppt import _factor, compress, ppt
from graph_ppt import ppt as bucket


def spectrum(t, edges):
    values = [F(1)]
    for i, v in enumerate(t):
        mask = sum(1 << min(a, b) for a, b in edges if max(a, b) == i)
        values += [-v*x*(-1)**(mask & k).bit_count() for k, x in enumerate(values)]
    step = 1
    while step < len(values):
        for j in range(len(values)):
            if not j & step:
                a, b = values[j], values[j+step]
                values[j], values[j+step] = a+b, a-b
        step *= 2
    return min(values) >= 0


def check(t, edges):
    for a, b, rows in compress(t, edges):
        x, y, r = _factor(rows, len(b))
        assert len(set(x)) == len(a) < 1 << r and len(set(y)) == len(b) < 1 << r
        assert all(((x[i] & y[j]).bit_count() ^ (row >> j)) % 2 == 0
                   for i, row in enumerate(rows) for j in range(len(y)))
    assert ppt(t, edges) == bucket(t, edges) == spectrum(t, edges)


def main():
    if not __debug__:
        raise SystemExit("Enable assertions.")
    rng = Random(381)
    settings = [F(0), F(1, 20), F(1, 5), F(1, 3), F(1, 2), F(1)]
    pool = list(product(range(3), range(3, 6)))
    for mask in range(512):
        edges = [e for k, e in enumerate(pool) if mask >> k & 1]
        check([F(1, 5)]*6, edges)
        check(rng.choices(settings, k=6), edges)
    for _ in range(100):
        check(rng.choices(settings, k=9), [(i, j) for i in range(4) for j in range(4, 9)
                                          if rng.randrange(2)])
    for a in settings:
        check([a, (1-a)/(1+a)], [(0, 1)])
    check([F(1)]*8, [(i, (i+1)%8) for i in range(8)])
    # A connected rank-one blow-up with an exact singular threshold.
    edges = list(product(range(50), range(50, 100)))
    t = F(1, 100)
    peak = ((1+t)**50 - (1-t)**50) / ((1+t)**50 + (1-t)**50)
    target = (1-peak)/(1+peak)
    u = F(1, 200)
    partial = ((1+u)**49 - (1-u)**49) / ((1+u)**49 + (1-u)**49)
    v = (target-partial)/(1-target*partial)
    assert 0 < v < 1
    assert ppt([t]*50 + [u]*49 + [v], edges)
    assert not ppt([t]*50 + [u]*49 + [v + F(1, 10000)], edges)
    for t, edges in [([0]*3, [(0, 1), (1, 2), (2, 0)]), ([0], [(0, 0)]),
                     ([0, 1], [(0, 1), (1, 0)]), ([0], [(1, 2)]), ([2], [])]:
        try:
            ppt(t, edges)
        except ValueError:
            continue
        raise AssertionError("Invalid input accepted.")
    print("1,131 exact spectrum comparisons, a 100-site threshold and input checks passed.")


if __name__ == "__main__":
    main()
