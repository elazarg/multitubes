"""Check lifted columns, inverse bounds and a threshold enclosure exactly."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import prod

from independent_columns import IndependentColumns, subsets
from squarefree import _bits
from squarefree_obstruction_check import example

counts = Counter()


def check(graph, marked, physical=False):
    f = IndependentColumns(graph, marked)
    counts["frames"] += 1
    ordinary = f.ordinary
    for s in range(f.full+1):
        a = s & ordinary
        e = marked & ~f.neighbours[a]
        if not e & s:
            blocks = f.column(s)
            counts["lifts"] += 1
            counts["multi"] += int(len(blocks) > 1)
            for block in blocks:
                span = {0}
                for i, (x, sign) in enumerate(block):
                    assert not x & ~s and x not in span
                    assert sign in (-1, 1)
                    for y, _ in block[:i]:
                        assert x & f.odd[y] == y & f.odd[x]
                    for y in _bits(e):
                        assert x & f.odd[y] == y & f.odd[x]
                    span |= {y ^ x for y in span}
                if a:
                    assert any(f.sign[x] == -sign for x, sign in block)
        lifted = f.lift(s)
        assert lifted[s] == 1
        norms = Counter()
        empty = Counter()
        total = Counter()
        for j, v in f.inverse(s).items():
            r = j & ordinary
            assert not j & ~s
            assert not f.odd[s ^ j] & r
            norms[r] += abs(v)
            if not marked & f.neighbours[r]:
                empty[r] += v*f.sign[j & marked]
            for t, coeff in f.lift(j).items():
                total[t] += coeff*v
        assert {t: v for t, v in total.items() if v} == {s: 1}
        assert empty[0] == f.sign[s]
        for r, norm in norms.items():
            d = (a ^ r).bit_count()
            assert norm <= (1 if d <= 2 else 2**d), (graph, marked, s, r, norm)
            assert abs(empty[r]) <= 1
            counts["rows"] += 1
    if physical:
        levels = [Q(1, i+3) for i in range(len(graph))]
        words = f.thermal(levels)
        assert len(words) == f.full+1
        data = {s: prod(levels[i.bit_length()-1] for i in _bits(s)) for s in range(f.full+1)}
        assert f.reconstruct(words) == data
        counts["tables"] += 1
    f.column.cache_clear()
    f.inverse.cache_clear()


def triangle():
    graph, left, _ = example(1)
    f = IndependentColumns(graph, 255 ^ left)
    p = Q(19, 20)
    coeffs = []
    for j in range(4):
        data = {s: p**((s & ~left).bit_count()) for s in range(256)
                if (s & left).bit_count() == j}
        words = f.coordinates(data)
        assert f.reconstruct(words) == data
        coeffs.append(words)
    lo, hi = Q(1, 2433000), Q(1, 2432000)
    for row in set().union(*coeffs):
        polynomial = [cs.get(row, 0) for cs in coeffs]
        if row == (0, 0, 0):
            def value(t):
                return sum(v*t**i for i, v in enumerate(polynomial))
            assert value(lo) > 0 > value(hi)
            continue
        assert sum(v*(lo if v >= 0 else hi)**i for i, v in enumerate(polynomial)) > 0
    check(graph, 255 ^ left, True)


def run():
    for a, b in product(range(1, 4), repeat=2):
        for edges in range(1 << (a*b)):
            graph = [0]*(a+b)
            for i, j in product(range(a), range(b)):
                if edges >> (i*b+j) & 1:
                    graph[i] |= 1 << (a+j)
                    graph[a+j] |= 1 << i
            counts["graphs"] += 1
            for marks in subsets((1 << a)-1):
                check(graph, marks, marks == (1 << a)-1)
    triangle()
    print(counts)


if __name__ == "__main__":
    run()
