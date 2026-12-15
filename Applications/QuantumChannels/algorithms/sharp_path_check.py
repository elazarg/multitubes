"""Check both sides of sharp path contraction by exact arithmetic."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod

from attenuated_paths_check import graph, table, verified
from incidence_split_check import tables, times
from sharp_path import shortcut, terms, weight
from squarefree import _tables


def path(n):
    return graph(n, [(i, i+1) for i in range(n-1)])


def dual(m, j, a):
    """Evaluate on the open path, skipping selections isolating j."""
    t = 0
    for s, w in a.items():
        if s >> (j-1) & 7 == 2:
            continue
        t += (-1)**(s.bit_count() + (s & (s >> 1)).bit_count())*w
    return t


def check(edges):
    m = len(edges)-1
    n = m+2
    p = path(n)
    ring = graph(n, [(i, (i+1) % n) for i in range(n)])
    size = 1 << m
    d = shortcut(edges)
    if all(w == 1 for w in edges):
        assert d == Fraction(2, size)
        inv, r = tables(path(m))
        a, b = 1, size//2
        rhs = [times(inv, v)[::-1] for v in
               [times(r(a), r(b)), r(a | b), r(b), r(a), r(0)]]
    else:
        # Recover all five targets from independent open and closed divisions.
        path_edges = {(i, i+1): w for i, w in enumerate(edges)}
        a = table(n, path_edges)[0]
        b = table(n, path_edges | {(0, n-1): 1})[0]
        rhs = [[(a[i]+b[i])/4 for i in range(0, 2*size, 2)],
               [(b[i]-a[i])/2 for i in range(0, 2*size, 2)],
               a[1:2*size:2], a[2*size::2], a[2*size+1::2]]
        assert all(a[s] == b[s] for s in range(4*size) if s & (1 | 2*size))
    assert rhs[0][0]-rhs[1][0] == prod(1+w for w in edges)
    assert rhs[0][1:] == rhs[1][1:]
    acc = [Counter() for _ in rhs]
    count = 0

    def add(w, v, multipliers):
        for s, k in v.items():
            u = s >> 1 & (size-1)
            x, y = s & 1, s >> (n-1)
            for j in ([0, 1] if x+y == 0 else [1+x+2*y]):
                acc[j][u] += k*w*multipliers[j]

    for kind, w, v, other in terms(edges):
        assert w > 0
        verified(v, ring if kind == 'shortcut' else p)
        reduced = v
        if kind == 'shortcut':
            factors = [2+d, 1, 1, d]
            reduced = {s: k*factors[(s & 1)+2*(s >> (m+1))] for s, k in v.items()}
        for j in range(1, m+1):
            assert dual(m, j, reduced) >= (kind == 'shortcut'), (m, j, kind, reduced)
            if other is not None:
                assert dual(m, j, other) == 0
        count += 1
        if kind == 'shortcut':
            add(w, v, (1, -d, 1, 1, d))
        elif kind == 'plain':
            add(w, v, (1, 1, 1, 1, 1))
        else:
            verified(other, p)
            assert all(not (s >> (m+1)) for s in v)
            assert all(not s & 1 for s in other)
            assert {s:k for s, k in v.items() if not s & 1} == {
                s:k for s, k in other.items() if not s >> (m+1)}
            add(w, v, (1, 0, 1, 0, 0))
            add(w, other, (0, 0, 0, 1, 0))
    for row, actual in zip(rhs, acc, strict=True):
        assert all(actual[j] == k for j, k in enumerate(row))
    a = {2*i: 2*rhs[0][i]-rhs[1][i] for i in range(size)}
    for idx, side in enumerate((1, 2*size, 2*size+1), 2):
        a.update({2*i+side: rhs[idx][i] for i in range(size)})
    for j in range(1, m+1):
        assert dual(m, j, a) == weight(edges, 1 << j)
        assert d*dual(m, j, a) >= prod(edges)
    if m <= 8 and all(w == 1 for w in edges):
        for edge, h in enumerate((p, ring)):
            direct = _tables(h)[2][::-1]
            for s, k in enumerate(direct):
                j = (s & 1)+2*(s >> (m+1))
                u = s >> 1 & (size-1)
                assert k == (rhs[1+j][u] if j else
                             2*rhs[0][u]+(2*edge-1)*rhs[1][u])
    return count


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    for m in range(2, 13, 2):
        print(m+2, check((1,)*(m+1)), 5 << m, flush=True)
    for m in (2, 4, 6):
        values = (Fraction(0), Fraction(1, 3), Fraction(1)) if m < 6 else (Fraction(1, 2), Fraction(1))
        cases = [check(e) for e in product(values, repeat=m+1) if min(e) < 1]
        print(m+2, len(cases), sum(cases), len(cases)*(5 << m), flush=True)
