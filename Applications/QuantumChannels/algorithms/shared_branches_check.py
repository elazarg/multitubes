"""Zero overlaps and forbidden correlations on branches with multiple leaves."""

from itertools import product
from math import prod

from odd_parity_check import coefficients, graph, insert, sign
from squarefree import _bits, _subsets, _tables


def transpose_spectrum(values, odd, cut):
    """All graph-basis eigenvalues by integer Walsh transform, indexed by minus set."""
    row = [v*sign(odd[s & cut] & s & ~cut) for s, v in enumerate(values)]
    for bit in _bits(len(row)-1):
        for j in range(len(row)):
            if not j & bit:
                x, y = row[j], row[j | bit]
                row[j], row[j | bit] = x+y, x-y
    return row


def check(sizes, all_cuts=False):
    k = len(sizes)
    left = sum(sizes)+1
    a, v = 1, 1 << (left+k)
    groups = [((1 << m)-1) << (1+sum(sizes[:i])) for i, m in enumerate(sizes)]
    centres = [1 << (left+i) for i in range(k)]
    mark = (1 << left)-1
    old = graph(left+k, [(left+i, j) for i, b in enumerate(groups)
                         for j in range(left) if (b | a) >> j & 1])
    odd, _, _ = _tables(insert(old, mark))
    c = coefficients(old, mark)
    full = 2*v-1
    assert c[0] == sum(prod(2**m+t*4**m for m in sizes) for t in (1, 3))
    if not k % 2:
        masks = [s for s in _subsets(full) if s & (v | a | sum(centres)) == v | a | sum(centres)
                 and all(sign(s & b) == -1 for b in groups)]
        assert len(masks) == 2**(sum(sizes)-k)
        for s in masks:
            assert c[s] == 1
            assert odd[s] == (v | a)
            # K_s has two Y letters and an odd number of induced edges.
            edges = sum((odd[i] & s).bit_count() for i in _bits(s))//2
            assert edges % 2
        if sizes == (2, 2):
            assert c[0] == 3104 and len(masks) == 4

    switches = [[t for t in (0, *_subsets(b | x)) if t != b and t != x]
                for b, x in zip(groups, centres)]
    count = 0
    for sets in product(*switches):
        switch = sum(sets)
        cut = mark ^ switch
        minus = full ^ (switch & mark)
        assert sum(sign(s & minus)*sign(odd[s & cut] & s & ~cut)*y
                   for s, y in enumerate(c)) == 0
        count += 1
    if all_cuts:
        for cut in range(v):
            assert min(transpose_spectrum(c, odd, cut)) >= 0
    print(sizes, count, 'kernel constraints,', v*len(c) if all_cuts else 0,
          'eigenvalues audited', flush=True)


def overlap_checks():
    # Gaussian integers. The numbers in these branch sums are small and exactly representable.
    samples = [a+b*1j for a in range(-2, 3) for b in range(-1, 2)]
    count = 0
    for m in (2, 3):
        for leaves in product(samples, repeat=m):
            def pair(switched):
                terms = [-z.conjugate() if switched >> i & 1 else z for i, z in enumerate(leaves)]
                return tuple(prod(1+s*t for t in terms) for s in (1, -1))

            p, q = pair(0)
            if p*p.conjugate() == q*q.conjugate():
                continue
            rows = [pair(t) for t in range((1 << m)-1)]
            rank_two = any(p*y != q*x for x, y in rows)
            assert rank_two == (leaves not in [(1,)*m, (-1,)*m])
            if not rank_two:
                # Orient all ratios to +1 by K_x and use the two opposite switches.
                leaves = (1,)*m
                rows = [pair(0), pair((1 << m)-1)]
                for x, r in product(samples, (1, -1)):
                    (u, w), (y, z) = rows
                    assert (u+r*x*w, y+r*x.conjugate()*z) == (2**m, r*x.conjugate()*2**m)
                    assert (w+r*x*u, z+r*x.conjugate()*y) == (r*x*2**m, 2**m)
            count += 1
    return count


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    print(overlap_checks(), 'unbalanced branch tuples')
    for ms in [(2, 2), (2, 3), (3, 3), (2, 4), (2, 2, 2), (2, 2, 2, 2)]:
        check(ms, len(ms) == 2)
