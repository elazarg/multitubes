"""Reconstruct zero replicas and the diagonal comparisons from signed subgroups."""

from collections import Counter
from functools import cache
from fractions import Fraction

from mixed_incidence import Construction, adjacent, both
from squarefree import _bits, _subsets, _tables
from squarefree_check import blocks


def group(words, side, require):
    span = {0: 1}
    for x in words:
        a, s = abs(x), 1 if x > 0 else -1
        assert a and not a & ~side
        if a not in span:
            span.update({a ^ b: s*v for b, v in span.items()})
        assert span[a] == s
    assert len(span) == len(words)+1
    if words and require:
        assert sum(span.values()) == 0
    return span


def check(g):
    l = (g[0] & -g[0])-1
    full = (1 << len(g))-1
    r = full ^ l
    assert all(not g[i] & (l if (1 << i) & l else r) for i in range(len(g)))
    a = Construction(l)
    odd, h, inv = _tables(g)
    even = [v if not s & odd[s] else 0 for s, v in enumerate(h)]
    c = [1]
    for s in range(1, full+1):
        c.append(-sum(even[t]*c[s ^ t] for t in _subsets(s)))

    @cache
    def ratio(s, m):
        return sum(h[t]*inv[s ^ t]*(-1)**(m & t).bit_count() for t in both(s))

    def verify(rows, u, f=0, t=0, diagonal=False):
        target = Counter()
        for (p, q), value in rows.items():
            assert value > 0
            x, y = group(p, l & u, True), group(q, r, not f)
            if not f:
                assert p or q
            if diagonal and q and not any(b & f for b in x):
                continue
            for b, i in x.items():
                for z, j in y.items():
                    assert not (odd[b] & z or odd[z] & b)
                    if diagonal and b & f:
                        continue
                    target[b | z] += i*j*value*(-1)**(z & t).bit_count()
        return target

    n = m = 0
    for f in _bits(l):
        terms = a.prepare(g, full, f)
        total = verify(terms, full)
        assert all(total[s] == even[s]*c[full ^ s] for s in range(full+1)), (g, f)
        n += len(terms)
        u = full ^ f
        for t in both(r):
            d = adjacent(g, f) ^ t
            if sum((adjacent(g, j) & u).bit_count()+bool(t & j)+bool(d & j) > 2
                   for j in _bits(r)) > 2:
                continue
            slack = a.slack(g, full, f, t)
            val = verify(slack, u, f)
            val.update(verify(terms, full, f, t, True))
            target = {}
            for v in sorted(both(u)):
                # Directly convolve the two sign ratios before multiplying by F.
                z = sum(ratio(k, t)*ratio(v ^ k, d) for k in both(v))
                target[v] = Fraction(3*z, 1 << v.bit_count())
            rhs = {s: even[s]*sum(target[v]*c[u ^ s ^ v] for v in both(u ^ s))
                   for s in both(u)}
            assert all(val[s] == rhs[s] for s in rhs), (g, f, t)
            m += 1
    for fn in (a.prepare, a.slack, a.scalar, a.ratio, a.z, a.recip, a.odd):
        fn.cache_clear()
    return n, m


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for size in range(4, 9):
        data = []
        for g in blocks(size):
            left = (g[0] & -g[0])-1
            for first in (left, ((1 << size)-1) ^ left):
                order = [i for s in (first, ((1 << size)-1) ^ first)
                         for i in range(size) if (1 << i) & s]
                h = tuple(sum(1 << j for j, b in enumerate(order) if g[i] & (1 << b))
                          for i in order)
                if sum(v.bit_count() > 2 for v in h[first.bit_count():]) <= 2:
                    data.append(check(h))
        print(size, len(data), *map(sum, zip(*data)), flush=True)

    # A six-cycle on the incidence side plus two overlapping exceptional sites.
    cols = (3, 6, 5, 11, 14)
    rows = tuple(sum(16 << j for j, mask in enumerate(cols) if mask & b)
                 for b in (1, 2, 4, 8))
    print("Nine sites", *check(rows+cols))
