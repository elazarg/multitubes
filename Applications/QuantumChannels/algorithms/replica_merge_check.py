"""Reconstruct replica columns, shifted charges and slacks by direct division."""

from collections import Counter
from fractions import Fraction
from functools import cache

from replica_merge import Replicas
from mixed_incidence import adjacent, both, parity
from squarefree import _bits, _subsets, _tables
from squarefree_check import blocks


def check(g, left, masks=None):
    full = (1 << len(g))-1
    right = full ^ left
    odd, h, inv = _tables(g)
    assert all(not g[i] & (left if 1 << i & left else right) for i in range(len(g)))
    a = Replicas(left)

    @cache
    def ratio(v, t):
        return sum(parity(s & t)*h[s]*inv[v ^ s] for s in both(v))

    @cache
    def scalar(v, t, d):
        return Fraction(sum(ratio(x, t)*ratio(v ^ x, d) for x in both(v)), 1 << v.bit_count())

    @cache
    def column(p):
        signs = {0: 1}
        for word in p:
            x = abs(word)
            value = 1 if word > 0 else -1
            assert not x & ~full
            if x not in signs:
                assert all(x & odd[y] == y & odd[x] for y in signs)
                signs.update({x ^ y: value*v for y, v in signs.items()})
            assert signs[x] == value
        assert len(signs) == len(p)+1
        return signs

    def expand(terms, f, allowed):
        result, cost = Counter(), Counter()
        for p, w in terms.items():
            assert w > 0
            signs = column(p)
            charged = any(x & f for x in signs)
            for x, value in signs.items():
                assert not x & ~allowed and ok[x]
                result[x] += value*w
                if charged and not x & f:
                    assert parity(x & adjacent(g, f)) == 1
                    cost[x] += value*w
        return result, cost

    stats = [0]*4
    totals = Counter()
    prices = Counter()
    for m in range(full+1) if masks is None else masks:
        if parity(m) < 0:
            continue
        ok = [not s & (odd[s] ^ m) for s in range(full+1)]
        c = [1]
        for s in range(1, full+1):
            c.append(-sum(h[x]*c[s ^ x] for x in _subsets(s) if ok[x]))
        for f in _bits(left):
            terms = a.prepare(g, full, m, f)
            total, cost = expand(terms, f, full)
            for x in both(full):
                assert total[x] == ok[x]*c[full ^ x], (g, left, m, f, x, total[x], c[full ^ x])
            if masks is None and f == left & -left:
                totals.update(total)
            stats[0] += 1
            stats[1] += len(terms)
            u = full ^ f
            for t in both(right):
                d = t ^ adjacent(g, f)
                diff = a.slack(g, full, m, f, t)
                val, _ = expand(diff, 0, u)
                for x in both(u):
                    if not ok[x]:
                        continue
                    rhs = sum(scalar(v, t, d)*c[u ^ x ^ v] for v in both(u ^ x) if c[u ^ x ^ v])
                    lhs = val[x]+parity(x & t)*cost[x]
                    assert lhs == rhs, (g, left, m, f, t, x, lhs, rhs)
                    if masks is None and f == left & -left:
                        prices[t, x] += lhs
                stats[2] += 1
                stats[3] += len(diff)
        a.slack.cache_clear()
    if masks is None:
        assert all(totals[x] == inv[full ^ x] for x in both(full))
        f = left & -left
        for t in both(right):
            d = t ^ adjacent(g, f)
            for x in both(full ^ f):
                y = full ^ f ^ x
                assert prices[t, x] == sum(scalar(v, t, d)*(1 << v.bit_count())*inv[y ^ v]
                                           for v in both(y))
    for fn in (a.prepare, a.slack, a.scalar, a.ratio, a.z, a.reciprocal, a.den, a.signed, a.odd):
        fn.cache_clear()
    return stats


def check_marked_root(g, i):
    """Compare the two-site scalar allowance with its lower bound on the deletion."""
    a, b = _bits(adjacent(g, i))
    u = ((1 << len(g))-1) ^ i ^ a ^ b
    _, h, inv = _tables(g)
    r, s = adjacent(g, a) & u, adjacent(g, b) & u

    @cache
    def ratio(v, t):
        return sum(parity(w & t)*h[w]*inv[v ^ w] for w in both(v))

    @cache
    def pair(v, t, d):
        return sum(ratio(x, t)*ratio(v ^ x, d) for x in both(v))

    count = 0
    for j in both(u):
        lo = 4*sum(pair(x, j, j)*pair(u ^ x, r, s) for x in both(u))
        for t in (j, j | a):
            val = pair(u | a | b, t, t ^ a ^ b)
            assert val >= lo
            count += 1
    return count


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    for n in range(4, 8):
        data = []
        for graph in blocks(n):
            low = (graph[0] & -graph[0])-1
            for l in (low, ((1 << n)-1) ^ low):
                if sum(d.bit_count() > 2 for i, d in enumerate(graph) if not (1 << i) & l) <= 1:
                    data.append(check(graph, l))
        print(n, len(data), *map(sum, zip(*data)), flush=True)
    cols = (3, 6, 12, 9, 15)
    rows = tuple(sum(16 << j for j, x in enumerate(cols) if x & b) for b in (1, 2, 4, 8))
    print("Nine-site example", *check(rows+cols, 15, [3, 85, 255, 306]))
    data = []
    for l, r in ((2, 2), (2, 3), (3, 2)):
        for edges in range(1 << (l*r)):
            left = (1 << l)-1
            cols = tuple((edges >> (j*l)) & left for j in range(r))
            if sum(c.bit_count() > 2 for c in cols) <= 1:
                rows = tuple(sum((1 << (l+j)) for j, x in enumerate(cols) if x & b)
                             for b in _bits(left))
                data.append(check(rows+cols, left))
    print("Labelled graphs", len(data), *map(sum, zip(*data)))
    print("Marked roots", sum(check_marked_root(g, i) for n in range(4, 9) for g in blocks(n)
                              for i in _bits((1 << n)-1) if adjacent(g, i).bit_count() == 2))
