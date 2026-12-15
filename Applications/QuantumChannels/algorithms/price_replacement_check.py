"""Independent ordered partition, sign matrix and edge substitution checks."""

from collections import Counter
from functools import cache
from itertools import product

from squarefree import _bits, _subsets, _tables


def subsets(mask):
    yield 0
    yield from _subsets(mask)


def graph(n, edges):
    g = [0]*n
    for a, b in edges:
        g[a] |= 1 << b
        g[b] |= 1 << a
    return tuple(g)


def layers(h, sites, prices=(), before=(), weak=()):
    """Place the numerator, then all nonempty denominator layers, earliest first."""
    def factor(pending, layer):
        for u, v in before:
            if pending & u and layer & v:
                return 0
        for u, v in weak:
            if (pending ^ layer) & u and layer & v:
                return 0
        if prices:
            f, i, x, y = prices
            if pending & f and pending & i:
                if layer & (f | i) == f:
                    return x
                if layer & (f | i) == i:
                    return y
        return 1

    @cache
    def tail(mask):
        if not mask:
            return 1
        return -sum(h[t]*factor(mask, t)*tail(mask ^ t) for t in _subsets(mask))

    return {s: factor(sites, s)*tail(sites ^ s) for s in subsets(sites)}


def test_projection(g, prices, u, v, counts):
    """Insert v after u using the matrix quotient or the two terminal cases."""
    odd, h, b = _tables(g)
    full = len(h)-1
    actual = layers(h, full, prices, before=((u, v),))
    f, i, x, y = prices
    predicted = dict.fromkeys(actual, 0)
    if v in (f, i):
        if v == f:
            f, i, x, y = i, f, y, x
        middle = full ^ f ^ i

        @cache
        def ratio(tag, mask):
            return sum(h[t]*(-1)**((t & odd[tag]).bit_count())*b[mask ^ t]
                       for t in subsets(mask))

        for d in subsets(middle ^ u):
            a = x*ratio(i, d)
            c = ratio(f | i, d)+y*sum(ratio(f, t)*ratio(i, d ^ t) for t in subsets(d))
            for s in subsets(middle ^ d):
                predicted[s] += a*b[middle ^ d ^ s ^ f]+c*b[middle ^ d ^ s]
                predicted[s | f] += a*b[middle ^ d ^ s]
        counts["later_tag"] += 1
    else:
        middle = full ^ f ^ i ^ v

        def entry(k, j, t):
            mult = x if k == f+i and j == f else y if k == f+i and j == i else 1
            return h[t | (k ^ j)]*mult

        @cache
        def w(k, j, mask):
            # Solve M W = M^- in increasing row and ordinary degree.
            val = entry(k, j, mask)*(-1)**((odd[v] & (mask | (k ^ j))).bit_count())
            val -= sum(entry(k, j | l, t)*w(j | l, j, mask ^ t)
                       for l in subsets(k ^ j) for t in subsets(mask)
                       if t or (j | l) != k)
            assert val >= 0
            counts["matrix_entries"] += 1
            return val

        for k in subsets(f | i):
            for j in subsets(k):
                for mask in subsets(middle):
                    w(k, j, mask)
        for j in subsets(f | i):
            if u in (f, i) and not j & u:
                continue
            for mask in subsets(middle & ~u):
                val = w(f | i, j, mask)
                for s, coeff in layers(h, (middle ^ mask) | j, prices).items():
                    predicted[s] += val*coeff
        counts["later_ordinary"] += 1
    assert actual == predicted


def test_substitution(g, prices, u, v, counts):
    """Compare the five-table rule for an extra length-three path to full expansion."""
    full = (1 << len(g))-1
    a, d = full+1, 2*(full+1)
    h = _tables(g)[1]
    total = layers(h, full, prices)
    uv = layers(h, full, prices, before=((u, v),))
    vu = layers(h, full, prices, before=((v, u),))
    adj = list(g) + [u | d, v | a]
    adj[u.bit_length()-1] |= a
    adj[v.bit_length()-1] |= d
    expanded = layers(_tables(adj)[1], full | a | d, prices)
    for s in subsets(full):
        for k, t in enumerate((0, a, d, a | d)):
            if s & (u | v):
                sector = {u: (9, 3, 1, 1), v: (9, 1, 3, 1), u | v: (3, 1, 1, 1)}
                val = total[s]*sector[s & (u | v)][k]
            else:
                val = ((uv[s]+vu[s])*(19, 3, 3, 1)[k]
                       + (total[s]-uv[s]-vu[s])*(11, 3, 3, 1)[k])
            assert expanded[s | t] == val
            counts["substitution_entries"] += 1


def obstruction():
    g = graph(4, [(0, 1), (1, 2), (2, 3), (3, 0)])
    h = _tables(g)[1]
    t = layers(h, 15, weak=((1, 2), (8, 4)))
    h = _tables(graph(4, [(0, 3), (2, 3)]))[1]
    assert sum(h[s]*(-1 if s & 2 else 1)*w for s, w in t.items()) == -2
    return list(t[s] for s in range(16))


def main():
    counts = Counter()
    print(obstruction())
    edges = list(product(range(3), range(3, 6)))
    for mask in range(1, 512, 2):
        g = graph(6, [edges[b.bit_length()-1] for b in _bits(mask)])
        for x, y in ((0, 0), (1, 0), (0, 1)):
            prices = (1, 8, x, y)
            for a, d in edges[1:]:
                u, v = 1 << a, 1 << d
                test_projection(g, prices, u, v, counts)
                test_projection(g, prices, v, u, counts)
                if mask % 32 == 1 or mask == 511:
                    test_substitution(g, prices, u, v, counts)
    print(counts)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    main()
