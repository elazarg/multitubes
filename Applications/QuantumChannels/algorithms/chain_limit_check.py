"""Direct squarefree checks of the finite chain contraction formulas."""

from itertools import product

from incidence_split_check import sign, subsets, tables, times
from odd_parity_check import graph, insert
from squarefree import _tables


def arm(m, d):
    """A chain of m complete bipartite cells, or singleton cells for d=0."""
    edges = []
    port = (1 << max(1, d))-1
    step = max(1, 2*d)+1
    for a in range(0, m*step, step):
        edges.extend((a+i, a+d+j) for i, j in product(range(d), repeat=2))
        for i in range(max(1, d)):
            if a:
                edges.append((a-1, a+i))
            if a+step < m*step:
                edges.append((a+i, a+step-1))
    return graph(m*step-1, edges), port, port << ((m-1)*step)


def chain(m, d):
    u, p, w = arm(m, d)
    _, r = tables(u)
    a = times(r(p), r(w))[-1]
    b = r(p ^ w)[-1]
    assert a > 0 and m*b == (m-1)*a
    return u, p, w, a


def check(h, n, sites, m, d):
    u, p, w, scale = chain(m, d)
    usign = _tables(u)[1]
    root = list(h)
    end = 0
    shifts = []
    for j in sites:
        k = len(root)
        shifts.append((j, k))
        root[j] |= p << k
        end |= w << k
        root.extend((s << k) | (1 << j if p >> i & 1 else 0) for i, s in enumerate(u))
    extended = insert(tuple(root), end)
    inv, r = tables(extended)
    old, rho = tables(h)
    # Condition the new hub on zero. Only stabilizers omitting it survive.
    full = len(inv)-1
    last = len(old)-1
    a = sum(1 << j for j in sites)
    numerator = _tables(h)[1]
    ratio = times(tuple(x*m**(len(sites)-(s & a).bit_count())*(m-1)**(s & a).bit_count()
                        for s, x in enumerate(numerator)), old)
    count = 0

    def contract(actual, expected):
        total = [0]*len(old)
        for s, value in enumerate(actual):
            for j, k in shifts:
                t = (s >> k) & (len(usign)-1)
                value *= usign[t]*sign(p & t if s >> j & 1 else 0)
            total[s & last] += value
        assert all(x*m**len(sites) == y*scale**len(sites)
                   for x, y in zip(total, expected, strict=True))
        return len(actual)

    # All flips at f.
    count += contract(inv[::-1][:len(inv)//2], times(ratio, old)[::-1])
    # All diagonal allowances, including masks outside the neighbourhood.
    for t in subsets(3):
        ext = times(times(r(t), r(t ^ n)), inv)
        correction = tuple(x*(3-sign(s & t)-sign(s & (t ^ n))) for s, x in enumerate(ratio))
        target = times(times(rho(t), rho(t ^ n)), times(correction, old))
        count += contract(ext[::-1][:len(ext)//2], target[::-1])

    # Compare the diagonal separately for each basis function on the contact sets.
    actual = [[0]*(len(inv)//2) for _ in range(n+1)]
    expected = [[0]*len(old) for _ in range(n+1)]
    big = r(n)
    for s in range(len(inv)//2):
        for t in subsets(full ^ s):
            actual[(s | t) & n][s] += big[full ^ s ^ t]*inv[t]
    first = times(ratio, old)
    second = times(rho(n), tuple(x*(1-sign(n & s)) for s, x in enumerate(ratio)))
    for s in range(len(old)):
        for t in subsets(last ^ s):
            k = last ^ s ^ t
            expected[(s | t) & n][s] += rho(n)[k]*first[t]+second[k]*old[t]
    for j in subsets(n):
        count += contract(actual[j], expected[j])
    return count


def two_hubs(h, n, colour, m):
    """Condition both hubs on zero and compare every old mask with the expansion."""
    u, p, w, scale = chain(m, 0)
    usign = _tables(u)[1]
    root = list(h)
    end = [0, 0]
    offsets = []
    for j in range(len(h)):
        k = len(root)
        offsets.append(k)
        root[j] |= p << k
        end[colour >> j & 1] |= w << k
        root.extend((s << k) | (1 << j if p >> i & 1 else 0) for i, s in enumerate(u))
    extended = insert(insert(tuple(root), end[0]), end[1])
    inv, r = tables(extended)
    old, rho = tables(h)
    signs = _tables(h)[1]
    last = len(old)-1
    degree = m**len(h)

    def scaled(a):
        return times(tuple(x*m**(len(h)-(s & a).bit_count())*(m-1)**(s & a).bit_count()
                           for s, x in enumerate(signs)), old)

    def contract(values, predicted):
        total = [0]*len(old)
        for s in range(len(inv)//4):
            value = values[-s-1]
            for j, k in enumerate(offsets):
                t = s >> k & (len(usign)-1)
                value *= usign[t]*sign(p & t if s >> j & 1 else 0)
            total[s & last] += value
        assert all(x*degree**2 == y*scale**len(h)
                   for x, y in zip(total, predicted[::-1], strict=True))
        return len(inv)//4

    a, b, c = scaled(colour), scaled(last ^ colour), scaled(last)
    ab = times(a, b)
    flips = tuple(2*x-degree*y for x, y in zip(ab, c, strict=True))
    count = contract(inv, times(flips, old))
    for t in subsets(colour):
        d = t ^ n
        at, bt, ct, ad, bd, cd = [
            tuple(sign(s & mask)*x for s, x in enumerate(q))
            for mask in (t, d) for q in (a, b, c)]
        terms = [ab, c, times(a, bt), times(a, bd), times(b, at), times(b, ad),
                 ct, cd, times(at, bd), times(bt, ad)]
        weights = [12, -3*degree, -3, -3, -3, -3, degree, degree, 1, 1]
        correction = tuple(sum(k*x for k, x in zip(weights, row, strict=True))
                           for row in zip(*terms, strict=True))
        predicted = times(times(rho(t), rho(d)), times(correction, old))
        count += contract(times(times(r(t), r(d)), inv), predicted)
    return count


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    for args in [(m, 0) for m in range(1, 7)]+[(4, 1), (2, 2), (1, 3)]:
        chain(*args)
    count = 0
    for mask in range(4):
        h = (4*(mask & 1), 2*(mask & 2), mask)
        for n in (1, 2, 3):
            for sites in ((0, 1), (2,)):
                for m, d in ((1, 0), (2, 0), (1, 1)):
                    count += check(h, n, sites, m, d)
    print(count, 'stabilizer coefficients')
    count = sum(two_hubs((2*i, i), 1, 1, m) for i in range(2) for m in (1, 2))
    for mask in range(4):
        for n in (1, 2, 3):
            count += two_hubs((4*(mask & 1), 2*(mask & 2), mask), n, 3, 1)
    print(count, 'two-hub coefficients')
