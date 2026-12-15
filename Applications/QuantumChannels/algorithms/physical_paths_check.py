"""Exact checks of thermal path contractions and the two-weight lower bound."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod

from attenuated_paths_check import graph, subsets, verified
from physical_paths import bounds, common_weight, effective, ratios, terms, joint_terms, joint_weight


def path(b):
    return graph(4, [(2, 0), (0, 1), (1, 3)] + [(2, 3)]*b)


def subgroups(b):
    """Generate every signed locally commuting subgroup by extensions."""
    g = path(b)
    odd = [sum(1 << i for i, row in enumerate(g) if (s & row).bit_count() % 2)
           for s in range(16)]
    seen = set()
    stack = [{0: 1}]
    while stack:
        v = stack.pop()
        key = tuple(sorted(v.items()))
        if key in seen:
            continue
        seen.add(key)
        verified(v, g)
        yield v
        for j in range(1, 16):
            if j in v or any(s & odd[j] != j & odd[s] for s in v):
                continue
            for sign in (-1, 1):
                stack.append(v | {s ^ j: sign*w for s, w in v.items()})


def necessity():
    joint = set()
    count = 0
    for b in (0, 1):
        for col in subgroups(b):
            count += 1
            v = Counter(col)
            a = 1-v[1]-v[2]-v[3]
            x = v[4]-v[6]+v[5]+v[7]
            y = v[8]-v[9]+v[10]+v[11]
            assert a >= max(x, y)
            if a == x:
                assert v[4]-v[6] >= 0
                if v[2] < v[6]:
                    raise AssertionError(col)
            if a == y:
                assert v[8]-v[9] >= 0 and v[1] >= v[9]
            if a != x or a != y or not any(s >= 12 for s in v):
                continue
            row = [b]
            for j in (0, 4, 8, 12):
                t, = [s for s in v if j <= s < j+4]
                row.append(t*v[t])
            joint.add(tuple(row))
    assert joint == {(0, 0, 4, 8, 12), (0, 0, 5, 8, 13), (0, 0, 4, 10, 14),
                     (1, 0, -6, -9, 15), (1, 0, -6, 11, -13), (1, 0, 7, -9, -14)}
    return count


def local(u, v, h0, h1):
    """Recover M,C,X,Y,Z with the common factor 1/Z removed."""
    return reconstruct([(u, v)], h0, h1, terms(u, v, h0, h1))


def reconstruct(paths, h0, h1, contributions):
    k = len(paths)
    f = 2*k
    m = 1 << f
    edges = [(a, b) for i in range(0, f, 2) for a, b in ((f, i), (i, i+1), (i+1, f+1))]
    graphs = [graph(f+2, edges+[(f, f+1)]*b) for b in (0, 1)]
    total = [Counter() for _ in range(5)]
    count = 0
    for b, w, p, q in contributions:
        count += 1
        assert w > 0
        verified(p, graphs[b or 0])
        if b is None:
            verified(q, graphs[0])
            assert all(s < 2*m for s in p) and all(not s & m for s in q)
            assert {s: k for s, k in p.items() if s < m} == {
                s: k for s, k in q.items() if s < m}
            p = p | q
        for s, k in p.items():
            t = s % m
            if s < m:
                total[0][t] += w*k
                if b is not None:
                    total[1][t] += (-1)**b*w*k/(h0, h1)[b]
            elif s < 3*m:
                total[1+(s >> f)][t] += w*k
            else:
                total[4][t] += w*k/(h0, h1)[b]
    a, r, s, c = [prod(vals) for vals in zip(*(ratios(u, v) for u, v in paths))]
    data = [[row[j] for j in range(m)] for row in total]
    coeff = [prod((1, u, v, u*v)[j >> (2*i) & 3] for i, (u, v) in enumerate(paths))
             for j in range(m)]
    for row, value in zip(data, (r*s, c, s, r, 1), strict=True):
        assert row == [value*z for z in coeff]
    return count, [[w/a for w in row] for row in data]


def quotient(n, fixed, edges):
    """Full formal coefficient after ordinary evaluation on the low bits."""
    size = 1 << len(fixed)
    denom = [F(0)]*(1 << n)
    numer = []
    for s in range(size << n):
        w = prod(x for i, x in enumerate(fixed) if s >> i & 1)
        sign = (-1)**s.bit_count()
        for (i, j), a in edges.items():
            if (s >> i) & (s >> j) & 1:
                w *= a
                sign *= -1
        numer.append(w)
        denom[s//size] += sign*w
    inv = [1/denom[0]]
    for s in range(1, 1 << n):
        inv.append(-inv[0]*sum(denom[j]*inv[s ^ j] for j in subsets(s) if j))
    return [w*inv[~(s//size)] for s, w in enumerate(numer)]


def combined(paths, direct, outside):
    """Compare all five-table substitutions with a fresh mixed division.

    The exterior is a weighted three-edge path. Decorations on the
    middle edge remain at fixed physical coherences throughout.
    """
    n = len(paths)
    fixed = tuple(x for pair in paths+outside for x in pair)
    f = len(fixed)
    edges = {(f, f+2): F(2, 3), (f+2, f+3): F(1, 4), (f+3, f+1): F(1)}
    if direct:
        edges[f, f+1] = F(1)
    for k in range(len(fixed)//2):
        i = 2*k
        b = f+2*(k >= n)
        edges[b, i] = edges[i, i+1] = edges[i+1, b+1] = F(1)
    target = quotient(4, fixed, edges)
    ext = {(i-2*n, j-2*n): x for (i, j), x in edges.items()
           if min(i, j) >= 2*n and (i, j) != (f, f+1)}
    lo = quotient(4, fixed[2*n:], ext)
    hi = quotient(4, fixed[2*n:], ext | {(f-2*n, f-2*n+1): F(1)})
    rows = []
    pairs = []
    for u, v in paths:
        h = 1/common_weight(u, v)
        pairs.append((h, h))
        rows.append(local(u, v, h, h)[1])
    assert effective(direct, pairs) == max(
        prod(1/q[b] for q, b in zip(pairs, bits, strict=True))
        for bits in product(range(2), repeat=n) if (sum(bits)+direct) % 2)
    for s, value in enumerate(target):
        def entry(k):
            return prod(row[k][s >> (2*j) & 3] for j, row in enumerate(rows))
        e = s >> f & 3
        i = s >> (2*n)
        if e:
            assert lo[i] == hi[i] and value == lo[i]*entry(1+e)
        else:
            m, c = (lo[i]+hi[i])/4, (hi[i]-lo[i])/2
            assert value == 2*m*entry(0)-(-1)**direct*c*entry(1)
    return len(target)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    print('Local subgroups', necessity())
    grid = sorted({F(j, i) for i in range(2, 13) for j in range(1, i)})
    total = cases = 0
    for u, v in product(grid, repeat=2):
        if u+v+u*v >= 1:
            continue
        h = 1/common_weight(u, v)
        assert h > 1
        hi, end = bounds(u, v)
        assert hi >= h and end >= h and end >= 2
        for h1 in (F(1), h, (end+1)/2, end):
            h0 = bounds(u, v, h1)[0]
            if h1 == h:
                assert h0 == h
            total += local(u, v, h0, h1)[0]
            cases += 1
    print('Local cases and contributions', cases, total)
    options = [(F(1, 3), F(1, 4)), (F(1, 8), F(2, 3)), (F(2, 5), F(2, 5))]
    print('Mixed entries', sum(combined(p, e, ext) for p in combinations(options, 2)
                               for e in (0, 1) for ext in ((), (options[0],))))
    count = total = 0
    for n in range(1, 5):
        for data in product(options+[(F(1, 3),)*2], repeat=n):
            if n == 4 and data[0] != data[1]:
                continue
            d = joint_weight(data)
            assert 0 < d < 1
            if n >= 2 and all(u == v for u, v in data):
                assert d < prod(common_weight(u, v) for u, v in data)
            total += reconstruct(data, 1/d, 1, joint_terms(data))[0]
            count += 1
    print('Bundles and contributions', count, total)
    z = F(1, 3)
    assert joint_weight([(z, z)]*2) == F(145, 876) < common_weight(z, z)**2 == F(169, 900)
    z = F(2, 5)
    joint = joint_weight([(z, z)]*2)
    fixed = common_weight(z, z)**2
    adaptive = 1/bounds(z, z)[0]**2
    assert joint == F(1241, 188945) and fixed == F(169, 21025) and adaptive == F(1225, 185761)
    for d, rank in ((joint, 73), (fixed, 59), (adaptive, 72)):
        assert rank*d < F(4812, 10000) < F(4813, 10000) < (rank+1)*d
