"""Check direct preparations, a separating coordinate and the grouping bounds."""

from fractions import Fraction as F
from itertools import combinations, product
from math import prod

from attenuated_paths_check import components, graph, subsets, verified
from rooted_weights_check import obstruction
from squarefree import _bits, _tables
from squarefree_obstruction_check import example
from weighted_simplex_check import edges, triangle


def columns(g):
    """Enumerate the triangular generators, admitting every legal cut."""
    odd, sign, _ = _tables(g)
    for t in range(1 << len(g)):
        parts = []
        for a in components(g, t):
            if sign[a] < 0:
                parts.append([{0: 1, a: 1}])
            else:
                parts.append([{0: 1, a: 1, x: -sign[x], a ^ x: -sign[a ^ x]}
                              for x in subsets(a) if 0 < x < (a ^ x)
                              and not odd[x] & (a ^ x) and not odd[a ^ x] & x])
                assert parts[-1]
        for factors in product(*parts):
            col = {0: 1}
            for factor in factors:
                col = {i | j: a*b for i, a in col.items() for j, b in factor.items()}
            verified(col, g)
            yield t, col


def separate():
    g, s, (a, b, c, d, e) = example(1)
    w = {s: 1, s | a | b: 1, s | c | d: 1}
    w.update({s | x | y | e: -1 for x in (a, b) for y in (c, d)})
    count = 0
    for t, col in columns(g):
        assert sum(v*col.get(i, 0) for i, v in w.items()) == int(t == s)
        assert col.get(255, 0) == int(t == 255)
        count += 1
    print('Triangular columns tested', count)
    basis = triangle(g, dict.fromkeys(edges(g), 1))
    assert min(a for (t, _), a in basis.items() if t != 255) == 0
    assert min(basis[255, j]+basis[s, j] for j in range(256) if j & ~s == 0) == 0
    assert min(basis[255, j] for j in range(256) if j & ~s) >= 0
    obstruction()


def ring(h, k):
    """Two partitions into shifted triples of copies, one per vertex type."""
    assert k >= 6 and not k % 3
    n = len(h)
    links = [(i+n*a, j+n*a) for i, j in edges(h) for a in range(k)]
    vertex = k*n
    for v in range(n):
        for a in range(v % 2, k, 3):
            links.extend((v+n*((a+j) % k), vertex) for j in range(3))
            vertex += 1
    return graph(vertex, links)


def connectivity():
    count = 0
    for k in (6, 9, 12):
        g = ring(example(1)[0], k)
        n = len(g)
        assert n == 32*k//3
        assert min(row.bit_count() for row in g) == 3
        assert max(row.bit_count() for row in g) == 5
        for i, j in combinations(range(n), 2):
            keep = (1 << n)-1-(1 << i)-(1 << j)
            assert list(components(g, keep)) == [keep]
            count += 1
    print('Double deletions', count)


def margins(g, root, u):
    """Check the order estimate for every boundary and rooted selection."""
    _, h, _ = _tables(g)
    full = len(h)-1
    off = full ^ root
    dist = {root: 0}
    queue = [root]
    for i in queue:
        for j in _bits(g[i.bit_length()-1]):
            if j not in dist:
                dist[j] = dist[i]+1
                queue.append(j)

    def sign_poly(mask, flip):
        return sum(h[s]*(-1)**((s & flip).bit_count())*u**s.bit_count() for s in subsets(mask))

    def boundary(mask):
        return sum(i for i in _bits(full ^ mask) if g[i.bit_length()-1] & mask)

    x = sign_poly(off, 0)/sign_poly(off, boundary(root))
    assert 0 < x < 1
    z = [sign_poly(m & off, 0)-(x*sign_poly(m & off, boundary(root)) if m & root else 0)
         for m in range(full+1)]
    assert not z[full] and min(z[:full]) > 0
    d = [min(dist[i] for i in _bits(mask)) for mask in range(1, full+1)]
    count = 0
    for b in range(1, full+1):
        for a in range(1, full+1):
            if not all(part & b for part in components(g, a)):
                continue
            order = (a & off).bit_count()+d[(b | a | boundary(a))-1]-d[b-1]
            assert order >= 0
            if not order:
                assert (a & b).bit_count() == 1
            count += 1
    return count


def threshold():
    # Two or three edge cores. Each has two distinct ports.
    # Set the first connector at half its single-site budget, solve the
    # all-minus equation exactly for the other, then invert all columns.
    for k in (2, 3, 4):
        n = 2*k+2
        g = graph(n, [(2*i, 2*i+1) for i in range(k)]
                  + [(n-2+j, 2*i+j) for i in range(k) for j in (0, 1)])
        _, h, _ = _tables(g)
        u = F(1, 64)
        r = (1-u)/(1+u)-F(1, 4096)
        gap = 1-r-u-r*u
        x = (gap/(1+r-u+r*u))**k/2
        t = [r, u]*k+[x, 1]
        v = [prod(t[i.bit_length()-1] for i in _bits(s)) for s in range(1 << n)]
        half = len(v)//2
        z = lambda a: sum(h[i]*v[i] for i in range(a, a+half))
        y = -z(0)/z(half)
        assert 0 < y < 1
        v[half:] = [a*y for a in v[half:]]
        assert z(0)+z(half) == 0
        assert 0 < y*(1-r+u+r*u)**k/gap**k-F(1, 2) < F(1, 100)
        cols = dict(columns(g))
        for s in reversed(range(len(v))):
            a = v[s]
            assert a > 0 if s else a == 0
            for j, b in cols[s].items():
                v[j] -= a*b
        assert not any(v)
        print('Exact connected threshold, sites', n, 'coordinates', 1 << n)


def two_triangles():
    """Full physical triangular elimination on two linked eight-site copies."""
    core = example(1)[0]
    _, h, _ = _tables(core)
    g = graph(18, [(i+a, j+a) for a in (0, 8) for i, j in edges(core)]
              + [(v+a, 16+v) for a in (0, 8) for v in (0, 1)])
    u = F(1, 256)

    def signed(t, flip):
        return sum(v*(-1)**((s & flip).bit_count())*u**((s >> 1).bit_count())
                   * (t if s & 1 else 1) for s, v in enumerate(h))

    root = (1-F(1, 2**48))*signed(0, 0)/(signed(0, 0)-signed(1, 0))
    gap, a, b, c = [signed(root, m) for m in range(4)]
    x = gap**2/(2*a**2)
    y = (gap**2-x*a**2)/(b**2-x*c**2)
    assert 0 < x < 1 and 0 < y < 1
    v = [1]
    for t in ([root]+[u]*7)*2+[x, y]:
        v = [z*t.denominator for z in v]+[z*t.numerator for z in v]
    odd, sign = [0], [1]
    for row in g:
        odd.extend([i ^ row for i in odd])
        bit = len(sign)
        sign.extend([a if odd[i] & bit else -a for i, a in enumerate(sign)])
    assert sum(a*b for a, b in zip(v, sign)) == 0
    splits = {}
    for s in range(len(v)-1, 0, -1):
        value = v[s]
        assert value > 0, s
        out = [(0, 1)]
        for part in components(g, s):
            if sign[part] < 0:
                out += [(i | part, w) for i, w in out]
            else:
                if part not in splits:
                    splits[part] = next(t for t in subsets(part) if t and t != part
                                        and not odd[t] & (part ^ t) and not odd[part ^ t] & t)
                j = splits[part]
                l = part ^ j
                out += [(i | k, w*c) for k, c in ((j, -sign[j]), (l, -sign[l]), (part, 1))
                        for i, w in out]
        for i, w in out:
            assert not (odd[i] & (s ^ i) or odd[s ^ i] & i)
            v[i] -= value*w
    assert not any(v)
    print('Two linked eight-site cores, coordinates', len(v))


def inversion():
    # Use a different negative ratio on each copy and a test array with
    # strictly positive entries on the transformed side.
    for k in range(1, 9):
        ratios = [i+1 for i in range(k)]
        q = [prod(ratios[i.bit_length()-1] for i in _bits(s)) for s in range(1 << k)]
        y = [s+1 for s in range(1 << k)]
        x = [sum(q[s ^ t]*y[t] for t in subsets(s)) for s in range(1 << k)]
        assert all(sum((-1)**((s ^ t).bit_count())*q[s ^ t]*x[t] for t in subsets(s)) == y[s]
                   for s in range(1 << k))
    print('Tensor inversion through eight copies')


if __name__ == '__main__':
    separate()
    connectivity()
    print('Orders of rooted terms', margins(example(1)[0], 1, F(1, 256)))
    threshold()
    two_triangles()
    inversion()
