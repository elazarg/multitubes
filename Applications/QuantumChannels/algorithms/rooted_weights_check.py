"""Check the leading terms of all boosted deletions using integer polynomials."""

from fractions import Fraction as F

from attenuated_paths_check import subsets
from squarefree import _bits, _tables
from squarefree_check import blocks
from squarefree_obstruction_check import example


def multiply(a, b, k):
    result = [0]*(k+1)
    for i, v in enumerate(a):
        for j, w in enumerate(b[:k+1-i]):
            result[i+j] += v*w
    return result


def check(g, root):
    # Vertices use one-hot bits throughout.
    _, h, _ = _tables(g)
    full = len(h)-1
    u = full ^ root
    neighbours = dict(zip(_bits(full), g))
    distance = {root: 0}
    ways = {root: 1}
    todo = [root]
    c = {}
    for i in todo:
        for j in _bits(neighbours[i]):
            if j not in distance:
                distance[j] = distance[i]+1
                ways[j] = 0
                todo.append(j)
            if distance[j] == distance[i]+1:
                ways[j] += ways[i]
                c[i | j] = (i+2*j+3*root) % 5

    def polynomial(mask, flip, removed, k):
        total = [0]*(k+1)
        for s in subsets(mask):
            d = s.bit_count()
            if d > k:
                continue
            v = h[s]*(-1)**((flip & s).bit_count())
            term = [0]*d+[v]
            for i in _bits(s):
                for j in _bits(neighbours[i] & removed):
                    term = multiply(term, [1, 2*c[i | j]], k)
            for j, a in enumerate(term):
                total[j] += a
        return total

    count = 0
    for t in subsets(u):
        if not t:
            continue
        k = min(distance[j] for j in _bits(t))
        f = neighbours[root]
        lhs = multiply(polynomial(u, f, 0, k), polynomial(u ^ t, 0, t, k), k)
        rhs = multiply(polynomial(u, 0, 0, k), polynomial(u ^ t, f, t, k), k)
        for i in _bits(t & f):
            rhs = multiply(rhs, [1, 2*c[root | i]], k)
        expected = sum(ways[j]-sum(ways[i]*c[i | j] for i in _bits(neighbours[j])
                                   if distance[i] == k-1)
                       for j in _bits(t) if distance[j] == k)
        assert lhs[:k] == rhs[:k] and lhs[k]-rhs[k] == (1 << k)*expected
        count += 1
    return count


def obstruction():
    g, left, _ = example(1)
    _, h, _ = _tables(g)
    full = len(h)-1
    u = full ^ 1
    t = F(1, 256)

    def poly(mask, flip):
        return sum(h[s]*(-1)**((s & flip).bit_count())*t**s.bit_count() for s in subsets(mask))

    x = poly(u, 0)/poly(u, g[0])

    def z(mask):
        return poly(mask & u, 0) - (x*poly(mask & u, g[0]) if mask & 1 else 0)

    assert z(full) == 0 and min(z(s) for s in range(full)) > 0
    lower = []
    for i in _bits(left):
        for j in _bits(g[i.bit_length()-1]):
            lower.append(1-min(z(full ^ i), z(full ^ j))/z(full ^ i ^ j))
    assert min(lower) > F(97, 100) and 4*F(97, 100)**6 > 3
    print('Smallest forced edge weight', min(lower))


if __name__ == '__main__':
    total = sum(check(g, 1 << i) for n in range(4, 8) for g in blocks(n) for i in range(n))
    print('Boosted deletion expansions', total)
    obstruction()
