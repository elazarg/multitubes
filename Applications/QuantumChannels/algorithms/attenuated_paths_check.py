"""Exact tests of path contraction and the cycle-space bound. No LP solver needed."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import isqrt

from attenuated_paths import branch
from squarefree import _bits, _subsets, _tables
from squarefree_check import blocks
from star_projection import component


def subsets(s):
    yield 0
    yield from _subsets(s)


def graph(n, edges):
    return tuple(sum(1 << (a ^ b ^ i) for a, b in edges if i in (a, b)) for i in range(n))


def verified(p, g):
    def odd(s):
        return sum(1 << i for i, row in enumerate(g) if (s & row).bit_count() % 2)
    assert p[0] == 1
    for x, a in p.items():
        assert 0 <= x < (1 << len(g)) and a in (-1, 1)
        for y, b in p.items():
            assert p[x ^ y] == a*b and x & odd(y) == y & odd(x)


def table(n, edges):
    # Direct multiaffine division, with edges (u,v) mapped to weights.
    w = []
    h = []
    b = []
    for s in range(1 << n):
        value = 1
        sign = (-1)**s.bit_count()
        for (i, j), q in edges.items():
            if (s >> i) & (s >> j) & 1:
                value *= q
                sign *= -1
        w.append(value)
        h.append(value*sign)
        b.append(1 if not s else -sum(h[t]*b[s ^ t] for t in _subsets(s)))
    return [v*b[~s] for s, v in enumerate(w)], (h, b)


def path_test(a, b, c, exterior):
    q, shortcut, deleted, strict = branch(a, b, c)
    path = {(0, 2): a, (0, 1): b, (1, 3): c}
    n = max(4, 1+max((max(e) for e in exterior), default=0))
    target, _ = table(n, path | exterior)
    rem = {(i-2, j-2): w for (i, j), w in exterior.items()}
    full = (1 << (n-2))-1
    acc = Counter()

    def add(p, w, data, toggle):
        assert w >= 0
        verified(p, graph(4, path | ({(2, 3): 1} if toggle else {})))
        for s, sign in p.items():
            for t, value in enumerate(data):
                if s >> 2 == t & 3:
                    acc[s | (t << 2)] += w*sign*value

    for choices, toggle in ((shortcut, True), (deleted, False)):
        data, _ = table(n-2, rem | ({(0, 1): q} if toggle else {}))
        for w, p in choices:
            add(p, w, data, toggle)
    for v in (0, 1):
        # g (resp. f) last of the two tags. Remove it, multiply the
        # quotient on the other vertices by its sign ratio on the background.
        late = 1 << (1-v)
        keep = full ^ late
        old = {e: w for e, w in rem.items() if 1-v not in e}
        _, (h, inv) = table(n-2, old)
        ratio = []
        for s in range(1 << (n-2)):
            value = h[s]
            for (i, j), w in rem.items():
                if i == 1-v and s >> j & 1:
                    value *= -w
            ratio.append(value)
        data = [0]*(full+1)
        for t in subsets(keep):
            z = 0
            for j in subsets((keep ^ t) & ~3):
                x = sum(ratio[d]*inv[j ^ d] for d in subsets(j))
                assert x >= 0
                z += x*inv[keep ^ t ^ j]
            data[t] = z * abs(h[t])
        for w, p, r in strict:
            assert {s: x for s, x in p.items() if s < 4} == {
                s: x for s, x in r.items() if s < 4}
            add((p, r)[v], w, data, False)
    assert all(acc[s] == z for s, z in enumerate(target))


def components(g, mask):
    while mask:
        part = component(g, mask)
        yield part
        mask ^= part


def core(g, m, error):
    # Scale a coefficient on A by m^e(A) for common attenuation 1/m.
    _, h, _ = _tables(g)
    full = len(h)-1
    e = [sum((row & s).bit_count() for i, row in enumerate(g) if s >> i & 1)//2
         for s in range(full+1)]
    powers = [m**k for k in range(e[full]+1)]
    inv = []
    cols = []
    for s in range(full+1):
        inv.append(1 if not s else -sum(h[d]*inv[s ^ d]*powers[e[s]-e[d]-e[s ^ d]]
                                          for d in _subsets(s)))
        p = {0: 1}
        for part in components(g, s):
            if h[part] < 0:
                factors = [part]
            else:
                x = next(x for x in _subsets(part) if x != part and all(
                    (r & (part ^ x if x >> i & 1 else x)).bit_count() % 2 == 0
                    for i, r in enumerate(g) if part >> i & 1))
                factors = [x, part ^ x]
            for x in factors:
                p.update({a | x: -h[x]*b for a, b in p.items()})
        verified(p, g)
        cols.append(p)
    out = [inv[full ^ s]*powers[e[full]-e[s]-e[full ^ s]] for s in range(full+1)]
    for s in range(full, -1, -1):
        val = out[s]
        assert val >= 0 and cols[s][s] == 1
        if s:
            # Compare to the contribution from supports disjoint from the
            # neighbours of s, using a rational cycle bound.
            u = full ^ s
            remote = sum(i for i in _bits(u) if not g[i.bit_length()-1] & s)
            base = sum(h[j]*inv[u ^ j]*powers[e[full]-e[s]-e[j]-e[u ^ j]]
                       for j in subsets(remote))
            assert base > 0 and abs(val-base) <= base*error
        else:
            assert not val
        for a, b in cols[s].items():
            out[a] -= val*b
    assert not any(out)


def check_core(g, m=None):
    n = len(g)
    edges = [(1 << i) | j for i, row in enumerate(g) for j in _bits(row) if j > 1 << i]
    rank = len(edges)-n+1
    m = m or isqrt(9*rank-1)+1
    basis = {}
    cycles = [0]
    for i, e in enumerate(edges):
        x = 1 << i
        while e:
            v = e & -e
            if v not in basis:
                basis[v] = e, x
                break
            f, y = basis[v]
            e ^= f
            x ^= y
        if not e:
            cycles += [c ^ x for c in cycles]
    assert len(cycles) == (1 << rank)
    bound = sum(Fraction(1, (m*m-1)**(c.bit_count()//2)) for c in cycles[1:])
    error = bound * Fraction(m*m+1, m*m-1)**rank
    assert error < 1
    core(g, m, error)
    return error


if __name__ == '__main__':
    total = 0
    for a, b, c in product((0, Fraction(1, 3), Fraction(2, 3), 1), repeat=3):
        for ext in ({}, {(2, 4): 1, (3, 5): 1, (4, 5): Fraction(1, 2)},
                    {(2, 4): 1, (3, 5): 1, (4, 5): 1, (2, 6): Fraction(2, 5),
                     (5, 6): 1, (3, 7): 1, (6, 7): 1}):
            path_test(a, b, c, ext)
            total += 1
    print('Path contractions', total, flush=True)
    count = 0
    for n in range(4, 10):
        for g in blocks(n):
            check_core(g)
            count += 1
        print('Blocks through', n, count, flush=True)
    heawood = graph(14, [(i, 7+(i+j) % 7) for i in range(7) for j in (0, 1, 3)])
    assert count == 203
    error = check_core(heawood, 4)
    assert error < Fraction(1, 40)
    print('Heawood graph at weight 1/4, error bound', error)
