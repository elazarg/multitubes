"""Reconstruct forest charges and the unmarked twin lift by direct division."""

from collections import Counter
from fractions import Fraction
from functools import cache

from mixed_incidence import both, parity
from parity_cost import Forest, Unmarked, even
from squarefree import _bits, _subsets, _tables
from twin_filter_check import data


def expand(terms, odd, marks):
    out = Counter()
    for p, w in terms.items():
        assert w > 0 and isinstance(w, (int, Fraction))
        span = {0: 1}
        for word in p:
            x = abs(word)
            assert not x & (odd[x] ^ marks)
            if x not in span:
                assert all(x & odd[y] == y & odd[x] for y in span)
                span.update({x ^ y: v if word > 0 else -v for y, v in span.items()})
            assert span[x] == (1 if word > 0 else -1)
        assert len(span) == len(p)+1
        for x, sign in span.items():
            out[x] += sign*w
    return out


def ratios(g):
    _, h, inv = _tables(g)

    @cache
    def f(v, t):
        return sum(parity(x & t)*h[x]*inv[v ^ x] for x in both(v))

    @cache
    def pair(v, t, d):
        return Fraction(sum(f(w, t)*f(v ^ w, d) for w in both(v)), 1 << v.bit_count())
    return pair


def forest(g, left, m):
    op = Forest(g, left, m)
    odd, _, inv, _ = data(g, m)
    pair = ratios(g)
    u = op.u
    terms = op.prepare(g, u, m)
    got = expand(terms, odd, m)
    for x in both(u):
        if not x & (odd[x] ^ m):
            assert got[x] == inv[u ^ x]
    count = cols = 0
    for r in _subsets(left):
        charged = Counter({p: w for p, w in terms.items() if any(parity(x & r) < 0 for x in p)})
        diagonal = expand(even(charged, r), odd, m)
        for j in both(u ^ left):
            slack = op.excess(r, j)
            got = expand(slack, odd, m)
            for x in both(u):
                if x & (odd[x] ^ m):
                    continue
                v = u ^ x
                target = sum((pair(w, j ^ r, j ^ r)-pair(w, j, j))*inv[v ^ w] for w in both(v))/2
                assert got[x]+parity(x & j)*diagonal[x] == target, (g, m, r, j, x)
            count += 1
            cols += len(slack)
    return count, cols


def twins(g, left, r, m):
    """Test the lift and every shifted difference against direct division on G and H."""
    op = Unmarked(g, left, m, r)
    u, a, b, i = op.u, 1 << len(g), 2 << len(g), op.i
    h = tuple(d | (a | b if r >> j & 1 else 0) for j, d in enumerate(g)) + (r, r)
    big = h[:-2]+(r | i, r | i, a | b)
    marks = m
    odd, _, inv, _ = data(big, marks)
    full = 2*i-1
    _, _, deleted, _ = data(h, marks)

    pair = ratios(h)
    lift = op.lift()
    total = expand(lift, odd, marks)
    charge = expand(Counter({p: w for p, w in lift.items() if any(abs(x) & i for x in p)}),
                    odd, marks)
    for x in both(full):
        if not x & (marks ^ odd[x]):
            want = inv[full ^ x] - (0 if i & x else 2*deleted[(i-1) ^ x])
            assert total[x] == want, (g, m, r, x, total[x], want)
    count = cols = 0
    for j in both(u ^ left):
        for t in (j, j | a):
            diff = op.difference(j, parity(t & a))
            lhs = expand(diff, odd, marks)
            for x in both(i-1):
                if x & (marks ^ odd[x]):
                    continue
                v = (i-1) ^ x
                target = sum(pair(z, t, t ^ a ^ b)*deleted[v ^ z] for z in both(v))
                old = sum(pair(z, j, j)*deleted[v ^ z] for z in both(v & u))
                extra = 0
                for z in both(v & u):
                    if parity(z & m) > 0:
                        continue
                    for w in both((v & u) ^ z):
                        rest = v ^ z ^ w
                        if parity(w & m) > 0:
                            continue
                        sites = sum(deleted[rest ^ bit] for bit in (a, b) if rest & bit)
                        extra += pair(z, j, j)*op.ratios(g, w, r)*sites
                    if v & a and v & b:
                        extra += pair(z, j, j)*sum(op.ell(w)*deleted[v ^ a ^ b ^ z ^ w]
                                                   for w in both((v & u) ^ z) if parity(w & m) < 0)
                assert lhs[x]+parity(x & t)*charge[x]+2*old+extra == target, (
                    g, r, m, j, t, x, lhs[x], charge[x], old, extra, target)
            count += 1
            cols += len(diff)
    return count, cols


def forests(n):
    for k in range(1, n):
        left = (1 << k)-1
        for edges in range(1 << (k*(n-k))):
            if edges.bit_count() >= n:
                continue
            cols = tuple((edges >> (j*k)) & left for j in range(n-k))
            rows = tuple(sum(1 << (k+j) for j, x in enumerate(cols) if x & bit)
                         for bit in _bits(left))
            g = rows+cols
            v = (1 << n)-1
            while v:
                leaves = sum(x for x in _bits(v) if (v & g[x.bit_length()-1]).bit_count() <= 1)
                if not leaves:
                    break
                v ^= leaves
            if not v:
                yield g, left


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    for n in range(2, 5):
        cases = [twins(g, left, r, m) for g, left in forests(n) for r in _subsets(left)
                 for m in range(1 << n) if parity(m) > 0]
        print('Twins', n, len(cases), *map(sum, zip(*cases)), flush=True)
    for n in range(2, 6):
        cases = [forest(g, left, m) for g, left in forests(n)
                 for m in range(1 << n) if parity(m) > 0]
        print(n, len(cases), *map(sum, zip(*cases)), flush=True)
