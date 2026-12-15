"""Verify the sharp sign comparison using direct squarefree division."""

from collections import Counter
from fractions import Fraction
from functools import cache

from marked_joint import MarkedJoint, TwinCost
from twin_filter_check import data as tables
from mixed_incidence import both, parity
from squarefree import _bits, _subsets, _tables
from squarefree_check import blocks


def check(g, left, patterns=None):
    full = (1 << len(g))-1
    odd, h, inv = _tables(g)
    a = MarkedJoint(left)

    @cache
    def square(mask):
        f = [sum(parity(x & mask)*h[x]*inv[s ^ x] for x in both(s))
             for s in range(full+1)]
        return [Fraction(sum(f[x]*f[s ^ x] for x in both(s)), 1 << s.bit_count())
                for s in range(full+1)]

    @cache
    def column(group):
        span = {0: 1}
        for word in group:
            x = abs(word)
            if x not in span:
                assert all(x & odd[y] == y & odd[x] for y in span)
                span.update({x ^ y: (1 if word > 0 else -1)*v for y, v in span.items()})
            assert span[x] == (1 if word > 0 else -1)
        assert len(span) == len(group)+1
        return span

    stats = [0, 0, 0]
    for m in range(full+1) if patterns is None else patterns:
        if parity(m) < 0:
            continue
        ok = [not s & (odd[s] ^ m) for s in range(full+1)]
        c = [1]
        for s in range(1, full+1):
            c.append(-sum(h[t]*c[s ^ t] for t in _subsets(s) if ok[t]))
        for mask in _subsets(left):
            terms = a.sharp(g, full, m, mask)
            got = Counter()
            for p, w in terms.items():
                assert w > 0 and isinstance(w, (int, Fraction))
                for x, sign in column(p).items():
                    assert ok[x]
                    got[x] += sign*w
            f = square(mask)
            for x, allowed in enumerate(ok):
                if allowed:
                    v = full ^ x
                    target = (sum(f[t]*c[v ^ t] for t in both(v))
                              - (3 + parity(mask) + parity(mask & x))*c[v])
                    assert target == got[x], (g, m, mask, x, target, got[x])
            stats[int(parity(mask) > 0)] += 1
            stats[2] += len(terms)
    for fn in (a.prepare, a.slack, a.scalar, a.ratio, a.z, a.reciprocal, a.den, a.signed, a.odd):
        fn.cache_clear()
    return stats


def twins(g, left, r, m):
    """Test the lift and every shifted difference against direct division on G and H."""
    op = TwinCost(g, left, r, m)
    u, a, b, i = op.u, op.a, op.b, op.i
    h = tuple(d | (a | b if r >> j & 1 else 0) for j, d in enumerate(g)) + (r, r)
    big = h[:-2]+(r | i, r | i, a | b)
    marks = m | a | b
    odd, _, inv, _ = tables(big, marks)
    full = 2*i-1
    _, s, c = _tables(h)
    _, _, deleted, _ = tables(h, marks)

    def expand(terms, root):
        total = Counter()
        for p, w in terms.items():
            assert w > 0 and isinstance(w, (int, Fraction))
            assert any(abs(z) & i for z in p) == root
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
                total[x] += w*sign
        return total

    @cache
    def ratio(v, t):
        return sum(parity(z & t)*s[z]*c[v ^ z] for z in both(v))

    @cache
    def pair(v, t, d):
        return Fraction(sum(ratio(x, t)*ratio(v ^ x, d) for x in both(v)), 1 << v.bit_count())

    charge = expand(op.lift(), True)
    for x in both(full):
        if not x & (marks ^ odd[x]):
            want = inv[full ^ x] - (0 if i & x else 2*deleted[(i-1) ^ x])
            assert charge[x] == want, (g, m, r, x, charge[x], want)
    count = cols = 0
    for j in both(u ^ left):
        for t in (j, j | a):
            diff = op.excess(j, parity(t & a))
            lhs = expand(diff, False)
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
                        if parity(w & m) < 0:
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
    for fn in (op.prepare, op.slack, op.scalar, op.ratio, op.z, op.reciprocal, op.den, op.signed,
               op.odd, op.cost, op.twist, op.k):
        fn.cache_clear()
    return count, cols


def check_twins():
    for n in range(2, 5):
        cases = []
        for k in range(1, n):
            left = (1 << k)-1
            for edges in range(1 << (k*(n-k))):
                cols = tuple((edges >> (j*k)) & left for j in range(n-k))
                rows = tuple(sum(1 << (k+j) for j, x in enumerate(cols) if x & bit)
                             for bit in _bits(left))
                for r in _subsets(left):
                    for m in range(1 << n):
                        if parity(m) == 1:
                            cases.append(twins(rows+cols, left, r, m))
        print('Twins', n, len(cases), *map(sum, zip(*cases)), flush=True)


def spectra(g):
    """Use the Walsh transform to check every admissible pattern and independent mask."""
    odd, h, inv = _tables(g)
    n = len(odd)
    count = 0
    for a in range(1, n):
        if any(a & g[b.bit_length()-1] for b in _bits(a)):
            continue
        # Multiply by 2^nvertices to use integers in all coefficients.
        f = [sum(parity(x & a)*h[x]*inv[v ^ x] for x in both(v)) for v in range(n)]
        d = [sum(f[x]*f[v ^ x] for x in both(v))*(n >> v.bit_count()) for v in range(n)]
        for m in range(n):
            if parity(m) < 0:
                continue
            _, den, c, _ = tables(g, m)
            values = [0]*n
            for x, val in enumerate(den):
                if val:
                    v = (n-1) ^ x
                    values[x] = val*(sum(d[y]*c[v ^ y] for y in both(v))
                                     - n*(3+parity(a)+parity(a & x))*c[v])
            for bit in _bits(n-1):
                for x in range(n):
                    if not x & bit:
                        y = x ^ bit
                        values[x], values[y] = values[x]+values[y], values[x]-values[y]
            assert min(values) >= 0
            count += n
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
    check_twins()
    print('Eigenvalues', sum(spectra(g) for n in range(4, 8) for g in blocks(n)))
