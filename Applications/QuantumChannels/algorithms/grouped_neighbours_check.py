"""Group signed neighbour shares and compare the joint operators with direct division."""

from collections import Counter
from functools import cache

from mixed_incidence import both, parity
from squarefree import _bits, _subsets, _tables
from squarefree_check import blocks


def check(g):
    full = (1 << len(g))-1
    odd, h, inv = _tables(g)

    @cache
    def rec(v, m):
        if not v:
            return 1
        return -sum(h[t]*rec(v ^ t, m & ~t) for t in _subsets(v) if not t & (odd[t] ^ m))

    @cache
    def r(v, t):
        num = sum(h[w]*parity(w & t)*inv[v ^ w] for w in both(v))
        a, b = divmod(num, 1 << v.bit_count())
        assert b == 0 and a >= 0
        return a

    @cache
    def pair(v, j, k):
        return sum(r(w, j & w)*r(v ^ w, (v ^ w) & k) for w in both(v))

    stats = [0]*5
    for x in _bits(full):
        u = full ^ x
        a = odd[x]
        b = u ^ a
        for c in _subsets(a):
            stats[0] += 1
            marks = c | (x if parity(c) < 0 else 0)
            l = u ^ c
            residual = a ^ c
            result = Counter()
            for y in both(u):
                if not y & (odd[y] ^ c):
                    result[y] += sum(r(z, z & a)*rec(u ^ y ^ z, c & ~(y | z))
                                     for z in both(u ^ y) if c & ~z)

            for t in both(c):
                # On l + i the edges from x to t are absent.
                i = t | x

                @cache
                def weight(v):
                    e = (c ^ t) | v
                    ans = sum(h[y]*rec(e ^ y, c ^ t) for y in both(v) if not y & odd[y])
                    assert ans >= 0 and (not ans or parity(t) == parity(c))
                    return ans

                @cache
                def scalar(v):
                    # In the edited graph all of i is independent.
                    val = sum(pair(v, odd[j] & v, odd[i ^ j] & v) for j in both(i))
                    z, rem = divmod(val, 1 << i.bit_count())
                    assert not rem
                    return z

                @cache
                def joint_den(y):
                    if y & i == i:
                        # Sign and degrees after deleting x--t.
                        ok = not ((odd[y] ^ t ^ (x if parity(t) < 0 else 0)) & y)
                        return parity(t)*h[y] if ok else 0
                    return h[y] if not y & i and not y & odd[y] else 0

                @cache
                def inverse(v):
                    if not v:
                        return 1
                    return -sum(joint_den(d)*inverse(v ^ d) for d in _subsets(v) if joint_den(d))

                for v in both(b):
                    raw = 0
                    for d in both(residual):
                        s = t | d
                        val = parity(s)*sum(h[s | y]*rec((a ^ s) | (v ^ y), c ^ t)
                                           for y in both(v) if not (s | y) & (odd[s | y] ^ residual))
                        raw += val
                        stats[1] += val < 0
                    z = residual | v
                    assert raw == sum(weight(y)*scalar(z ^ y) for y in both(z)) >= 0
                    stats[2] += 1

                for v in both(l):
                    w = weight(l ^ v)
                    if not w:
                        continue
                    stats[3] += 1
                    assert scalar(v) == parity(i)*sum(joint_den(i | d)*rec(v ^ d, 0)
                                                       for d in both(v))
                    diagonal = -parity(i)*inverse(v | i)
                    assert diagonal == sum(scalar(d)*rec(v ^ d, 0) for d in both(v))
                    for y in both(v):
                        if joint_den(y):
                            result[y] -= w*parity(i)*inverse((v ^ y) | i)
                        if joint_den(y | i):
                            result[y | i] += w*inverse(v ^ y)
            for z in both(full):
                goal = rec(full ^ z, marks & ~z) if not z & (odd[z] ^ marks) else 0
                assert result[z] == goal, (g, x, c, z, result[z], goal)
                stats[4] += 1
    return stats


def cycle():
    """Invert the joint denominator and compare with the closed eight-site formula."""
    full, i = 255, 37
    g = tuple((1 << ((j-1) % 8)) | (1 << ((j+1) % 8)) for j in range(8))
    odd, h, _ = _tables(g)
    den = [h[t] if t & i in (0, i) and not t & odd[t] else 0 for t in range(256)]
    inv = [1]
    for v in range(1, 256):
        inv.append(-sum(den[t]*inv[v ^ t] for t in _subsets(v)))
    got = Counter({t: inv[full ^ t] for t in both(full) if den[t]})
    expect = Counter({0: 71, 2: 36, i: 4, full: 1})
    test = Counter()
    for t in (8, 16, 64, 128):
        expect[t], expect[t | 2] = 24, 12
        test[t], test[t | 2] = 1, -1
    for t in (8 | 64, 8 | 128, 16 | 64, 16 | 128):
        expect[t], expect[t | 2] = 8, 4
        test[t], test[t | 2] = -2, 2
    assert got == expect
    assert all(not t & odd[t] for t in got)
    eig = [sum(parity(t & x)*parity(t)*c for t, c in got.items()) for x in range(256)]
    assert min(eig) == 0
    assert [x for x, e in enumerate(eig) if e == 0] == [0, 5, 33, 36]
    assert sum(test[t]*w for t, w in got.items()) == 16 and got[full] == 1
    # In Z[y]/(y^2+2y-1), 4(1-y^2) = (20+8y)y(1-y)^2.
    def reduce_poly(coeff):
        while len(coeff) > 2:
            high = coeff.pop()
            coeff[-1] -= 2*high
            coeff[-2] += high
        return coeff
    assert reduce_poly([4, 0, -4]) == reduce_poly([0, 20, -32, 4, 8])


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    cycle()
    for n in range(4, 9):
        rows = [check(g) for g in blocks(n)]
        print(n, len(rows), *map(sum, zip(*rows)), flush=True)
