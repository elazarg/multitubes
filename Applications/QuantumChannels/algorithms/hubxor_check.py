"""Exact local rotations and mask comparisons for hub cancellations."""

from fractions import Fraction as F
from itertools import product
from math import prod


def rotations():
    count = 0
    for a, b, c, d in product(range(-2, 3), repeat=4):
        x, y = complex(a, b), complex(c, d)
        p, q = (x*x.conjugate()).real, (y*y.conjugate()).real
        z = x*y.conjugate()
        h = (p, 0, 0, -q)
        r = (p, 1j*z, -1j*z.conjugate(), q)
        s = (p, -1j*z, 1j*z.conjugate(), q)
        assert r[0]*r[3] == r[1]*r[2] and s[0]*s[3] == s[1]*s[2]
        assert tuple(u+0.5j*(v-w) for u, v, w in zip(h, r, s)) == (
            p, -z, z.conjugate(), -q)
        count += 1
    return count


def ratios(edges, kept):
    def coeff(x):
        parity = x.bit_count()+sum(x & e == e for e in edges)
        return (-1)**parity * prod(23+i for i in range(4) if not (1 << i) & x)

    terms = [(x, coeff(x)) for x in range(16) if x & kept == x]
    z = [sum(v*(-1)**((x & mask).bit_count()) for x, v in terms)
         for mask in range(16)]
    assert min(z) > 0
    return [F(v, z[0]) for v in z]


def masks():
    count = 0
    for bits in product(range(2), repeat=4):
        edges = [e for e, taken in zip((5, 9, 6, 10), bits) if taken]
        tab = [ratios(edges, kept) for kept in range(16)]
        h = tab[15]
        for a, b, c in product((0, 1, 2, 3, 4, 8, 12), repeat=3):
            t = a ^ b ^ c
            r = tab[15 ^ t]
            val = h[a]*h[b]*h[c]
            g = r[a]*r[b]*r[c]
            assert h[t]*g <= val
            # Every mask lies in the span of the other two.
            if a == b == c or t == 0:
                assert h[t]**3*g <= val
            # Four contacts a,b,a+b,a+b have total mask a+b.
            s = tab[15 ^ (a ^ b)]
            assert h[a ^ b]**3*s[a]*s[b]*s[a ^ b]**2 <= (
                h[a]*h[b]*h[a ^ b]**2)
            for j in range(8):
                u = (a if j & 1 else 0) ^ (b if j & 2 else 0) ^ (c if j & 4 else 0)
                # A complementary pair is balanced on the three hubs.
                assert r[u]*r[t ^ u] <= g
                if t == 0:
                    assert h[u]**2 <= val
                count += 1
    return count


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    print(rotations(), 'local rotations')
    print(masks(), 'mask comparisons')
