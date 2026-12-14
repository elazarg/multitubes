"""Rational tests of the two logarithm comparisons and the product mixture."""

from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from colour_overlap import Overlap, bits
from graph_ppt import ppt


def log_table(poly):
    """Ordinary coefficients of -log(poly) through exponent two at each site."""
    n = len(poly).bit_length() - 1
    a = {(0,) * n: F(0)}
    for m in product(range(3), repeat=n):
        if not any(m):
            continue
        i = next(j for j in range(n) if m[j])
        mask = support = sum(1 << j for j in range(n) if m[j])
        v = -m[i] * poly[mask] if max(m) == 1 else F(0)
        while mask:
            k = tuple(x - ((mask >> j) & 1) for j, x in enumerate(m))
            v -= k[i] * a[k] * poly[mask]
            mask = (mask - 1) & support
        a[m] = v / m[i]
    return a


def logs(g):
    p, h, w = [log_table(poly) for poly in (g.ppt, g.hard, g.prep)]
    tests = 0
    for m in p:
        for r, k in enumerate(m):
            if not k:
                continue
            lo = prod((1 - q*q) ** (a - (i == r)) for i, (q, a) in enumerate(zip(g.loss, m)))
            hi = prod((1 + q) ** (a - (i == r)) for i, (q, a) in enumerate(zip(g.loss, m)))
            assert p[m] >= h[m] * lo >= 0 and 0 <= w[m] <= h[m] * hi
            tests += 1
    return tests


def verify(g, left, mass):
    """Expand all compatible component choices back into the original left monomials."""
    assert min(mass) >= 0 and sum(mass) == 1
    table = [F(0)] * len(mass)
    for s, p in enumerate(mass):
        terms = {0: p}
        for c in g.parts[s]:
            cost = abs(g.prep[c]) * prod(g.scale[i.bit_length()-1] for i in bits(c))
            terms.update({u | c: a / cost for u, a in terms.items()})
        for u, a in terms.items():
            table[u] += a
    for s, a in enumerate(table):
        assert a == prod(left[i.bit_length()-1] for i in bits(s))
    return len(table)


def boundary(g):
    """Increase the first activity to the first zero, keeping all others small."""
    n = len(g.scale)
    lam = [F(1, 2*n)] * n
    a = g.values(g.ppt, [0] + lam[1:])
    b = g.values(g.ppt, [1] + lam[1:])
    lam[0] = min(x/(x-y) for x, y in zip(a, b) if x > y)
    assert min(g.values(g.ppt, lam)) == 0
    assert min(g.values(g.hard, [x*(1-q*q) for x, q in zip(lam, g.loss)])) >= 0
    left = [x/r for x, r in zip(lam, g.scale)]
    mass = g.prepare(left, attenuate=True)
    return verify(g, [x*(1-q) for x, q in zip(left, g.loss)], mass)


def main():
    rng = Random(527)
    nlog = ntables = passed = 0
    for d in product(range(8), repeat=3):
        right = list(zip(d, (F(1, 5), F(1, 2), F(3, 4))))
        g = Overlap(3, right)
        nlog += logs(g)
        ntables += boundary(g)
        edges = [(i, 3+j) for i in range(3) for j in range(3) if d[j] >> i & 1]
        for _ in range(4):
            left = [F(rng.randrange(1, 11), 10)/r for r in g.scale]
            lam = [x*r for x, r in zip(left, g.scale)]
            ok = min(g.values(g.ppt, lam)) >= 0
            assert ok == ppt(left + [t for _, t in right], edges)
            if ok:
                passed += 1
                m = g.prepare(left, attenuate=True)
                ntables += verify(g, [x*(1-q) for x, q in zip(left, g.loss)], m)
            if (m := g.prepare(left)) is not None:
                assert ok
                ntables += verify(g, left, m)
    # Larger families include the binary dot-product graph and the cube of dimension four.
    families = [(7, [sum(1 << (i-1) for i in range(1, 8) if (i & j).bit_count() % 2)
                     for j in range(1, 8)]),
                (8, [sum(1 << i for i in range(8) if (i ^ j).bit_count() <= 1)
                     for j in range(8)])]
    families += [(6, [rng.randrange(1, 64) for _ in range(9)]) for _ in range(48)]
    for n, masks in families:
        g = Overlap(n, [(d, F(rng.randrange(1, 9), 9)) for d in masks])
        ntables += boundary(g)
    print(nlog, "rooted log comparisons,", passed, "PPT passes in 2048 tests,",
          ntables, "mixture coefficients,", 512 + len(families), "boundary cases")


if __name__ == "__main__":
    main()
