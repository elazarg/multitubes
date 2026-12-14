"""Exact checks for restoring all copies of a merged neighbourhood."""

from fractions import Fraction as Q
from itertools import product
from math import prod

from independent_split_check import graph, moments, signed
from squarefree import _tables


def within(value, k):
    """Compare with 2(1+sqrt(1-k)) without rounding."""
    return value <= 2 or (value/2-1)**2 <= 1-k


def check_cost(a, b, r, t):
    assert a >= 1 and b >= 1 and max(a/b, b/a) <= r <= a*b and 0 < t*r < 1
    ap, bp, rp = ((d-t*e)/(1-t*r) for d, e in [(a, b), (b, a), (r, Q(1))])
    k = rp/(ap*bp)
    assert 0 < k <= 1
    p = 1/rp
    u, v = t*r, p*r
    assert 1+p*t == u+v and 0 < u < 1 and 0 < v <= 1
    theta = 1+max(0, u*(2*v-1))
    eta = a*b*rp/(ap*bp*r*(1-u))
    assert eta == (1-t/r)/((1-t*a/b)*(1-t*b/a))
    assert eta == (1+t*ap/bp)*(1+t*bp/ap)/((1-t*t)*(1+t/rp))
    full = min(rp/ap, rp/bp)
    if within(full, k):
        return 0
    assert t <= Q(1, 12) and r >= 3
    assert (theta-1)**2 <= Q(4, 9)*(1-k)
    assert within(2*theta*eta, k)
    return 1+int(not within(2*(1+u)*eta, k))


def word(r, t):
    """Compare each row as a linear form in P_X, B_X and E."""
    p = (1-t*r)/(r-t)
    u, v = t*r, p*r
    theta = 1+max(0, u*(2*v-1))
    assert min(v, 1-u, 1-v) >= 0
    for px, bx, e in [(1, 0, 0), (0, 1, 0), (0, 0, 1)]:
        for sigma, eps in product((-1, 1), repeat=2):
            d = sigma*t
            target = (1+p*t)*px-(p*t-eps*p*d)*e+r*(d+eps*p)*bx
            common = u*(1-v)*(px+sigma*bx)
            if sigma == eps:
                assert (u+v)*(px+sigma*bx) == target
                assert u+v >= u*(1-v)
            else:
                assert common+v*(1-u)*(px-sigma*bx)+2*p*t*(r*r*px-e) == target
            target = (1+p*t)*px-(p*t+t*t)*e+eps*r*p*(1-t*t)*bx
            assert target == v*(1-t*t)*(px+eps*bx)+(p*t+t*t)*(r*r*px-e)
    # Extreme rays of P_X >= +/- B_X, r^2 P_X >= E >= P_X+P_Y.
    for bx, py, pz, sigma in product((-1, 1), (0, r*r-1), (0, r*r-1), (-1, 1)):
        if py+pz > r*r-1:
            continue
        full = 1+(1-u)*py+sigma*u*bx
        reduced = full-u*(1-v)*(1+sigma*bx)
        assert 0 <= reduced <= theta*(1+py)
        assert 0 <= 1+(1-u)*py-t*t*(1+py+pz) <= 1+py


def copies(levels):
    """Check the triangle and reconstruct the actual even and odd signals."""
    vals = moments(levels)
    z = sum(vals)
    w = sum((-1)**i.bit_count()*v for i, v in enumerate(vals))
    b0 = (z+w)/2
    t = (z-w)/(z+w)
    r = (1+1/t)/2
    word(r, t)
    for mask in range(len(vals)):
        left = prod(1+(-1)**(mask >> j & 1)*s for j, s in enumerate(levels))
        right = prod(1-(-1)**(mask >> j & 1)*s for j, s in enumerate(levels))
        a, d = (left+right)/(2*b0), (left-right)/(2*b0)
        last = (1-a)/(t*t)
        pos, neg = (1-last+d/t)/2, (1-last-d/t)/2
        assert min(last, pos, neg) >= 0 and last+pos+neg == 1
        assert pos+neg+last*(1-t*t) == a and t*(pos-neg) == d
    return len(vals)


def restore():
    count = 0
    levels = [Q(1, 40), Q(1, 35)]
    base = [Q(1, j) for j in range(9, 14)]
    vals = moments(base)
    ext = moments(base+levels)
    b0 = 1+prod(levels)
    t = sum(levels)/b0
    for edges in range(64):
        h = graph(3, edges)
        sign = _tables(h)[1]
        ratios = [signed(sign, vals, m)/signed(sign, vals) for m in range(8)]
        for n in range(1, 8):
            adj = tuple(m | (96 if n >> i & 1 else 0) for i, m in enumerate(h))+(n, n)
            big = _tables(adj)[1]
            z = signed(big, ext)
            assert z == b0*(1-t*ratios[n])*signed(sign, vals)
            actual = [signed(big, ext, m)/z for m in range(8)]
            for a in range(8):
                b = a ^ n
                assert actual[a] == (ratios[a]-t*ratios[b])/(1-t*ratios[n])
                count += 1
    return count


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    counts = [0]*3
    for a, b, h, u in product(range(1, 13), range(1, 13), range(6), range(1, 20)):
        low = max(Q(a, b), Q(b, a))
        r = low+(a*b-low)*Q(h, 5)
        t = Q(u, 20)/r
        counts[check_cost(Q(a), Q(b), r, t)] += 1
        if a == b:
            word(r, t)
    words = sum(copies([Q(i+j, 3*n+12) for j in range(n)])
                for n in range(1, 10) for i in range(1, 4))
    assert min(counts) > 0
    print(restore(), 'ratios,', words, 'words, cost branches', counts)
