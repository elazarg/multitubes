"""Exact tests of the saving when private contacts become copies after merging."""

from fractions import Fraction as Q
from itertools import product
from math import prod

from independent_split_check import graph, moments, signed
from squarefree import _tables


def words(levels):
    """Check every X word and each linear coefficient in the differentiated reserve."""
    p, *others = levels
    plus = prod(1+x for x in others)
    minus = prod(1-x for x in others)
    u = Q(plus-minus, plus+minus)
    t = (p+u)/(1+p*u)
    even = ((1+p)*plus+(1-p)*minus)/2
    assert 1-1/even <= u*t
    for signs in product((-1, 1), repeat=len(levels)):
        v = [x*y for x, y in zip(levels, signs)]
        a = (prod(1+x for x in v)+prod(1-x for x in v))/(2*even)
        e = (1-a)/t
        assert 0 <= e <= 2*u/(1+u)
        for r in [Q(1), (1+1/t)/2]:
            g = 1/(1-t*r)
            # The coefficient of z_f in R is an arbitrary positive scalar.
            dr = Q(5, 3)
            dg = t*dr*g*g
            for P, A, F in [(1, 0, 0), (0, 1, 0), (0, 0, 1)]:
                direct = dg*(P-t*A)
                free = dg*(P-F+t*(r*F-A))
                correction = t*g*dr*F
                assert direct == free+correction
                assert t*dg*(P-e*A) == e*(free+correction)+t*dg*(1-e/t)*P
    return 2**len(levels)


def multiplier():
    """Compare the constant and slope with the product formula on each copy selection."""
    count = 0
    for k in range(1, 8):
        vals = moments([Q(i, 10) for i in range(1, k+1)])
        even = sum(v for i, v in enumerate(vals) if i.bit_count()%2 == 0)
        t = sum(vals)/even-1
        r = (1+1/t)/2
        g = 1/(1-t*r)
        for i, v in enumerate(vals):
            w = Q(v, even)
            # Coefficients on A and D in the X selection, with the Z string on D.
            odd = i.bit_count()%2
            const = (int(i == 0), 0 if odd else w)
            slope = (w if i else t*r+w-1, w if odd else w*t*r)
            for c, m in zip(const, slope, strict=True):
                assert c+g*m == g*w, (k, i, t, r, g, w, c, m)
                assert t*g*g*m == t*g*(g*w-c)
                count += 1
    return count


def comparisons():
    count = 0
    for edges, links in product(range(16), range(4)):
        # Two terminals, two old contacts and three copies with the same links.
        h = graph(2, edges)
        b = graph(5, edges+links*(16+64+256))
        old = moments([Q(1, k) for k in (11, 12, 13, 14)])
        copies = [Q(1, 10), Q(1, 15), Q(1, 16)]
        new = moments([Q(1, 11), Q(1, 12), *copies, Q(1, 13), Q(1, 14)])
        sh, sb = _tables(h)[1], _tables(b)[1]
        zh, zb = signed(sh, old), signed(sb, new)
        even = sum(v for i, v in enumerate(moments(copies)) if i.bit_count()%2 == 0)
        t = sum(moments(copies))/even-1
        _, l, m = copies
        u = (l+m)/(1+l*m)
        r = signed(sh, old, links << 2)/zh
        assert zb == zh*even*(1-t*r) > 0
        for j, d in product(range(4), repeat=2):
            if j & d:
                continue
            alpha, beta, s, c = [signed(sh, old, mask)/zh for mask in
                                 (j, j+d, d, d+(links << 2))]
            ap, bp, sp = [signed(sb, new, mask)/zb for mask in
                          (j+4, j+d+24, d+28)]
            assert sp == (s+t*c)/(1-t*r)
            assert 1 <= s <= beta and c <= s*r
            assert bp/beta >= (1+u)/(1-u)
            assert ap*bp*s >= alpha*beta*sp
            sy = signed(sb, new, d)/zb
            k = sp/(ap*bp)
            delta = 2*u/(1+u)
            assert min(sp/bp, sy/bp+(1+delta+u*t*(r-1))*alpha*(sp-s)/(ap*bp)) <= 4-2*k
            m = 1+copies[0]*u
            assert sy == (s-t*c)/(1-t*r)
            assert signed(sb, new, 4)/zb == (1-copies[0]*u+(copies[0]-u)*r)/(m*(1-t*r))
            assert signed(sb, new, d+24)/zb == (s*(1-copies[0]*u)-(copies[0]-u)*c)/(m*(1-t*r))
            count += 1
    return count


def scalar():
    counts = [0, 0, 0]
    for i, j, k, l in product(range(1, 12), range(12), range(10), range(11)):
        p, u = Q(i, 12), Q(j, 12)
        m = 1+p*u
        r = 1+Q(k, 10)*(m/(p+u)-1)
        y = 1/r+Q(l, 10)*(r-1/r)
        n = m-(p+u)*r
        a, d = 1-p*u+(p-u)*r, 1-p*u-(p-u)*y
        assert min(a, d, n) > 0
        cap = (m+(p+u)*y)/d
        gap = 1-cap*n/a
        assert gap*a*d == 2*p*(1+u*u)*(r-y)+4*p*u*(r*y-1) >= 0
        loss = (m-(p+u)*y)/d-(1-u)/(1+u)
        assert loss*d == 2*u*(1+p)*(1-y)/(1+u)
        if cap <= 2:
            counts[0] += 1
        else:
            assert loss+u*(p+u)/m*(r-1) <= 2*gap
            counts[1+int(loss > 0)] += 1
    return counts


if __name__ == "__main__":
    n = sum(words([Q(i, 10) for i in seq]) for k in range(1, 6)
            for seq in product((1, 5, 9), repeat=k))
    print(n, "signed words,", multiplier(), "copy coefficients,", comparisons(),
          "graph comparisons, scalar branches", scalar())
