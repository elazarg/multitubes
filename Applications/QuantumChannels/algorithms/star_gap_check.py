"""Rational checks for the star interpolation obstruction."""

from fractions import Fraction as Q
from itertools import product
from math import prod


def ratio(x):
    return (1+x)/(1-x)


def boundary():
    levels = [Q(i, 3) for i in range(-3, 4)]
    count = 0
    c0 = Q(9, 11)
    for xs in product(levels, repeat=4):
        d = prod(1-x for x in xs)
        b = prod(1+x for x in xs)
        c = d/b if b else Q(0)
        if d != c*b or c*prod(1+abs(x) for x in xs) > prod(1-abs(x) for x in xs):
            continue
        assert (c-c0)*(d-c0*b) == (c-c0)**2*b >= 0
        assert b or not c
        if c:
            assert min(xs) >= 0 and max(xs) < 1
            for j in range(4):
                rest = xs[:j]+xs[j+1:]
                dj = prod(1-x for x in rest)-c*prod(1+x for x in rest)
                bj = prod(1-x for x in rest)+c*prod(1+x for x in rest)
                assert bj > 0 and dj == xs[j]*bj
        count += 1
    return count


def example(t, centre, k):
    c = centre*ratio(t)**k
    if k:
        assert c/ratio(t) < Q(9, 11) <= c
    a = (1-c)/(1+c)
    assert Q(59, 600) <= a <= Q(1, 10)
    z = (1-t)**4-c*(1+t)**4
    rev = (1+t)**4-c*(1-t)**4
    assert 0 < z < rev
    r = rev/z
    table = [t**m*(r-(-1)**m)/(r-1) for m in range(5)]
    assert table[0] == 1
    assert sum(((-1)**m-c)*table[m] for m in map(int.bit_count, range(16))) == 0
    costs = (0, 0, 1, -7, 2800)
    total = sum(costs[m]*10**m*table[m] for m in map(int.bit_count, range(16)))
    w = 10*t
    assert total/w**2 == 6-70*a*(1+6*t*t+t**4)/(1+t*t)+2800*w*w < 0


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    assert 7*(Q(100, 891)+Q(1, 100)) < 1
    assert 6-70*Q(59, 600)+Q(2800, 60**2) < 0
    assert 1-Q(70, 6)*Q(59, 600)+Q(280000, 12*500**2*4) < 0
    example(Q(1, 10000), Q(9, 11), 0)
    example(Q(1, 600), Q(1, 600), 1859)
    print(boundary(), 'signed boundary cases, both star examples OK')
