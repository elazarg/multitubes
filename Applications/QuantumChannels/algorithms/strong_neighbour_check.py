"""Exact arithmetic checks for the common-neighbour proof."""

from fractions import Fraction as F
from itertools import product


def check(p, kappa):
    q = (1-p)/(1+p)
    z = kappa*q*q
    # Rows are coefficients of V, UV, WV, TV, D without and with P.
    target = [2-z, q, q, z, 0]
    s = [2*q-(1-p)*z, q, q, (1+p)*z, -2*p*z]
    assert s[0]-s[1]-s[2]+s[3]+s[4] == 0
    y = [2*p*q, 0, 0, 0, 0]
    yp = [0, p*q, p*q, 0, 0]
    x = [p*(2-z), 0, 0, -p*z, 2*p*z]
    xp = [p*(2-z), 0, 0, p*z, 0]
    cost = [2-z, -p/(1+p), -p/(1+p), -(1+p)*z/(1-p), 2*z/(1-p)]
    for i in range(5):
        assert s[i]+y[i]+x[i] == target[i]
        assert yp[i]+xp[i] == p*target[i]
        assert x[i]-p*p*target[i] == p*(1-p)*cost[i]
    assert [a+b for a, b in zip(x, xp, strict=True)] == [2*p*(2-z), 0, 0, 0, 2*p*z]
    assert [a-b for a, b in zip(x, xp, strict=True)] == [0, 0, 0, -2*p*z, 2*p*z]
    assert q+p*q+p == 1 and p*p*q == p*(1-p)*p/(1+p)


def parity():
    # Exponents in the fourth-root phase average, for both choices of parity.
    for e, i, j, k, l in product(range(2), repeat=5):
        exponent = (i ^ e)-j-(k ^ e)+l
        keep = (i, j) == (k, l) or i ^ j == k ^ l == e
        assert (exponent % 4 == 0) == keep
    # Every background bit gets the same Z sign before and after logical embedding.
    for a, b, e, j in product(range(2), repeat=4):
        assert (a & (j ^ e)) ^ (b & j) == (a & e) ^ ((a ^ b) & j)


if __name__ == '__main__':
    parity()
    for i, j in product(range(1, 65), repeat=2):
        p, t = F(i, 65), F(j, 65)
        check(p, t)
        u = (p+t)/(1+p*t)
        assert (1-u)/(1+u) == (1-p)/(1+p)*(1-t)/(1+t)
    print('4096 rational parameter pairs and both parity embeddings passed')
