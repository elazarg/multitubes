"""Exact path decomposition for independent dephasing. See independent-paths.md."""

from fractions import Fraction as Q
from itertools import product
from math import prod

from squarefree import _tables


def check(u, v, k, fraction):
    # The signed background interaction k is strictly between -1 and 1.
    d = 1-u-v-u*v
    first, second, both = 1+u-v+u*v, 1-u+v+u*v, 1+u+v-u*v
    x = fraction*d/first
    y = (d-x*first)/(second-x*k*both)
    assert 0 < x < 1 and 0 < y < 1
    a, b = 1/x-1, 1/y-1
    m, n = 1-k, 1+k
    assert a*b-m == (u*((a+2)*b+m)+v*((b+2)*a+m)+u*v*((a+2)*(b+2)-m))
    p, q = (1, n) if u*b >= v*a else (n, 1)
    p, q = Q(p), Q(q)
    f, h = 1/(1+q), 1/(1+p)
    r = a-u*(a+2+m/b)-u*v*(1+q)
    s = b-v*(b+2+m/a)-u*v*(1+p)
    assert r > 0 and s > 0 and r*s > m
    xi, eta = x*(1+y*u/h), y*(1+x*v/f)
    assert 0 < xi < 1 and 0 < eta < 1

    # Local order U,V,X,Y. Signs and commutation are verified before joining.
    out = [0]*16
    covered = {0}

    def add(edge_bit, weight, factors, mode):
        assert weight > 0
        adj = (6, 9, 1+8*edge_bit, 2+4*edge_bit)
        odd, signs, _ = _tables(adj)
        char, row = {0: 1}, {0: weight}
        for word, factor, sign in factors:
            assert factor > 0
            assert all((t & odd[word]) == (word & odd[t]) for t in row)
            assert all(t ^ word not in row for t in row)
            char.update({t ^ word: sign*value for t, value in char.items()})
            row.update({t ^ word: sign*factor*value for t, value in row.items()})
        for t in row:
            out[t] += row[t]
            assert all(char[t]*char[j] == char[t ^ j] for j in row)
        if mode == 'free':
            assert signs[factors[0][0]] == -1
            assert sum(signs[t]*row[t] for t in row) == 0
            assert factors[0][1] == 1 and all(z < 1 for _, z, _ in factors[1:])
        else:
            for t, value in char.items():
                assert value*signs[t] == (-1)**(t >> 2).bit_count()
        covered.update(row)

    def double(t, l, i, j, scale, z=0):
        assert 0 < t < 1 and 0 < l < 1 and t+l-(-1)**z*k*t*l == 1
        add(z, scale, [(i, t, (-1)**z), (j, l, (-1)**z)], 'double')

    t = (r+m/s)/2
    f0, h0 = 1/(1+t), 1/(1+m/t)
    double(f0, h0, 4, 8, x*y/(f0*h0))
    add(0, x*y*(s-m/t), [(4, 1, 1)], 'single')
    add(0, x*y*(r-t), [(8, 1, 1)], 'single')
    f1, h2 = (1-y)/(1-k*y), (1-x)/(1-k*x)
    double(f1, y, 5, 8, x*u/f1)
    double(x, h2, 4, 10, y*v/h2)
    double(f, h, 6, 9, x*y*u*v/(f*h), 1)
    add(0, x*u*v, [(7, 1, 1)], 'single')
    add(0, y*u*v, [(11, 1, 1)], 'single')
    add(0, u, [(1, 1, 1), (8, eta, 1)], 'free')
    add(0, v, [(2, 1, 1), (4, xi, 1)], 'free')
    add(0, u*v, [(3, 1, 1)], 'free')
    assert covered == set(range(16))
    for mask, value in enumerate(out):
        assert value == prod(w for j, w in enumerate((u, v, x, y)) if mask >> j & 1)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    count = 0
    for i, j, k, l in product(range(1, 9), range(1, 9), range(-4, 5), range(1, 6)):
        u = Q(i, 9)
        check(u, Q(j, 9)*(1-u)/(1+u), Q(k, 5), Q(l, 6))
        count += 1
    print(count, 'inputs,', count*16, 'coefficients')
