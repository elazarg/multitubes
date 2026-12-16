"""Rational certificates for eventual exactness on repeated two-hub backgrounds."""

from fractions import Fraction

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

from branch_products_check import solve
from edge_replacement_check import both
from odd_parity_check import insert
from squarefree import _tables
from transverse_price_check import columns, sign, verify


def representation(pool, target):
    """Use HiGHS only for support selection. Check the entire identity over Q."""
    mat = csc_matrix(np.array(pool, dtype=np.int8).T)
    result = linprog(np.zeros(len(pool)), A_eq=mat, b_eq=list(map(float, target)),
                     options={'primal_feasibility_tolerance': 1e-10})
    assert result.success
    active = np.flatnonzero(result.x > 1e-11).tolist()
    rows = list(zip(*(pool[j] for j in active), strict=True))
    weights = solve(rows, target, [1]*len(active))
    assert min(weights) >= 0
    assert all(sum(x*y for x, y in zip(row, weights, strict=True) if x) == q
               for row, q in zip(rows, target, strict=True))
    return [(j, x) for j, x in zip(active, weights, strict=True) if x]


def check(g, a, b, t, gamma, price):
    n = 1 << len(g)
    zero = [0]*n
    h = _tables(g)[1]

    def ell(mask, v):
        return sum(row*sign(mask & i)*v[i] for i, row in enumerate(h))

    v = [t**i.bit_count() for i in range(n)]
    assert all(ell(q, v) > 0 for q in range(n))
    r, s, c = [ell(m, v)/ell(0, v) for m in (a, b, a ^ b)]
    p = c/(r*s)
    assert 0 < p <= gamma < 1 and min(r, s) > 1
    wf, wg = (v+[q/d for q in v] for d in (r, s))
    pool, signs = [], []
    odds = [_tables(insert(insert(g, a), b | (e*n)))[0] for e in (0, 1)]
    for row in both(g, a, b):
        d, k, x, y, z = (row[i*n:(i+1)*n] for i in range(5))
        if ell(0, d) == ell(a, x) == ell(b, y):
            assert k == [k[0]*q for q in d]
            assert ell(0, d) == k[0]*ell(a ^ b, z)
            verify(d+x+y+z, odds[int(k[0] < 0)])
            pool.append(d+x+d+y+z)
            signs.append(k[0])

    def singles(mask):
        odd = _tables(insert(g, mask))[0]
        for contact in (mask, 0):
            for d, x in columns(g, contact):
                for e in ((1, -1) if contact else (0,)):
                    u = [e*q for q in x]
                    if ell(0, d) == ell(mask, u):
                        verify(d+u, odd)
                        yield d+u

    left = list(singles(a))
    pool.extend(col+zero*3 for col in left)
    pool.extend(zero*2+col+zero for col in singles(b))
    weights = representation(pool, [gamma*q for q in wf+wg]+[q/(r*s) for q in v])
    error = [-p*q for q in v]
    for j, w in weights:
        if j < len(signs):
            for i in range(n):
                error[i] += w*signs[j]*pool[j][i]
    assert any(error) and ell(0, error) == 0
    for e in (-1, 1):
        representation(left, [price*q+e*x for q, x in zip(wf, error+zero, strict=True)])

    k = 1
    while gamma**k+k*price*gamma**(k-1) > 1:
        k += 1
    assert gamma*(k+1) <= k
    print(g, a, b, t, gamma, price, k, flush=True)


def path(u, v):
    """Check the explicit zero-error construction, including the two remainders."""
    a = 1-u-v-u*v
    r, s, c = (q/a for q in (1+u-v+u*v, 1-u+v+u*v, 1+u+v-u*v))
    t = r*s
    gamma = max((1+v+u*v)/(s*(1-v)), (1+u+u*v)/(r*(1-u)))
    assert 0 < c/t <= gamma < 1
    i, j, f, g = 1, 2, 4, 8
    graph = insert((2, 1), i)
    odds = [_tables(insert(graph, j | (e*f)))[0] for e in (0, 1)]
    total, signed = [0]*16, [0]*4

    def add(e, weight, *masks):
        assert weight >= 0
        col = [1]+[0]*15
        for mask in masks:
            col = [x+(1 if mask > 0 else -1)*col[k ^ abs(mask)] for k, x in enumerate(col)]
        verify(col, odds[e])
        for k, x in enumerate(col):
            total[k] += weight*x
            if k < 4:
                signed[k] += (-1)**e*weight*x

    add(0, 1, f, g)
    add(0, u, f+i, g)
    add(0, v, f, g+j)
    add(1, u*v, -f-j, -g-i)
    for e in (0, 1):
        h = (1+(-1)**e*c/(t*gamma))/2
        add(e, h*(gamma*(t-r)*u-u*v), i)
        add(e, h*(gamma*r*u+u*v), i, g)
        add(e, h*(gamma*(t-s)*v-u*v), j)
        add(e, h*(gamma*s*v+u*v), j, f)
        add(e, h*gamma*t*u*v, i+j)
    base = [1, u, v, u*v]
    assert signed == [c*x for x in base] and total[12:] == base
    for end, b, x, y, mask in ((f, s, u, v, i), (g, r, v, u, j)):
        rest = [gamma*b*(1-y)-1-y-u*v, (gamma*b-1)*x, gamma*b*u*v]
        assert min(rest) >= 0
        assert total[0]+sum(rest) == gamma*t
        assert total[1:4] == [gamma*t*w for w in base[1:]]
        for k, w in enumerate(base):
            delta = dict(zip((0, mask, i+j), rest, strict=True)).get(k, 0)
            assert total[end+k]+delta == gamma*b*w


if __name__ == '__main__':
    count = 0
    for i in range(1, 25):
        for j in range(1, 25):
            u, v = Fraction(i, 25), Fraction(j, 25)
            if u+v+u*v < 1:
                path(u, v)
                count += 1
    print(count, 'strict paths passed')
    check((2, 1), 1, 2, Fraction(1, 6), Fraction(11, 12), 10)
    check((2, 5, 10, 4), 1, 8, Fraction(1, 6), Fraction(39, 40), 10)
    check((12, 12, 3, 3), 1, 12, Fraction(1, 16), Fraction(39, 40), 10)
    check((56, 56, 56, 7, 7, 7), 1, 56, Fraction(1, 16), Fraction(24, 25), 10)
    check((112, 104, 88, 6, 5, 3, 7), 3, 56, Fraction(1, 16), Fraction(19, 20), 10)
