"""Exact tests of first-layer projections and their half remainders."""

from fractions import Fraction
from itertools import product
from math import prod

from first_layer_check import data, sign, subsets, transform, transpose
from squarefree import _bits, _tables


def simplex(h, row):
    """From graph coefficients to coefficients of dressed squarefree operators."""
    v = len(row)-1
    return [sum(h[t]*row[s | t] for t in subsets(v ^ s)) for s in range(v+1)]


def project(g, odd, row, j):
    out = list(row)
    for s in range(len(row)):
        if s & j:
            out[s] = 0
            for a in subsets(s & g[j.bit_length()-1]):
                out[s ^ j ^ a] -= (row[s]*sign(odd[a] & (s ^ j))) << a.bit_count()
    return out


def check_graph(g, left):
    odd, h, inv = _tables(g)
    v = len(h)-1
    right = v ^ left
    q = [inv[v ^ s] for s in range(v+1)]
    layers = data(g, left)
    rows = {0: q}
    for mask in sorted(subsets(right))[1:]:
        j = mask & -mask
        rows[mask] = p = project(g, odd, rows[mask ^ j], j)
        assert min(simplex(h, p)) >= 0
        assert transform([x*y for x, y in zip(h, p)]) == [
            sum(row[i] for b, row in layers.items() if not mask & b) for i in range(v+1)]
    flags = [[sign(c & odd[s] & s)*h[s] for s in range(v+1)] for c in range((v+1)//2)]
    for j in _bits(right):
        n = g[j.bit_length()-1]
        p = rows[j]
        # Independent evaluation of the sum over deleted neighbours.
        for s in subsets(v ^ j):
            assert p[s] == q[s] - sum(
                (sign(odd[a] & s)*q[s ^ j ^ a]) << a.bit_count() for a in subsets(n & ~s))
        half = [2*x-y for x, y in zip(q, p)]
        even = [2*q[s] if s & j else q[s]+sign(n & s)*q[s ^ j] for s in range(v+1)]
        for f in flags:
            for row in (half, even):
                assert min(transform([x*y for x, y in zip(f, row)])) >= 0
        if n.bit_count() == 1:
            rest = v ^ j ^ n
            for s in subsets(rest):
                assert half[s] == 4*q[s | j]+2*sign(odd[n] & s)*inv[rest ^ s]
                assert half[s | n] == half[s | j | n] == 2*inv[rest ^ s]
                assert half[s | j] == 2*q[s | j]
    return len(rows)-1, right.bit_count()*len(flags)*2


def arms(k, isolates):
    left = (1 << k)-1
    j = 1 << k
    leaves = left << (k+1)
    c = ((1 << isolates)-1) << (2*k+1)
    g = tuple(j | (b << (k+1)) for b in _bits(left)) + (left,) + tuple(_bits(left))
    g += (0,)*isolates
    odd, h, inv = _tables(g)
    v = len(h)-1
    m = j | c
    for b, row in data(g, left).items():
        fourier = transform(row)
        a = sum(h[t]*h[t | m]*fourier[t | m] for t in subsets(v ^ m))
        assert a == ((v+1)*4**k*sign(b & leaves) if m & b == m else 0)
        pair = transpose(g, row, j)
        assert pair[m]+pair[c] == (2**(isolates+1)*4**k if b == m else 0)
        assert pair[m]-pair[c] == (2**(isolates+1)*4**k*sign(b & leaves)
                                    if m & b == m else 0)
    # Thermal layers at a rational singular input, with isolates taken to the limit.
    u = [Fraction(i+2, i+5) for i in range(k)]
    a = [(1-b)/(1+b)*Fraction(i+1, i+2) for i, b in enumerate(u)]
    z = [1-x-b-x*b for x, b in zip(a, u)]
    star = [1+x-b+x*b for x, b in zip(a, u)]
    t = a + [Fraction(prod(z), prod(star))] + u + [1]*isolates
    mon = [prod(t[i.bit_length()-1] for i in _bits(s)) for s in range(v+1)]
    assert sum(x*y for x, y in zip(mon, h)) == 0
    for e in subsets(leaves):
        b = m | e
        row = [0]*(v+1)
        for d in subsets(left):
            rest = v ^ b ^ d
            val = (1 << (b | d).bit_count())*mon[b | d]*sum(
                sign(odd[b] & s)*h[s]*mon[s] for s in subsets(rest))
            for free in subsets(rest):
                row[free | d | (b & ~odd[d])] += val
        pair = transpose(g, row, j)
        terms = [(-4*x*y if e & (2*j << i) else z[i]+4*x*y)
                 for i, (x, y) in enumerate(zip(a, u))]
        assert pair[m]+pair[c] == (0 if e else (2 << isolates)*prod(z))
        assert pair[m]-pair[c] == (2 << isolates)*t[k]*prod(terms)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    graphs = projections = cuts = 0
    for n in range(2, 7):
        for width in range(1, n):
            for rows in product(range(1 << width), repeat=n-width):
                left = (1 << width)-1
                cols = tuple(sum(1 << (width+j) for j, r in enumerate(rows) if r & i)
                             for i in _bits(left))
                p, c = check_graph(cols + rows, left)
                graphs += 1
                projections += p
                cuts += c
    print(graphs, 'graphs,', projections, 'projections,', cuts, 'cut spectra', flush=True)
    for k in range(5):
        for i in range(2):
            arms(k, i)
    print('Subdivided stars through four arms, with zero or one isolate')
