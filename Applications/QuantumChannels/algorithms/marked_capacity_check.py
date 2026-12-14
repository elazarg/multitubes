"""Rational tests for marked-capacity.md."""

from fractions import Fraction as F
from itertools import product

from marked_capacity import eliminate, ratio, tree
from squarefree import _tables


def adjacency(n, edges):
    rows = [0]*n
    for u, v in edges:
        rows[u] |= 1 << v
        rows[v] |= 1 << u
    return tuple(rows)


def threshold(g, levels):
    """Solve the all-minus equation with variable coherence at site zero."""
    h = _tables(g)[1]
    coeff = [F(1)]
    for t in levels:
        coeff += [v*t for v in coeff]
    assert len(h) == 2*len(coeff)
    sums = [sum(a*b for a, b in zip(coeff, h[i::2])) for i in range(2)]
    return -sums[0]/sums[1]


def joined():
    pieces = []
    for adj in product((1, 2, 3), repeat=2):
        edges = [(i, j+2) for i in range(2) for j, mask in enumerate(adj) if mask >> i & 1]
        for d in (1, 2):
            if not any(u == 0 for u, _ in edges):
                continue
            levels = [F(d, 11), F(1, 9), F(1, 12)]
            p = threshold(adjacency(4, edges), levels)
            assert 0 < p < 1
            pieces.append((edges, levels, p))
    for edges, x, p in pieces:
        twins = edges+[(4, j) for i, j in edges if i == 0]
        u = p/4
        assert threshold(adjacency(5, twins), x+[u]) == (p-u)/(1-p*u)
        # Direct matrix elements after parity projection, ignoring a common scale.
        for v in (F(0), p/2, p, F(1)):
            def entry(r, t):
                return sum(v**(a ^ b)*u**(a ^ b ^ r ^ t)
                           for a, b in product(range(2), repeat=2))
            assert entry(0, 1)/entry(0, 0) == (v+u)/(1+v*u)
    print(f'{len(pieces)} twin thresholds and {4*len(pieces)} parity projections')
    for (a, x, p), (b, y, q) in product(pieces, repeat=2):
        edges = a+[(i+3 if i else i, j+3) for i, j in b]
        assert threshold(adjacency(7, edges), x+y) == p*q
    print(f'{len(pieces)**2} joined thresholds')


def contract():
    # Blocks of the marked edge at the separable threshold. Apply the
    # transpose, controlled sign and leaf projection directly to each block.
    count = 0
    for y in [F(i, 13) for i in range(13)]:
        for p, q in product(range(2), repeat=2):
            def entry(a, b):
                return (-1)**(p*a+q*b)*y**(a ^ b)/ratio(y)**(p ^ q)
            v = sum((-1)**(a+b+p*a+q*b)*entry(b, a)
                    for a, b in product(range(2), repeat=2))/2
            assert v == 1-y
            count += 1
    print(f'{count} edge blocks recovered')


def paths():
    count = 0
    for tau in (F(1, 16), F(1, 19), F(3, 64), F(1, 32), F(1, 64)):
        for j in range(17):
            target = 2*tau+(1-2*tau)*F(j, 16)
            for depth in (0, 1, 3, 8, 16, 32):
                path = tree(tau, target, depth)
                assert len(path) == depth+1 and min(path) >= 0
                assert tau*ratio(tau)**max(path) < 1
                x = eliminate(tau, path)
                assert 0 < x <= target and target-x <= 5*F(8, 15)**depth
                count += 1
    print(f'{count} rational tree approximations')


if __name__ == '__main__':
    assert __debug__
    joined()
    contract()
    paths()
