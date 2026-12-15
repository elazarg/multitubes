"""Exact checks of the matching extension and its two amplitude tables."""

from fractions import Fraction as Q
from itertools import product
from math import prod


def walsh(values):
    row = list(values)
    k = 1
    while k < len(row):
        for i in range(0, len(row), 2*k):
            for j in range(i, i+k):
                row[j], row[j+k] = row[j]+row[j+k], row[j]-row[j+k]
        k *= 2
    return row


def check_rows(first, second, amplitude):
    a, c = first, second
    f = walsh([1, a, c, -a*c] if amplitude else [1, -a, -c, -a*c])
    p, q = [2*x/(1-x*x) for x in (a, c)]
    u, v = [(1+x*x)/(1-x*x) for x in (a, c)]
    r = p*q
    scale = 1-r*r
    if amplitude:
        rows = [[u, -p*v, -p*r*v, r*u], [v, -q*r*u, -q*u, r*v],
                [u*v, -p*v*v, -q*u*u, r*u*v]]
    else:
        rows = [[u, p*v, p*r*v, r*u], [v, q*r*u, q*u, r*v],
                [u*v, p*v*v, q*u*u, r*u*v]]
        if min(f) > 0:
            assert r < 1
            assert sum(1/(2*(1+sign*r)) for sign in (-1, 1)) == 1/scale
    for b, row in enumerate(rows, 1):
        for z, entry in enumerate(walsh(row)):
            assert entry*f[z] == scale*f[z ^ b]


def spectrum(edges, levels):
    def coefficient(x):
        selected = prod(-t for i, t in enumerate(levels) if x >> i & 1)
        return selected * (-1)**sum((x >> i) & (x >> j) & 1 for i, j in edges)
    return walsh([coefficient(x) for x in range(1 << len(levels))])


def weights(edges, levels):
    z = spectrum(edges, levels)
    m = len(z)
    assert min(z) > 0
    return [[v/m for v in walsh([z[b ^ y]/z[y] for y in range(m)])] for b in range(m)]


def extension():
    # Two independent edges and one isolate outside a two-qubit party.
    levels = [Q(i+1, 64) for i in range(7)]
    pairs = [(0, 1), (2, 3)]
    w = weights(pairs, levels[:5])
    factors = [weights([(0, 1)], levels[k:k+2]) for k in [0, 2]] + [weights([], levels[4:5])]
    for b, row in enumerate(w):
        for u, val in enumerate(row):
            assert val == prod(f[(b >> (2*i)) % len(f)][(u >> (2*i)) % len(f)]
                               for i, f in enumerate(factors))
    graphs = 0
    for cross in product([0, 1], repeat=5):
        for linked in (False, True):
            edges = pairs + ([(5, 6)] if linked else [])
            edges += [(i, 5+(i % 2)) for i, bit in enumerate(cross) if bit]
            z = spectrum(edges, levels)
            assert min(z) > 0
            images = [sum((sum(bit*(u >> i & 1) for i, bit in enumerate(cross)
                               if i % 2 == j) % 2) << j for j in range(2)) for u in range(32)]
            for x in range(4):
                for b, row in enumerate(w):
                    assert z[32*x+b] == sum(v*z[32*(x ^ images[u])] for u, v in enumerate(row))
            graphs += 1
    return graphs


def pauli_cosets():
    """Check the obstruction with both controls restricted to Pauli axes."""
    counts = []
    for left, right in product([4, 9, 13], [8, 6, 14]):
        cosets = {frozenset([x, x ^ left, x ^ right, x ^ left ^ right]) for x in range(16)}
        live = [orb for orb in cosets if orb.isdisjoint({1, 2, 3})]
        counts.append(len(live))
        for orb in live:
            assert sum((-1 if x//4 in (0, 3) else 1)*(-1)**(x & (x//4)).bit_count()
                       for x in orb) == 0
    assert counts == [1, 2, 1, 2, 1, 1, 1, 1, 2]


def path_minor():
    """The local sign rule misses a five-entry minor on a three-site path."""
    prime = 241
    i, u, v = 64, 54, 103
    assert [x*x % prime for x in (i, u, v)] == [240, 24, 5]

    def inverse(x):
        return pow(x, -1, prime)

    def ratios(a, b, c):
        f = [(1+a*x)*(1+c*z) + b*y*(1-a*x)*(1-c*z)
             for z, y, x in product([1, -1], repeat=3)]
        values = walsh([f[j ^ 1]*inverse(f[j]) for j in range(8)])
        return [x*inverse(8) % prime for x in values[:5]]

    def amplitude(sign):
        return (1+i*sign)*v*inverse(u+5+sign*i) % prime

    columns = []
    for b, c in product([1, -1], repeat=2):
        g, h = [ratios(amplitude(s), amplitude(s*b), amplitude(s*c)) for s in (1, -1)]
        columns.append([x*y % prime for x, y in zip(g, h)])
    columns.append(ratios(*([-inverse(5)] * 3)))

    def det(matrix):
        if len(matrix) == 1:
            return matrix[0][0]
        return sum((-1)**j*x*det([row[:j]+row[j+1:] for row in matrix[1:]])
                   for j, x in enumerate(matrix[0])) % prime

    assert det(columns) == 78


if __name__ == '__main__':
    path_minor()
    pauli_cosets()
    # After clearing (1-a^2)^2 (1-c^2)^2 each degree is at most five.
    for params in product([Q(i, 10) for i in range(9)], repeat=2):
        for kind in (False, True):
            check_rows(*params, kind)
    print(f'162 table checks and {extension()} seven-site extensions')
