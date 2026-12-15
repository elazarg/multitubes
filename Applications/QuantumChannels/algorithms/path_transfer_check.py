"""Verify a rational witness against the three-control extension, without a solver."""

from fractions import Fraction as Q
from itertools import product
from math import prod
from pathlib import Path

from matching_controls_check import spectrum, walsh, weights


def positive(matrix):
    """Sylvester's criterion by fraction-free symmetric elimination."""
    a = [row[:] for row in matrix]
    n = len(a)
    assert all(len(row) == n for row in a)
    assert all(a[i][j] == a[j][i] for i in range(n) for j in range(i))
    prev = 1
    for k in range(n):
        pivot = a[k][k]
        assert pivot > 0
        for i in range(k+1, n):
            for j in range(k+1, i+1):
                quot, rem = divmod(pivot*a[i][j] - a[i][k]*a[k][j], prev)
                assert rem == 0
                a[i][j] = a[j][i] = quot
        prev = pivot
    return prev


def labels(s):
    """A control X toggles its own leaf and the neighbouring controls."""
    u = sum((x & 1) << i for i, x in enumerate(s))
    b = sum((x >> 1) << i for i, x in enumerate(s))
    return u, b ^ ((u << 1) & 7) ^ (u >> 1)


def verify():
    lines = Path(__file__).with_name('path_transfer_certificate.txt').read_text().splitlines()
    c, *matrix = [list(map(int, line.split())) for line in lines]
    assert len(c) == 64 and [len(row) for row in matrix] == list(range(1, 65))
    for i, row in enumerate(matrix):
        row.extend(matrix[j][i] for j in range(i+1, 64))
    positive(matrix)
    words = list(product(range(4), repeat=3))
    assert len(set(map(labels, words))) == 64
    chars = [[prod(-1 if x and y and x != y else 1 for x, y in zip(s, t))
              for t in words] for s in words]
    d = [[prod(int(x == y)-int(x == 3) for x, y in zip(s, col)) for s in words]
         for col in product(range(3), repeat=3)]
    diff = [[(c[i] if i == j else 0)-chars[i][j]*matrix[i][j] for j in range(64)]
            for i in range(64)]
    middle = [[sum(x*y for x, y in zip(row, col)) for col in d] for row in diff]
    positive([[sum(x*y for x, y in zip(row, col)) for col in zip(*middle)] for row in d])
    edges = [(0, 1), (1, 2)]
    levels = [Q(1, 5)]*3
    w = weights(edges, levels)
    assert all(min(row) >= 0 for row in w)
    values = [sum(k*w[b][u ^ shift] for k, (u, b) in zip(c, map(labels, words)))
              for shift in range(8)]
    assert -365 < values[0] < -364 and min(values[1:]) > 1_700_000

    # Check every transpose on the four parties directly in the stabilizer basis.
    table = [x for row in w for x in row]
    coeff = walsh(table)
    for mask in range(8):
        def sign(s):
            control, leaf = divmod(s, 8)
            odd = (control << 1) ^ (control >> 1) ^ leaf
            return (-1)**(control & odd & mask).bit_count()
        assert min(walsh([v*sign(s) for s, v in enumerate(coeff)])) >= 0

    g = [x/8 for x in walsh([1/z for z in spectrum(edges, levels)])]
    costs = [5*(g[u ^ 1]+g[u ^ 2])-4*g[u] for u in range(8)]
    assert costs[0] < -Q(3, 2) and max(costs[1:]) < 6
    print('Two positive definite integer matrices. Witness:', values[0])
    print('Least other translate:', min(values[1:]))
    print('Slice costs:', costs[0], max(costs[1:]))


if __name__ == '__main__':
    verify()
