"""Verify rational Pauli preparations for both half remainders on marked blocks."""

from itertools import product

from first_layer_check import sign
from incidence_split_check import tables, times
from layer_projection_check import project
from mark_choice_check import certify
from squarefree import _bits, _tables
from squarefree_check import blocks


def products(n):
    count = 0
    for g in blocks(n):
        odd, h, inv = _tables(g)
        q = inv[::-1]
        for i, neighbours in enumerate(g):
            if neighbours in g[:i]:
                continue  # Exchange equal-neighbourhood vertices.
            j = 1 << i
            p = project(g, odd, q, j)
            half = [2*x-y for x, y in zip(q, p)]
            even = [2*x if s & j else x+sign(neighbours & s)*q[s | j]
                    for s, x in enumerate(q)]
            for row in (half, even):
                certify(odd, h, row, transverse=False)
            count += 1
    print(n, count, 'marked graphs, both preparations', flush=True)


def prices(width):
    count = 0
    for rows in product(range(1 << width), repeat=2):
        cols = tuple(sum(1 << (width+j) for j, r in enumerate(rows) if r & i)
                     for i in _bits((1 << width)-1))
        _, ratio = tables(cols + rows)
        for a, d in product(range(1 << width), repeat=2):
            factor = 1 << max(1, (a & ~d).bit_count())
            target = times(ratio(a), ratio(d))
            value = times(ratio(a ^ d), ratio(a))
            assert all(x+y <= factor*z for x, y, z in zip(value, ratio(d), target))
            count += len(value)
    print(count, 'scalar comparisons')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    for order in range(4, 9):
        products(order)
    prices(4)
