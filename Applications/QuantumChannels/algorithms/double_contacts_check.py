"""Verify the scalar certificates and local sign rule for double contacts."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb
from pathlib import Path

from joint_check import expand, partitions


def target(shape):
    k, j = len(shape), shape.count(1)
    budget = (2+j)*2**(k-1) if all(a % 2 for a in shape) else 0
    small = sum(sum(part) in (0, 2, 4)
                for part in product(*[(0, a) for a in shape]))
    return budget-small-sum(comb(j, t) for t in range(6, j+1, 2))


def check():
    totals = {n: Counter() for n in range(8, 11)}
    terms = Counter()
    for line in Path(__file__).with_name('double-partitions.txt').read_text().splitlines():
        n, *row = line.split()
        n = int(n)
        for coeff, word in zip(row[::2], row[1::2], strict=True):
            w = Fraction(coeff)
            assert w > 0
            terms[n] += 1
            for p, sign in ([((10,), 1)] if word == 'k' else expand(word)):
                assert sum(p) == n
                totals[n][p] += w*sign
    for n, actual in totals.items():
        shapes = Counter(tuple(sorted(p)) for p in partitions(n))
        expected = Counter({p: count*target(p) for p, count in shapes.items()})
        assert actual == expected, (n, actual-expected, expected-actual)
    return dict(terms)


def verify_phases():
    """Check inserting U against the signed numerator on all 3-by-3 incidences.

    W enters only through the old parities at C. A selected contact with
    reversed parity contributes -i on X and i on Y. On each newly selected
    site a former Z contributes i. Diagonal swaps have no phase.
    """
    n = 0
    for matrix in product(range(8), repeat=3):
        # Each entry gives the neighbours of one contact in U.
        flip = sum((row.bit_count() % 2) << i for i, row in enumerate(matrix))
        for selected in range(8):
            edges = parity = 0
            for i, row in enumerate(matrix):
                if selected >> i & 1:
                    edges += row.bit_count()
                    parity ^= row
            a = parity.bit_count()
            b = (selected & flip).bit_count()
            assert (a-b) % 2 == 0
            for old in range(8):
                # Exponents of i, from the numerator and local rotations.
                change = 2*edges + a + ((old ^ flip) & selected).bit_count()
                change -= (old & selected).bit_count()
                local = a-b+2*(selected & old & flip).bit_count()
                assert (change-local) % 4 == 0
                n += 1
    return n


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    print('Verified positive rational weights by size', check())
    print('Checked local phase changes', verify_phases())
