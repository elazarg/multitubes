"""Exact signed sums and independent density-matrix checks of phase_response."""

from fractions import Fraction
from itertools import combinations
from math import prod
from random import Random

import numpy as np

from forest_dephasing_check import partial_transpose
from phase_response import phase_response


def signed(levels, edges, flips=()):
    total = 0
    for mask in range(1 << len(levels)):
        bits = [i for i in range(len(levels)) if (mask >> i) & 1]
        parity = len(bits) + sum(i in bits and j in bits for i, j in edges)
        total += (-1)**parity * prod(-levels[i] if i in flips else levels[i] for i in bits)
    return total


def exact(levels, edges, pairs):
    assert signed(levels, edges) == 0
    one = [signed(levels, edges, (i,)) for i in range(len(levels))]
    result = {}
    for i, j in pairs:
        two = signed(levels, edges, (i, j))
        assert two > max(one[i], one[j]) > 0
        result[i, j] = (two - (one[i] - one[j])**2 / two) / (8 * sum(one))
    return result


def dense(levels, edges, directions, sides, response):
    """Recover the threshold by bisection using actual complex gate amplitudes."""
    target = sum(float(response[e]) * angle**2 for e, angle in directions.items())
    errors = []
    for step in (0.08, 0.04, 0.02):
        gates = [(i, j, (-1 if (i, j) in edges else 1) * np.exp(1j * step * angle))
                 for (i, j), angle in directions.items()]
        low, high = 0.99, 1.01
        for _ in range(43):
            mid = (low + high) / 2
            matrix = partial_transpose([float(t) * mid for t in levels], gates,
                                       [1] * len(levels), sides)
            if np.linalg.eigvalsh(matrix)[0] < 0:
                high = mid
            else:
                low = mid
        assert 1 < low < 1.01
        errors.append(abs((low - 1) / step**2 - target))
    assert errors[-1] < 0.10 * errors[0] + 2e-10, errors
    assert errors[-1] < 1e-4, errors


def main():
    rng = Random(12511)
    path = [(0, 1), (1, 2), (2, 3)]
    levels = [Fraction(1, i) for i in (3, 4, 6, 3)]
    pairs = [*path, (0, 3)]
    answer = phase_response(levels, path, [(3, 0)])
    assert answer == dict(zip(pairs, map(Fraction, ("12/245", "12/245", "9/245", "1863/19600"))))
    for e in pairs:
        dense(levels, path, {p: int(e == p) for p in pairs}, [0, 1, 0, 1], answer)
    print("Verified the path coefficients, including the missing edge.")

    for trial in range(60):
        n = 2 + trial % 7
        sides = [i % 2 for i in range(n)]
        pairs = [(i, j) for i, j in combinations(range(n), 2) if sides[i] != sides[j]]
        edges = [(i, j) for i, j in pairs if j == i + 1 or rng.randrange(2)]
        levels = [Fraction(1, rng.randrange(10, 18)) for _ in range(n)]
        a, b = [signed([x, *levels[1:]], edges) for x in (0, 1)]
        levels[0] = a / (a - b)
        order = rng.sample(range(n), n)
        result = phase_response(levels, edges, pairs, order)
        assert result == exact(levels, edges, pairs)
        if trial < 21 and n <= 6:
            dense(levels, edges, {e: rng.choice((-1, -0.5, 1)) for e in pairs}, sides, result)
    print("Verified 60 exact spectra and 15 simultaneous phase perturbations.")

    # Adjoining a new leaf at level 1/5 requires scaling its parent's level by 2/3.
    n = 200
    levels = [Fraction(2, 15)] * (n - 1) + [Fraction(1, 5)]
    levels[0] = Fraction(2, 3)
    result = phase_response(levels, [(i, i + 1) for i in range(n - 1)])
    assert len(result) == n - 1 and min(result.values()) > 0
    print("Computed all 199 coefficients on a path without enumerating subsets.")


if __name__ == "__main__":
    main()
