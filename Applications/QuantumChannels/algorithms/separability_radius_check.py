"""Certify the uniform open 3-by-3 grid bound in local-separability.md."""

from fractions import Fraction as Q
from itertools import product

N = 9
DIM = 1 << N
FULL = DIM - 1
EDGES = [(i, i + k) for i in range(N) for k in (1, 3)
         if i + k < N and (k == 3 or i % 3 != 2)]


def sign(mask):
    parity = mask.bit_count() + sum((mask >> i) & (mask >> j) & 1 for i, j in EDGES)
    return (-1) ** parity


def lower_sums(a, b):
    """Interval lower bounds on every induced sum by the subset zeta transform."""
    values = [a ** s.bit_count() if sign(s) > 0 else -b ** s.bit_count()
              for s in range(DIM)]
    for i in range(N):
        for s in range(DIM):
            if s & (1 << i):
                values[s] += values[s ^ (1 << i)]
    return values


def check_chart():
    """Directly multiply the two sign tensors, then check all graph characters."""
    # Pivot 0. Each column is indexed by the exponents of the other eight bits.
    columns = {}
    for x, y in product(range(DIM), repeat=2):
        if (x ^ y) & 1:
            k = tuple(((x >> i) & 1) + ((y >> i) & 1) for i in range(1, N))
            columns.setdefault(k, {})[x] = (-1) ** (x & 1) * sign(y)
    assert len(columns) == 3 ** (N - 1)
    paths = [1]
    for i in range(1, N):
        paths.append(paths[i - (1 if i % 3 else 3)] | (1 << i))
    for mask in range(1, DIM):
        face = min((p for p in paths if p & mask), key=int.bit_count)
        for x in range(DIM):
            key = tuple(1 if face & (1 << i) else 2 * ((x >> i) & 1)
                        for i in range(1, N))
            y = x & ~face
            assert (columns[key][x] * sign(x) * (-1) ** (x & mask).bit_count()
                    == columns[key][y] * sign(y) * (-1) ** (y & mask).bit_count())


def main():
    check_chart()
    a, b = (Q(k, 2**40) for k in (147690871623, 147690871624))
    assert lower_sums(a, a)[FULL] > 0 > lower_sums(b, b)[FULL]
    sums = lower_sums(a, b)
    assert min(sums[:FULL]) > 0
    gamma = 2 * min(sums[FULL ^ (1 << i)] for i in range(N)) / DIM
    alpha = min(sums[s] * a ** (N - s.bit_count()) / 2 ** s.bit_count() for s in range(FULL))
    assert gamma > Q(2, 10**4) and alpha > Q(1, 10**8)
    radius = 4 * Q(1, 10**8) / (DIM**4 * 10**(N - 1))
    assert 23**2 >= DIM
    epsilon = Q(2, 10**4) / (4 * 23) * (radius / (8 * N))**N
    assert epsilon > Q(1, 10**260)
    print("Grid chart, first zero, gap, simplex reserve and 10^-260 radius verified.")


if __name__ == "__main__":
    main()
