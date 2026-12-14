"""Exact matrix checks for the commuting controls theorem in cut-preparation.md."""

from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from cut_ppt import _passes


def edge(t):
    """Expand b(I+XZ) + t(I+ZX) + bt(I+YY), divided by four."""
    b = (1-t)/(1+t)
    assert min(t, b, b*t) >= 0 and b+t+b*t == 1
    entries = {}
    for a, u, c, v in product(range(2), repeat=4):
        xz = (a != c) * (u == v) * (-1)**u
        zx = (a == c) * (u != v) * (-1)**a
        yy = -(a != c) * (u != v) * (-1)**(a+u)
        entries[a, u, c, v] = (int(a == c and u == v) + b*xz + t*zx + b*t*yy)/4
    return entries


def check(seed, labels, levels):
    """Compare every matrix element and compress the actual partial transpose."""
    size = len(seed)
    m = len(levels)
    words = list(product(range(2), repeat=m))
    matrices = [edge(t) for t in levels]
    weight = prod((1-t)/2 for t in levels)
    for i, j in product(range(size), repeat=2):
        z = F(seed[i][j])
        a, c = labels[i], labels[j]
        # The input before the controlled gates is the dephased seed.
        left = z*prod((1-t)/(1+t) for h, t in enumerate(levels) if a[h] != c[h])

        def output(u, v):
            value = left
            for h, t in enumerate(levels):
                value *= F(1, 2) * (-1)**(a[h]*u[h] + c[h]*v[h]) * (1 if u[h] == v[h] else t)
            return value

        compression = F(0)
        for u, v in product(words, repeat=2):
            projected = 2**m*z*prod(mat[p, r, q, s] for mat, p, r, q, s in
                                    zip(matrices, a, u, c, v, strict=True))
            assert projected == output(u, v)
            # Compress U rho^Gamma U against the all-minus vector.
            phase = sum(u) + sum(v) + sum(x*y + k*l for x, y, k, l in zip(a, u, c, v))
            compression += (-1)**phase * output(v, u)
        assert compression / 2**m == weight*z


def compare_prefix(left, right, rows):
    """Reference decision by the earlier induced-prefix algorithm."""
    from cut_ppt import _factor
    x, y, rank = _factor(rows, len(right))
    table = [F(1)] + [F(0)]*((1 << rank)-1)
    for t, label in zip(left, x):
        table = [v - t*table[k ^ label] for k, v in enumerate(table)]
    for j, (t, label) in enumerate(zip(right, y)):
        for k in range(len(table)):
            table[k] *= 1+t if (k & label).bit_count() % 2 else 1-t
        value = sum(table)
        if value < 0 or (not value and j+1 < len(right)):
            return False
    return True


def main():
    if not __debug__:
        raise SystemExit("Enable assertions.")
    rng = Random(105)
    count = 0
    for m in (1, 2, 3):
        for _ in range(12):
            levels = [F(rng.randrange(1, 12), 12) for _ in range(m)]
            labels = [tuple(rng.randrange(2) for _ in range(m)) for _ in range(5)]
            # Gram matrix, allowing off-diagonal entries of either sign.
            vectors = [[rng.randrange(-3, 4) for _ in range(3)] for _ in labels]
            gram = [[sum(x*y for x, y in zip(a, c)) for c in vectors] for a in vectors]
            check(gram, labels, levels)
            count += len(labels)**2 * 4**m
    runs = 0
    for r in range(1, 8):
        # All nonzero binary labels on each side form a connected crossing graph.
        rows = [sum(((x & y).bit_count() % 2) << (y-1) for y in range(1, 1 << r))
                for x in range(1, 1 << r)]
        for scale in (1, 2, 4, 8, 16):
            left, right = [[F(rng.randrange(1, 6), 6*scale*len(rows)) for _ in rows]
                           for _ in range(2)]
            assert _passes(left, right, rows) == compare_prefix(left, right, rows)
            runs += 1
    print(f"Verified {count:,} entries, 36 compressions and {runs} rank tests through rank seven.")


if __name__ == "__main__":
    main()
