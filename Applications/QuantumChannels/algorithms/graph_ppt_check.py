"""Compare exact bucket elimination with partial-transpose spectra."""

from fractions import Fraction
from itertools import product
from math import prod
from random import Random

from graph_ppt import ppt


def spectrum(coherences, edges, side):
    """Return all eigenvalue signs through the integer-scaled Walsh transform."""
    n = len(coherences)
    side_mask = sum(1 << v for v in side)
    edge_masks = [(1 << u) | (1 << v) for u, v in edges]
    assert all((edge & side_mask).bit_count() == 1 for edge in edge_masks)
    amplitude = [
        (-1) ** sum(mask & edge == edge for edge in edge_masks) for mask in range(1 << n)
    ]
    # Multiply by the common positive denominator. The diagonal CZ phases
    # conjugate the partial transpose to a matrix depending only on x xor y.
    values = [
        amplitude[mask] * amplitude[mask & side_mask] * amplitude[mask & ~side_mask]
        * prod(t.numerator if mask & (1 << i) else t.denominator
               for i, t in enumerate(coherences))
        for mask in range(1 << n)
    ]
    for bit in range(n):
        half = 1 << bit
        for start in range(0, 1 << n, 2 * half):
            for i in range(start, start + half):
                a, b = values[i], values[i + half]
                values[i], values[i + half] = a + b, a - b
    return values


def compare(coherences, edges, side, order, expected=None):
    """Compare the spectral decision with three elimination orders."""
    levels = tuple(map(Fraction, coherences))
    positive = min(spectrum(levels, edges, side)) >= 0
    if expected is not None:
        assert positive == expected, (levels, edges)
    for permutation in (None, tuple(reversed(range(len(levels)))), order):
        assert ppt(levels, edges, permutation) == positive, (
            levels, edges, permutation, positive
        )


def check_small():
    """Exercise arbitrary crossing graphs, including singular intermediate buckets."""
    compare((), (), (), (), True)
    compare((1, 0, 1), ((0, 1), (1, 2)), (1,), (1, 0, 2), True)
    compare((Fraction(1, 2), Fraction(1, 3)), ((0, 1),), (1,), (1, 0), True)
    compare((Fraction(1, 2), Fraction(1, 3), Fraction(1, 10**30)),
            ((0, 1), (1, 2)), (1,), (0, 1, 2), False)
    rings = ((0, 1), (1, 2), (2, 3), (3, 0), (3, 4), (4, 5), (5, 6), (6, 3))
    compare([Fraction(1, 10)] * 7, rings, (0, 2, 4, 6), (3, 1, 5, 2, 4, 0, 6), True)
    compare([Fraction(1, 5)] * 7, rings, (0, 2, 4, 6), (3, 1, 5, 2, 4, 0, 6), False)

    rng = Random(622713)
    for n in range(2, 10):
        for test in range(60):
            vertices = rng.sample(range(n), n)
            left = vertices[:n // 2]
            right = vertices[n // 2:]
            edges = [(u, v) for u, v in product(left, right) if rng.randrange(3)]
            scale = (10, 25, 50)[test % 3]
            levels = [Fraction(rng.randrange(11), scale) for _ in vertices]
            compare(levels, edges, left, rng.sample(vertices, n))

    for edges, order in (
        (((0, 1), (1, 2), (2, 0)), None),
        (((0, 1), (1, 0)), None),
        (((0, 0),), None),
        (((0, 4),), None),
        ((), (0, 0, 2)),
        ((), (0, 1.0, 2)),
    ):
        try:
            ppt((0, 0, 0), edges, order)
        except ValueError:
            continue
        raise AssertionError(("Accepted invalid input", edges, order))


def check_strip():
    """Check a 3-by-100 strip without constructing its exponentially large spectrum."""
    height, width = 3, 100
    edges = []
    for column in range(width):
        for row in range(height):
            vertex = height * column + row
            if row + 1 < height:
                edges.append((vertex, vertex + 1))
            if column + 1 < width:
                edges.append((vertex, vertex + height))
    # Separable edge allocations at 2/5 support (2/5)^4 > 1/40 at degree four.
    levels = [Fraction(1, 40)] * (height * width)
    assert ppt(levels, edges)
    # Two adjacent unit coherences already give an entangled projection.
    levels[-2:] = [1, 1]
    assert not ppt(levels, edges)


if __name__ == "__main__":
    check_small()
    check_strip()
    print("Verified 486 exact spectra in three elimination orders and two 3-by-100 strips.")
