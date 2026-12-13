"""Exact signed product-basis expansion for two CZ squares sharing an edge."""

from collections.abc import Sequence
from fractions import Fraction
from math import prod


# The vertex order is u, v, a, b, c, d.
EDGES = ((0, 1), (0, 2), (2, 3), (3, 1), (0, 4), (4, 5), (5, 1))
FULL = (1 << 6) - 1
_U, _V, _A, _B, _C, _D = (1 << vertex for vertex in range(6))
_SQUARE_SPLITS = (
    (_U | _B, _V | _A, _C, _D),
    (_U | _D, _V | _C, _A, _B),
)
_NEIGHBORS = tuple(sum(1 << v for edge in EDGES if u in edge for v in edge if u != v)
                   for u in range(6))
_EDGE_MASKS = tuple((1 << u) | (1 << v) for u, v in EDGES)


def _sign(support: int) -> int:
    exponent = support.bit_count() + sum(support & edge == edge for edge in _EDGE_MASKS)
    return (-1) ** exponent


def _components(support: int) -> list[tuple[int, int]]:
    """Give the component masks and their ordinary projector signs."""
    terms = []
    while support:
        component = support & -support
        while True:
            expanded = component
            for vertex, neighbors in enumerate(_NEIGHBORS):
                if component & (1 << vertex):
                    expanded |= neighbors & support
            if component == expanded:
                break
            component = expanded
        terms.append((component, 1))
        support ^= component
    return terms


def product_factors(support: int) -> tuple[tuple[int, int], ...]:
    """Give the factors I + sign K_mask used at one support."""
    if not 0 <= support <= FULL:
        raise ValueError("Expected a six-vertex support mask.")
    if support != FULL:
        for left, right, left_tail, right_tail in _SQUARE_SPLITS:
            square = left | right
            if support & square == square:
                left |= support & left_tail
                right |= support & right_tail
                return (left, -_sign(left)), (right, -_sign(right))
    return tuple(_components(support))


def _terms(support: int) -> list[tuple[int, int]]:
    terms = [(0, 1)]
    for block, sign in product_factors(support):
        terms += [(mask | block, coefficient * sign) for mask, coefficient in terms]
    return terms


def coefficients(coherences: Sequence[Fraction | int]) -> tuple[Fraction, ...]:
    """Return the exact product-basis coefficients indexed by support mask.

    The basis term at a mask is the product of the factors returned by
    `product_factors`. The sum of the weighted basis terms equals 64 times
    the dephased density matrix, including when a coefficient is negative.
    """
    levels = tuple(map(Fraction, coherences))
    if len(levels) != 6 or any(not 0 <= level <= 1 for level in levels):
        raise ValueError("Expected six coherences in [0, 1].")
    weights = [prod((t for v, t in enumerate(levels) if support & (1 << v)), start=Fraction(1))
               for support in range(FULL + 1)]
    for support in range(FULL, 0, -1):
        terms = _terms(support)
        # The last term is K_support with coefficient one.
        for mask, sign in terms[:-1]:
            weights[mask] -= sign * weights[support]
    return tuple(weights)
