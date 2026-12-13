"""Exact separability and product-state sampling on complete bipartite CZ graphs."""

from collections.abc import Callable, Sequence
from fractions import Fraction
from math import prod
from random import randrange

Flip = Callable[[Fraction], bool]


def _levels(values: Sequence[Fraction | int]) -> tuple[Fraction, ...]:
    levels = tuple(map(Fraction, values))
    if not levels or any(not 0 <= t <= 1 for t in levels):
        raise ValueError("Supply a nonempty color with all coherences in [0, 1].")
    return levels


def _parities(values: Sequence[Fraction]) -> tuple[Fraction, Fraction]:
    """Sum even and odd subset products, allowing signed inputs."""
    even, odd = Fraction(1), Fraction(0)
    for t in values:
        even, odd = even + t * odd, odd + t * even
    return even, odd


def _margin(left: tuple[Fraction, Fraction], right: tuple[Fraction, Fraction]) -> Fraction:
    a, b = left
    c, d = right
    return a * c - b * c - a * d - b * d


def separable(left: Sequence[Fraction | int], right: Sequence[Fraction | int]) -> bool:
    """Decide full separability in linearly many exact arithmetic operations."""
    return _margin(_parities(_levels(left)), _parities(_levels(right))) >= 0


def _coin(p: Fraction) -> bool:
    return randrange(p.denominator) < p.numerator


def _initial(levels: tuple[Fraction, ...], flip: Flip) -> tuple[int, ...]:
    """Sample the even subset sum on signs, divided by the number of signs."""
    bias = 1 if flip(Fraction(1, 2)) else -1
    return tuple(1 if flip((1 + bias * t) / 2) else -1 for t in levels)


def _axes(levels: tuple[Fraction, ...], parity: int, flip: Flip) -> tuple[str, int]:
    """Sample a subset of fixed parity proportionally to its coherence product."""
    suffix = [(Fraction(1), Fraction(0))]
    for t in reversed(levels):
        even, odd = suffix[-1]
        suffix.append((even + t * odd, odd + t * even))
    axes = []
    for t in levels:
        total = suffix.pop()[parity]
        chosen = flip(t * suffix[-1][1 - parity] / total)
        axes.append("Y" if chosen else "Z")
        if chosen:
            parity = 1 - parity
    return "".join(axes), (-1) ** (axes.count("Y") // 2)


def _signs(count: int, target: int, flip: Flip) -> tuple[int, ...]:
    """Sample fair signs conditional on their product."""
    first = tuple(1 if flip(Fraction(1, 2)) else -1 for _ in range(count - 1))
    return (*first, target * prod(first))


def sample_product(
    left: Sequence[Fraction | int], right: Sequence[Fraction | int], flip: Flip = _coin
) -> tuple[str, tuple[int, ...]]:
    """Draw one product of Pauli eigenstates from an exact separable decomposition.

    Return the Pauli axes and their eigenvalues in left then right order.
    Each call flip(p) must independently return True with probability p.
    The default uses exact integer sampling. Reject entangled inputs.
    """
    a, b = _levels(left), _levels(right)
    ea, oa = _parities(a)
    eb, ob = _parities(b)
    if _margin((ea, oa), (eb, ob)) < 0:
        raise ValueError("The state is entangled.")
    z, w = _initial(a, flip), _initial(b, flip)
    ez, oz = _parities(tuple(t * s for t, s in zip(a, z)))
    ew, ow = _parities(tuple(t * s for t, s in zip(b, w)))
    total = ez * ew
    first, second = abs(oz) * eb, ea * abs(ow)
    if flip(first / total):
        axes, phase = _axes(b, 0, flip)
        target = phase if oz > 0 else -phase
        return "X" * len(a) + axes, z + _signs(len(b), target, flip)
    total -= first
    if flip(second / total):
        axes, phase = _axes(a, 0, flip)
        target = phase if ow > 0 else -phase
        return axes + "X" * len(b), _signs(len(a), target, flip) + w
    total -= second
    if flip(oa * ob / total):
        axes_a, phase_a = _axes(a, 1, flip)
        axes_b, phase_b = _axes(b, 1, flip)
        return axes_a + axes_b, _signs(len(a) + len(b), phase_a * phase_b, flip)
    return "X" * (len(a) + len(b)), z + w
