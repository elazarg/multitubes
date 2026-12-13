"""Separability across a forest of crossing two-qubit amplitude factors."""

from collections.abc import Iterable, Sequence
from math import asinh, exp, hypot, isfinite, sqrt

Edge = tuple[int, int, complex]


def capacity(coherence: float, q: complex) -> float:
    """Largest residual coherence at the other endpoint of one separable edge."""
    if not 0 <= coherence <= 1 or not isfinite(abs(q)) or not q:
        raise ValueError("Require coherence in [0,1] and finite nonzero interaction.")
    if not coherence or q == 1:
        return 1.0
    if coherence == 1:
        return 0.0
    rest = (1 - coherence) * (1 + coherence)
    radius = abs(q)
    # The two singular values are reciprocal, with difference delta.
    delta = coherence / rest * abs(q - 1) * (abs(q - 1) / radius)
    return exp(-asinh(delta / 2))


def separable(coherences: Sequence[float], edges: Iterable[Edge]) -> bool:
    """Decide separability for the specified crossing forest, in floating point.

    Each edge (i,j,q) multiplies the pure amplitude by q when both bits are on.
    Supply only edges crossing the chosen cut. For a whole forest the same test
    decides full separability. Equality is separable in exact arithmetic. Use
    extra precision or analytic formulas near a threshold.
    """
    n = len(coherences)
    levels = list(coherences)
    if any(not 0 <= t <= 1 for t in levels):
        raise ValueError("Coherences must lie in [0,1].")
    neighbors: list[dict[int, complex]] = [{} for _ in levels]
    seen = set()
    for i, j, q in edges:
        pair = min(i, j), max(i, j)
        if not (0 <= i < n and 0 <= j < n) or i == j or pair in seen:
            raise ValueError("Expected a simple graph.")
        seen.add(pair)
        if not q or not isfinite(abs(q)):
            raise ValueError("Interactions must be finite and nonzero.")
        if q != 1 and levels[i] and levels[j]:
            neighbors[i][j] = neighbors[j][i] = q

    leaves = [i for i, row in enumerate(neighbors) if len(row) == 1]
    passed = True
    for i in leaves:
        if not neighbors[i]:
            continue
        j, q = neighbors[i].popitem()
        del neighbors[j][i]
        if len(neighbors[j]) == 1:
            leaves.append(j)
        if passed:
            limit = capacity(levels[i], q)
            if levels[j] > limit:
                passed = False
            else:
                levels[j] /= limit
    if any(neighbors):
        raise ValueError("The remaining crossing graph has a cycle.")
    return passed


def path_threshold(q: complex) -> float:
    """Largest uniform coherence for which paths of every finite length are separable."""
    if not q or not isfinite(abs(q)):
        raise ValueError("Expected a finite nonzero interaction.")
    half = abs(1 - q) / (2 * sqrt(abs(q)))
    return (1 / (hypot(1, half) + half)) ** 2


def first_entangled_path(t: float, q: complex) -> int | None:
    """Estimate the first entangled length, or None if all lengths pass.

    Uses constant storage. As for separable(), threshold comparisons are numerical.
    """
    if not 0 <= t <= 1:
        raise ValueError("Coherence must lie in [0,1].")
    if t <= path_threshold(q):
        return None
    level = t
    length = 1
    while True:
        limit = capacity(level, q)
        length += 1
        if t > limit:
            return length
        next_level = t / limit
        if next_level <= level:
            raise ArithmeticError("Precision insufficient near the path threshold.")
        level = next_level
