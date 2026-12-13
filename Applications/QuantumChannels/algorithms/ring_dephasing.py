"""Exact separability for dephased forests of edge, ring and domino blocks."""

import sys
from collections.abc import Iterable, Sequence
from fractions import Fraction
from math import isfinite, prod
from pathlib import Path

if __package__:
    from .domino_dephasing import EDGES as DOMINO_EDGES
    from .forest_dephasing import Edge, capacity
else:
    from domino_dephasing import EDGES as DOMINO_EDGES
    from forest_dephasing import Edge, capacity

_NETWORKS = Path(__file__).resolve().parents[2] / "Networks" / "algorithms"
if str(_NETWORKS) not in sys.path:
    sys.path.insert(0, str(_NETWORKS))

from separator_budget import fold


_Matrix = tuple[Fraction, Fraction, Fraction, Fraction]
_IDENTITY: _Matrix = Fraction(1), Fraction(0), Fraction(0), Fraction(1)


def _multiply(left: _Matrix, right: _Matrix) -> _Matrix:
    a, b, c, d = left
    e, f, g, h = right
    return a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h


def _transfer(level: Fraction) -> _Matrix:
    one = Fraction(1)
    return one, -level, one, level


def _path_passes(levels: Sequence[Fraction]) -> bool:
    # A zero coherence cuts the path. Check all prefixes of each positive run.
    previous, current = Fraction(1), Fraction(1)
    for level in levels:
        if not level:
            previous, current = Fraction(1), Fraction(1)
            continue
        previous, current = current, (1 + level) * current - 2 * level * previous
        if current < 0:
            return False
    return True


def _levels(coherences: Sequence[Fraction | int | float]) -> tuple[Fraction, ...]:
    levels = tuple(map(Fraction, coherences))
    if any(not 0 <= level <= 1 for level in levels):
        raise ValueError("Coherences must lie in [0, 1].")
    return levels


def separable(coherences: Sequence[Fraction | int]) -> bool:
    """Decide full separability for an even ring of at least four qubits.

    Each amplitude edge contributes a factor of -1 when both bits are on.
    Vertex coherences must be in [0, 1]. The test uses O(n) exact rational
    arithmetic operations, including at equality and zero coherences.
    """
    levels = _levels(coherences)
    n = len(levels)
    if n < 4 or n % 2:
        raise ValueError("Expected an even ring with at least four vertices.")
    if 0 in levels:
        split = levels.index(0)
        return _path_passes(levels[split + 1:] + levels[:split])

    matrices = [_transfer(level) for level in levels]
    prefix = [_IDENTITY]
    for matrix in matrices:
        combined = _multiply(prefix[-1], matrix)
        prefix.append(combined)
        if len(prefix) <= n and combined[0] + combined[1] < 0:
            return False
    if prefix[-1][0] + prefix[-1][3] < 0:
        return False

    suffix = [_IDENTITY] * (n + 1)
    for i in range(n - 1, 0, -1):
        suffix[i] = _multiply(matrices[i], suffix[i + 1])

    # The prefix scan checked the path deleting the last vertex. Each
    # subsequent path drops the first vertex and appends a new last vertex.
    for i in range(n - 1):
        a, b, _, _ = _multiply(suffix[i + 1], prefix[i])
        if a + b < 0:
            return False
    return True


def edge_allocation(coherences: Sequence[Fraction | int]) -> tuple[Fraction, ...] | None:
    """Split positive coherences into separable edge states on an even ring.

    Return outgoing shares x[i]. The incoming share at i is t[i]/x[i].
    None means that some cyclic repetition fails the color PPT test, even
    if a single period passes. The construction uses rational arithmetic.
    """
    levels = _levels(coherences)
    if not all(levels):
        raise ValueError("Edge allocation requires positive coherences.")
    if not separable(levels):
        return None
    matrix = _IDENTITY
    for t in levels:
        matrix = _multiply(matrix, _transfer(t))
    a, b, c, d = matrix
    if (a + d)**2 < 4 * (a * d - b * c):
        return None
    # The midpoint of the two fixed points is rational even if neither root is.
    last = (a - d) / (2 * c)
    x = last
    shares = []
    for t in levels[:-1]:
        x = t * (1 + x) / (1 - x)
        shares.append(x)
    return (*shares, last)


def _path_capacity(levels: Iterable[Fraction]) -> Fraction:
    """Return the capacity at an attached vertex, reading leaves first."""
    capacity = Fraction(1)
    for level in levels:
        capacity = (capacity - level) / (capacity + level)
    return capacity


def _ring_capacity(levels: tuple[Fraction, ...]) -> Fraction | None:
    """Return the missing vertex's capacity, or None if its deletion path fails."""
    if not _path_passes(levels):
        return None
    if 0 in levels:
        first_zero = levels.index(0)
        last_zero = next(i for i in range(len(levels) - 1, -1, -1) if not levels[i])
        return _path_capacity(reversed(levels[:first_zero])) * _path_capacity(
            levels[last_zero + 1:]
        )

    matrix = _IDENTITY
    for level in levels:
        matrix = _multiply(matrix, _transfer(level))
    a, b, c, d = matrix
    # The ring sum at coherence x is trace(T(x) M) = (a + b) - x(c - d).
    # The positive deletion path passes, so flipping its endpoint signs
    # gives the strictly positive sum c - d.
    return min(Fraction(1), (a + b) / (c - d))


def _domino_capacity(levels: Sequence[Fraction], parent: int) -> Fraction | None:
    """Minimize the deletion-spectrum ratios at the missing domino vertex."""
    edges = tuple((1 << u) | (1 << v) for u, v in DOMINO_EDGES)
    spectrum = []
    for support in range(64):
        parity = (support.bit_count() + sum(support & edge == edge for edge in edges)) % 2
        t = prod((level for v, level in enumerate(levels) if support & (1 << v)),
                 start=Fraction(1))
        spectrum.append(-t if parity else t)
    # The parent's coherence is zero here. Transforming the signed support
    # coefficients gives every deletion eigenvalue, repeated for its two signs.
    for bit in range(6):
        half = 1 << bit
        for start in range(0, 64, 2 * half):
            for i in range(start, start + half):
                a, b = spectrum[i], spectrum[i + half]
                spectrum[i], spectrum[i + half] = a + b, a - b
    if min(spectrum) < 0:
        return None

    neighbors = sum(edge ^ (1 << parent) for edge in edges if edge & (1 << parent))
    ratios = (a / spectrum[sign ^ neighbors] for sign, a in enumerate(spectrum)
              if spectrum[sign ^ neighbors] > 0)
    return min(Fraction(1), min(ratios, default=Fraction(1)))


def separable_cactus(
    coherences: Sequence[Fraction | int],
    blocks: Iterable[Sequence[int]],
    dominoes: Iterable[Sequence[int]] = (),
) -> bool:
    """Decide full separability for a forest of CZ blocks glued at single vertices.

    Supply each edge as a pair of vertices and each even cycle as its vertices
    in cyclic order. Supply each domino as u, v, a, b, c, d, with squares
    u-a-b-v-u and u-c-d-v-u sharing u-v. Vertex indices refer to the coherence
    sequence, which may also include isolated vertices. The block-vertex
    incidence graph must be a forest. The test uses a linear number of exact
    rational arithmetic operations.
    """
    return separable_mixed(coherences, blocks, dominoes)


def separable_mixed(
    coherences: Sequence[Fraction | int | float],
    blocks: Iterable[Sequence[int]],
    dominoes: Iterable[Sequence[int]] = (),
    interactions: Iterable[Edge] = (),
) -> bool:
    """Allow additional complex pair blocks (i, j, q) in a CZ block forest.

    The pair contributes q to the amplitude if both bits are on. Capacities
    of these additional edges use floating point, so answers near a threshold
    require separate verification. Supply CZ edges in blocks for exact arithmetic.
    """
    levels = _levels(coherences)
    pairs = tuple(interactions)
    if any(not q or not isfinite(abs(q)) for _, _, q in pairs):
        raise ValueError("Interactions must be finite and nonzero.")
    block_vertices = tuple(tuple(block) for block in blocks)
    domino_vertices = tuple(tuple(block) for block in dominoes)
    if any(len(vertices) < 2 or len(vertices) % 2 for vertices in block_vertices):
        raise ValueError("Expected edge blocks or even cycle blocks.")
    if any(len(vertices) != 6 for vertices in domino_vertices):
        raise ValueError("Each domino block must list six vertices.")
    cz = block_vertices + domino_vertices
    all_blocks = cz + tuple((i, j) for i, j, _ in pairs)

    def remaining(budget: Fraction, costs: Iterable[Fraction]) -> Fraction | None:
        if not budget:
            return budget
        available = prod(costs, start=Fraction(1))
        return budget / available if budget <= available else None

    def cost(index: int, parent: int, residuals: dict[int, Fraction]) -> Fraction | None:
        vertices = all_blocks[index]
        split = vertices.index(parent)
        if index >= len(cz):
            child, = residuals.values()
            return Fraction(capacity(float(child), pairs[index - len(cz)][2]))
        if index >= len(block_vertices):
            local = tuple(residuals.get(v, Fraction(0)) for v in vertices)
            return _domino_capacity(local, split)
        children = tuple(residuals[v] for v in vertices[split + 1:] + vertices[:split])
        if len(children) == 1:
            return _path_capacity(children)
        return _ring_capacity(children)

    return fold(levels, all_blocks, remaining, cost)
