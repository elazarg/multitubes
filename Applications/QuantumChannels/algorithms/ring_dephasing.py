"""Exact full separability for independently dephased bipartite cactus graph states."""

from collections.abc import Iterable, Sequence
from fractions import Fraction
from math import prod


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


def _levels(coherences: Sequence[Fraction | int]) -> tuple[Fraction, ...]:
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


def separable_cactus(
    coherences: Sequence[Fraction | int], blocks: Iterable[Sequence[int]]
) -> bool:
    """Decide full separability for a bipartite cactus with edge interaction -1.

    Supply each edge as a pair of vertices and each even cycle as its vertices
    in cyclic order. Blocks may arrive in any order. Vertex indices refer to
    the coherence sequence, which may also include isolated vertices. The
    block-vertex incidence graph must be a forest. The test takes a linear
    number of operations in the exact rational arithmetic model.
    """
    levels = _levels(coherences)
    n = len(levels)
    block_vertices = tuple(tuple(block) for block in blocks)
    incidence: list[list[int]] = [[] for _ in range(n + len(block_vertices))]
    for node, vertices in enumerate(block_vertices, start=n):
        if len(vertices) < 2 or len(vertices) % 2:
            raise ValueError("Expected edge blocks or even cycle blocks.")
        if any(type(vertex) is not int or not 0 <= vertex < n for vertex in vertices):
            raise ValueError("Block vertices must be valid vertex indices.")
        if len(set(vertices)) != len(vertices):
            raise ValueError("A vertex may occur only once within a block.")
        for vertex in vertices:
            incidence[node].append(vertex)
            incidence[vertex].append(node)

    parent = [-2] * len(incidence)
    order = []
    for root in range(n):
        if parent[root] != -2:
            continue
        parent[root] = -1
        pending = [root]
        for node in pending:
            order.append(node)
            for neighbor in incidence[node]:
                if neighbor == parent[node]:
                    continue
                if parent[neighbor] != -2:
                    raise ValueError("The block-vertex incidence graph must be a forest.")
                parent[neighbor] = node
                pending.append(neighbor)

    residuals = list(levels)
    capacities = [Fraction(1)] * len(block_vertices)
    for node in reversed(order):
        if node < n:
            if levels[node]:
                available = prod(capacities[child - n] for child in incidence[node]
                                 if child != parent[node])
                if levels[node] > available:
                    return False
                residuals[node] /= available
            continue

        vertices = block_vertices[node - n]
        split = vertices.index(parent[node])
        children = tuple(residuals[v] for v in vertices[split + 1:] + vertices[:split])
        if len(children) == 1:
            capacity = _path_capacity(children)
        else:
            capacity = _ring_capacity(children)
            if capacity is None:
                return False
        capacities[node - n] = capacity
    return True
