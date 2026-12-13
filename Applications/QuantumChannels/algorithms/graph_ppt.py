"""Exact partial-transpose positivity on bipartite CZ crossing graphs."""

from collections.abc import Iterable, Sequence
from fractions import Fraction


def ppt(
    coherences: Sequence[Fraction | int],
    edges: Iterable[tuple[int, int]],
    order: Sequence[int] | None = None,
) -> bool:
    """Decide PPT for the cut whose CZ edges are supplied in `edges`.

    Each edge crosses the cut and contributes an amplitude factor of -1
    when both endpoint bits are on. The edges must form a simple bipartite
    graph, including any edges incident to a fully dephased vertex.
    Supply an elimination order as a permutation of the vertex indices,
    or omit it to eliminate in vertex index order. At induced width w
    the test uses O((n + m)(w + 1)2^w) exact arithmetic operations.
    """
    levels = tuple(map(Fraction, coherences))
    n = len(levels)
    if any(not 0 <= level <= 1 for level in levels):
        raise ValueError("Coherences must lie in [0, 1].")
    vertices = tuple(range(n) if order is None else order)
    if (len(vertices) != n or any(type(vertex) is not int for vertex in vertices)
            or set(vertices) != set(range(n))):
        raise ValueError("The elimination order must be a vertex permutation.")
    position = [0] * n
    for i, vertex in enumerate(vertices):
        position[vertex] = i

    adjacency: list[set[int]] = [set() for _ in levels]
    for u, v in edges:
        if type(u) is not int or type(v) is not int or not (0 <= u < n and 0 <= v < n):
            raise ValueError("Edges must use valid vertex indices.")
        if u == v or v in adjacency[u]:
            raise ValueError("Expected a simple crossing graph.")
        adjacency[u].add(v)
        adjacency[v].add(u)
    colors = [-1] * n
    for root in vertices:
        if colors[root] >= 0:
            continue
        colors[root] = 0
        pending = [root]
        for vertex in pending:
            for neighbor in adjacency[vertex]:
                if colors[neighbor] < 0:
                    colors[neighbor] = 1 - colors[vertex]
                    pending.append(neighbor)
                elif colors[neighbor] == colors[vertex]:
                    raise ValueError("The crossing graph must be bipartite.")

    buckets: list[list[tuple[tuple[int, ...], list[Fraction]]]] = [[] for _ in levels]
    for vertex in vertices:
        level = levels[vertex]
        if not level:
            continue
        later = {v for v in adjacency[vertex] if levels[v] and position[v] > position[vertex]}
        boundary = later.copy()
        for fields, _ in buckets[vertex]:
            boundary.update(fields[1:])
        scope = tuple(sorted(boundary, key=position.__getitem__))
        bit = {v: 1 << i for i, v in enumerate(scope)}
        edge_mask = sum(bit[v] for v in later)
        children = [(tuple(bit[v] for v in fields[1:]), table)
                    for fields, table in buckets[vertex]]
        table = []
        for assignment in range(1 << len(scope)):
            off = Fraction(1)
            on = level if (assignment & edge_mask).bit_count() % 2 else -level
            for masks, factor in children:
                # The child's first field is this vertex, encoded in bit zero.
                index = sum(1 << i for i, mask in enumerate(masks, 1) if assignment & mask)
                off *= factor[index]
                on *= factor[index + 1]
            table.append(off + on)
        buckets[vertex].clear()

        # Strict positivity is required when the bucket still has a boundary.
        if table[0] < 0 or (scope and table[0] == 0):
            return False
        if scope:
            buckets[scope[0]].append((scope, table))
    return True
