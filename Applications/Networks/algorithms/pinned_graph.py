"""Scale bounds and witnesses for graph-indexed partial pinned observations."""

from collections.abc import Iterable
from dataclasses import dataclass
from typing import Literal

from boundary_network import Network
from two_port_pinned import _Builder


@dataclass(frozen=True, slots=True)
class GraphResult:
    """A minimum and witness, an inconclusive lower bound, or infeasibility."""

    status: Literal["certified", "inconclusive", "infeasible"]
    lower_bound: int | None = None
    network: Network | None = None


def _adjacency(vertices: int, edges: Iterable[tuple[int, int]]) -> list[set[int]]:
    if vertices < 3:
        raise ValueError("Expected at least three ports.")
    adjacency: list[set[int]] = [set() for _ in range(vertices)]
    for a, b in edges:
        if not (0 <= a < vertices and 0 <= b < vertices) or a == b or b in adjacency[a]:
            raise ValueError("Expected a simple graph on the given ports.")
        adjacency[a].add(b)
        adjacency[b].add(a)

    reached = {0}
    queue = [0]
    for vertex in queue:
        unseen = adjacency[vertex] - reached
        queue.extend(unseen)
        reached.update(unseen)
    if len(reached) != vertices:
        raise ValueError("Expected a connected graph.")
    return adjacency


def _bound(vertices: int, edges: int, n: int, d: int) -> int | None:
    if n < 1 or d < 1:
        raise ValueError("Expected positive edge and top counts.")
    if d < n ** (vertices - 1):
        return None
    rank = edges - vertices + 1
    if rank == 0:
        return 1
    power = n ** edges
    # The spanning tree bound makes n an upper endpoint for this search.
    lo, hi = 1, n
    while lo < hi:
        candidate = (lo + hi) // 2
        if candidate ** rank * d >= power:
            hi = candidate
        else:
            lo = candidate + 1
    return lo


def scale_lower_bound(
    vertices: int, edges: Iterable[tuple[int, int]], n: int, d: int
) -> int | None:
    """Bound the multiplier for counts 1 at empty and singletons, n at edges, d at top.

    Ports are numbered from zero. Return None when the spanning tree bound fails.
    """
    adjacency = _adjacency(vertices, edges)
    return _bound(vertices, sum(map(len, adjacency)) // 2, n, d)


def _successors(adjacency: list[set[int]]) -> list[int]:
    """Orient each tree branch towards the cycle and orient the cycle consistently."""
    remaining = [neighbors.copy() for neighbors in adjacency]
    leaves = [vertex for vertex, neighbors in enumerate(remaining) if len(neighbors) == 1]
    successors = [-1] * len(remaining)
    for vertex in leaves:
        neighbor = remaining[vertex].pop()
        successors[vertex] = neighbor
        remaining[neighbor].remove(vertex)
        if len(remaining[neighbor]) == 1:
            leaves.append(neighbor)

    start = next(vertex for vertex, target in enumerate(successors) if target < 0)
    vertex, neighbor = start, min(remaining[start])
    while successors[vertex] < 0:
        successors[vertex] = neighbor
        vertex, neighbor = neighbor, next(iter(remaining[neighbor] - {vertex}))
    return successors


def certify_minimum(
    vertices: int, edges: Iterable[tuple[int, int]], n: int, d: int
) -> GraphResult:
    """Certify the minimum for trees, unicyclic graphs, and the divisibility case.

    Other feasible cases return the lower bound with inconclusive status. The witnesses
    use explicit chain tables and prescribe only the listed types of displays.
    """
    adjacency = _adjacency(vertices, edges)
    edge_count = sum(map(len, adjacency)) // 2
    scale = _bound(vertices, edge_count, n, d)
    if scale is None:
        return GraphResult("infeasible")
    rank = edge_count - vertices + 1
    if rank > 1 and n % scale:
        return GraphResult("inconclusive", scale)

    graph = _Builder()
    for _ in adjacency:
        graph.chain(2)

    if rank == 1:
        for port, successor in enumerate(_successors(adjacency)):
            private = graph.chain(n)
            graph.wire(private, port)
            graph.wire(private, successor, threshold=scale)
        top = n ** vertices
    else:
        for port in range(vertices):
            graph.wire(graph.chain(scale), port)
        edge_size = n // scale
        for a, neighbors in enumerate(adjacency):
            for b in sorted(neighbors):
                if a < b:
                    hidden = graph.chain(edge_size)
                    graph.wire(hidden, a)
                    graph.wire(hidden, b)
        top = scale ** vertices * edge_size ** edge_count

    if scale > 1:
        empty = graph.chain(scale)
        for port in range(vertices):
            graph.wire(port, empty, level=scale - 1)

    slack = scale * d - top
    if slack:
        extra = graph.chain(slack + 1)
        for vertex in range(extra):
            graph.wire(extra, vertex, level=graph.sizes[vertex] - 1)

    return GraphResult("certified", scale, graph.network())
