"""Scale bounds and witnesses for graph-indexed partial pinned observations."""

from collections.abc import Iterable
from dataclasses import dataclass
from typing import Literal

from boundary_network import Network
from pinned_double import _adjacency, minimum_doubled_top, realize_doubled
from pinned_equality import EqualityObstruction, find_allocations, realize_equality
from pinned_triple import minimum_tripled_top, realize_tripled
from two_port_pinned import _Builder


@dataclass(frozen=True, slots=True)
class GraphResult:
    """A minimum and witness, an inconclusive lower bound, or infeasibility."""

    status: Literal["certified", "inconclusive", "infeasible"]
    lower_bound: int | None = None
    network: Network | None = None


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
    edge_count = sum(map(len, adjacency)) // 2
    bound = _bound(vertices, edge_count, n, d)
    pairs = tuple((i, j) for i, row in enumerate(adjacency) for j in row if i < j)
    if bound == 2 and edge_count > vertices and n % 2:
        if 2 * d < minimum_doubled_top(vertices, pairs, n):
            bound = 3
    if bound == 3 and edge_count > vertices and n % 3:
        if 3 * d < minimum_tripled_top(vertices, pairs, n):
            bound = 4
    if (bound is not None and bound >= 3 and n % bound
            and bound ** (edge_count - vertices + 1) * d == n ** edge_count):
        if isinstance(find_allocations(vertices, pairs, bound, n), EqualityObstruction):
            return bound + 1
    return bound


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
    """Certify the minimum for trees, one cycle, scales two and three, and product bounds.

    Other feasible cases return the lower bound with inconclusive status. The witnesses
    use explicit chain tables and prescribe only the listed types of displays.
    """
    adjacency = _adjacency(vertices, edges)
    edge_count = sum(map(len, adjacency)) // 2
    scale = _bound(vertices, edge_count, n, d)
    if scale is None:
        return GraphResult("infeasible")
    rank = edge_count - vertices + 1
    pairs = tuple((i, j) for i, row in enumerate(adjacency) for j in row if i < j)
    if rank > 1 and scale == 2 and n % 2:
        doubled = realize_doubled(vertices, pairs, n, d)
        if doubled is not None:
            return GraphResult("certified", 2, doubled)
        scale = 3
    if rank > 1 and scale == 3 and n % 3:
        tripled = realize_tripled(vertices, pairs, n, d)
        if tripled is not None:
            return GraphResult("certified", 3, tripled)
        scale = 4
    if rank > 1 and n % scale:
        while n % scale:
            witness = realize_equality(vertices, pairs, scale, n, scale * d)
            if witness is not None:
                return GraphResult("certified", scale, witness)
            if scale ** rank * d > n ** edge_count:
                return GraphResult("inconclusive", scale)
            scale += 1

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
