"""Exact scale-two top counts for graph-indexed pinned observations."""

from collections.abc import Iterable
from math import prod

from boundary_network import Network
from two_port_pinned import _Builder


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


def _reverse_improving_path(outgoing: list[set[int]]) -> bool:
    """Move one unit of outdegree along a path to an endpoint of smaller outdegree."""
    for start, neighbors in enumerate(outgoing):
        if len(neighbors) < 2:
            continue
        queue = [start]
        previous = {start: start}
        for vertex in queue:
            if len(outgoing[vertex]) <= len(neighbors) - 2:
                while vertex != start:
                    source = previous[vertex]
                    outgoing[source].remove(vertex)
                    outgoing[vertex].add(source)
                    vertex = source
                return True
            for target in sorted(outgoing[vertex]):
                if target not in previous:
                    previous[target] = vertex
                    queue.append(target)
    return False


def _balanced_orientation(
    vertices: int, edges: Iterable[tuple[int, int]], n: int, scale: int
) -> tuple[list[set[int]], int]:
    adjacency = _adjacency(vertices, edges)
    if n < scale:
        raise ValueError("Expected an edge count at least as large as the scale.")
    if sum(map(len, adjacency)) < 2 * vertices:
        raise ValueError("Expected a graph with a cycle.")

    outgoing = [{target for target in neighbors if source < target}
                for source, neighbors in enumerate(adjacency)]
    while _reverse_improving_path(outgoing):
        # The sum of squared outdegrees strictly decreases at every step.
        pass
    low, remainder = divmod(n, scale)
    return outgoing, prod(
        (scale - remainder) * low ** len(row) + remainder * (low + 1) ** len(row)
        for row in outgoing
    )


def minimum_doubled_top(vertices: int, edges: Iterable[tuple[int, int]], n: int) -> int:
    """Return the minimum top count with empty and singles 2 and edge counts 2*n.

    The graph must be connected and contain a cycle. Require n >= 2.
    This calculation does not construct the network.
    """
    _, minimum = _balanced_orientation(vertices, edges, n, 2)
    return minimum


def realize_doubled(
    vertices: int, edges: Iterable[tuple[int, int]], n: int, d: int | None = None
) -> Network | None:
    """Construct a witness attaining the minimum top count or the requested top 2*d.

    With d omitted, return the minimum witness. Return None when 2*d is too small.
    The witness uses explicit chain tables.
    """
    return _realize_balanced(vertices, edges, n, 2, d)


def _realize_balanced(
    vertices: int, edges: Iterable[tuple[int, int]], n: int, scale: int, d: int | None
) -> Network | None:
    if d is not None and d < 1:
        raise ValueError("Expected a positive top count before scaling.")
    outgoing, minimum = _balanced_orientation(vertices, edges, n, scale)
    slack = 0 if d is None else scale * d - minimum
    if slack < 0:
        return None

    graph = _Builder()
    for _ in range(vertices):
        graph.chain(2)
    private = [graph.chain(scale) for _ in range(vertices)]
    for port, bit in enumerate(private):
        graph.wire(bit, port)

    low, remainder = divmod(n, scale)
    high = low + bool(remainder)
    for source, targets in enumerate(outgoing):
        for target in sorted(targets):
            chain = graph.chain(high)
            graph.wire(chain, source)
            graph.wire(chain, target)
            if remainder:
                graph.wire(chain, private[source], threshold=low, level=scale - remainder)

    empty = graph.chain(scale)
    for port in range(vertices):
        graph.wire(port, empty, level=scale - 1)

    if slack:
        extra = graph.chain(slack + 1)
        for vertex in range(extra):
            graph.wire(extra, vertex, level=graph.sizes[vertex] - 1)

    return graph.network()
