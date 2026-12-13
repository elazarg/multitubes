"""Decide equality in the graph product bound and construct pinned witnesses."""

from collections.abc import Iterable, Sequence
from dataclasses import dataclass
from math import gcd, prod

from boundary_network import Network
from pinned_double import _adjacency
from separator_budget import fold
from two_port_pinned import _Builder


@dataclass(frozen=True, slots=True)
class EqualityObstruction:
    """An induced vertex set with greater token demand than endpoint capacity."""

    vertices: tuple[int, ...]


def _basis(t: int, counts: Sequence[int]) -> list[tuple[int, list[int]]]:
    """Split t and the edge deficits into powers of pairwise coprime bases."""
    factors = [t] + [t // gcd(t, n) for n in counts]
    rows: dict[int, list[int]] = {}
    for i, value in enumerate(factors):
        if value > 1:
            if value not in rows:
                rows[value] = [0] * len(factors)
            rows[value][i] = 1
    parts = list(rows.items())
    while True:
        for i, (a, first) in enumerate(parts):
            for j in range(i):
                b, second = parts[j]
                common = gcd(a, b)
                if common > 1:
                    parts.pop(i)
                    parts.pop(j)
                    if a > common:
                        parts.append((a // common, first))
                    if b > common:
                        parts.append((b // common, second))
                    parts.append((common, [x + y for x, y in zip(first, second, strict=True)]))
                    break
            else:
                continue
            break
        else:
            return parts


def _counts(t: int, n: int | Sequence[int], size: int) -> tuple[int, ...]:
    counts = (n,) * size if isinstance(n, int) else tuple(n)
    if t < 1 or len(counts) != size or any(value < t for value in counts):
        raise ValueError("Expected one count per edge with 1 <= t <= n_e.")
    return counts


def _assign(
    edges: tuple[tuple[int, int], ...], demands: Sequence[int], capacities: Sequence[int]
) -> list[list[int]] | tuple[int, ...]:
    """Assign identical edge tokens to endpoints or return an overloaded induced set."""
    assigned: list[list[int]] = [[] for _ in capacities]
    for edge, (first, second) in enumerate(edges):
        for _ in range(demands[edge]):
            pending = [first, second]
            predecessor: dict[int, tuple[int, int] | None] = {first: None, second: None}
            for vertex in pending:
                if len(assigned[vertex]) < capacities[vertex]:
                    # Move tokens towards this free slot, leaving a slot for the new token.
                    while (step := predecessor[vertex]) is not None:
                        source, moved = step
                        assigned[vertex].append(moved)
                        assigned[source].remove(moved)
                        vertex = source
                    assigned[vertex].append(edge)
                    break
                for token in assigned[vertex]:
                    a, b = edges[token]
                    other = b if a == vertex else a
                    if other not in predecessor:
                        predecessor[other] = vertex, token
                        pending.append(other)
            else:
                # All reached vertices are full, and both ends of every token they
                # hold lie in this set. The additional unassigned token overloads it.
                return tuple(sorted(predecessor))
    return assigned


def find_allocations(
    vertices: int, edges: Iterable[tuple[int, int]], t: int, n: int | Sequence[int]
) -> tuple[tuple[int, int], ...] | EqualityObstruction:
    """Return endpoint divisors in input edge order or an induced-subgraph obstruction.

    Require a simple connected graph containing a cycle, with ports numbered from
    zero. Pass a common n or a sequence of n_e in input edge order, each at least t.
    """
    pairs = tuple(edges)
    _adjacency(vertices, pairs)
    if len(pairs) < vertices:
        raise ValueError("Expected a graph containing a cycle.")
    counts = _counts(t, n, len(pairs))
    divisors = [[1, 1] for _ in pairs]
    for base, (capacity, *demands) in _basis(t, counts):
        assignment = _assign(pairs, demands, [capacity] * vertices)
        if isinstance(assignment, tuple):
            return EqualityObstruction(assignment)
        for vertex, tokens in enumerate(assignment):
            for token in tokens:
                side = int(pairs[token][1] == vertex)
                divisors[token][side] *= base
    return tuple((first, second) for first, second in divisors)


def _remaining(budget: int, costs: Iterable[int]) -> int | None:
    free = budget - sum(costs)
    return free if free >= 0 else None


def equality_by_blocks(
    vertices: int, blocks: Iterable[Iterable[tuple[int, int]]], t: int, n: int | Sequence[int]
) -> bool:
    """Decide equality on a supplied block forest, using local assignments only.

    Counts follow the concatenated edge lists. Blocks need not be maximal.
    """
    groups = tuple(tuple(group) for group in blocks)
    edges = tuple(edge for group in groups for edge in group)
    _adjacency(vertices, edges)
    if len(edges) < vertices or not all(groups):
        raise ValueError("Expected a cycle and nonempty blocks.")
    counts = _counts(t, n, len(edges))
    ports = [tuple(dict.fromkeys(v for edge in group for v in edge)) for group in groups]
    local = []
    offsets = []
    offset = 0
    for group, sites in zip(groups, ports, strict=True):
        index = {v: i for i, v in enumerate(sites)}
        local.append(tuple((index[a], index[b]) for a, b in group))
        offsets.append(offset)
        offset += len(group)

    def feasible(capacity: int, demands: list[int]) -> bool:
        def cost(block: int, parent: int, children: dict[int, int]) -> int | None:
            start = offsets[block]
            needs = demands[start:start + len(local[block])]
            low, high = 0, capacity + 1
            while low < high:
                mid = (low + high) // 2
                limits = [mid if v == parent else children[v] for v in ports[block]]
                if isinstance(_assign(local[block], needs, limits), tuple):
                    low = mid + 1
                else:
                    high = mid
            return low if low <= capacity else None

        return fold([capacity] * vertices, ports, _remaining, cost)

    basis = _basis(t, counts)
    if not basis:
        return feasible(0, [0] * len(edges))
    return all(feasible(capacity, demands) for _, (capacity, *demands) in basis)


def realize_equality(
    vertices: int, edges: Iterable[tuple[int, int]], t: int, n: int | Sequence[int],
    top: int | None = None
) -> Network | None:
    """Construct a witness at the graph bound, optionally increasing its all-on count.

    Pinned counts are t at empty and singletons and t*n_e at edge e.
    Return None for an obstructed allocation or a requested top below the bound.
    The witness uses explicit chain tables.
    """
    pairs = tuple(edges)
    allocation = find_allocations(vertices, pairs, t, n)
    if isinstance(allocation, EqualityObstruction):
        return None
    counts = _counts(t, n, len(pairs))
    minimum = prod(counts) // t ** (len(pairs) - vertices)
    if top is not None and top < minimum:
        return None

    graph = _Builder()
    leftovers = [t] * vertices
    for _ in range(vertices):
        graph.chain(2)
    for (a, b), (first, second), value in zip(pairs, allocation, counts, strict=True):
        hidden_a, hidden_b = graph.chain(first), graph.chain(second)
        graph.wire(hidden_a, a)
        graph.wire(hidden_b, b)
        leftovers[a] //= first
        leftovers[b] //= second

        bonus = value * first * second // t - first * second
        if bonus:
            extra = graph.chain(bonus + 1)
            graph.wire(extra, a)
            graph.wire(extra, b)
            graph.wire(extra, hidden_a, level=first - 1)
            graph.wire(extra, hidden_b, level=second - 1)
    for port, leftover in enumerate(leftovers):
        graph.wire(graph.chain(leftover), port)

    if t > 1:
        empty = graph.chain(t)
        for port in range(vertices):
            graph.wire(port, empty, level=t - 1)

    if top is not None and top > minimum:
        extra = graph.chain(top - minimum + 1)
        for vertex in range(extra):
            graph.wire(extra, vertex, level=graph.sizes[vertex] - 1)

    return graph.network()
