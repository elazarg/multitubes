"""Recover the finest independent partition of a finite-chain port observation."""

from collections.abc import Callable, Hashable, Sequence
from functools import cache
from typing import TypeVar

from boundary_network import Edge, Network
from finite_observations import _cyclic_roots, _reachable


Port = TypeVar("Port", bound=Hashable)


def recover_partition(
    ports: Sequence[Port], count: Callable[[frozenset[Port]], int]
) -> tuple[tuple[Port, ...], ...]:
    """Recover the partition of distinct ports in order of first occurrence.

    The oracle counts equilibria with an identity loop at every port and the
    floor raised to the top of the port's chain at each queried port. The empty
    query counts all equilibria of the network with the added loops.

    The returned blocks give the finest product decomposition of the port
    displays, the display and deficit statuses, and the joint displays and
    original supplies. A forced port forms a singleton block. For k ports the
    algorithm uses O(k log(k + 1)) scalar count queries.
    """
    if len(set(ports)) != len(ports):
        raise ValueError("ports must be distinct")
    if not ports:
        return ()

    query = cache(count)
    total = query(frozenset())
    blocks: list[list[Port]] = []
    optional_blocks: list[list[Port]] = []

    for port in ports:
        top = query(frozenset((port,)))
        if top == total:
            blocks.append([port])
            continue

        def touches(start: int, stop: int) -> bool:
            group = frozenset(block[0] for block in optional_blocks[start:stop])
            return total * query(group | {port}) > top * query(group)

        if not optional_blocks or not touches(0, len(optional_blocks)):
            block = [port]
            blocks.append(block)
            optional_blocks.append(block)
            continue

        # Representatives lie in distinct components. One therefore matches.
        start, stop = 0, len(optional_blocks)
        while stop - start > 1:
            middle = (start + stop) // 2
            if touches(start, middle):
                stop = middle
            else:
                start = middle
        optional_blocks[start].append(port)

    return tuple(tuple(block) for block in blocks)


def structural_factors(
    network: Network, port_count: int
) -> tuple[tuple[tuple[int, ...], Network], ...]:
    """Split a finite-chain network, including any factors without ports.

    Each factor gives its original vertex indices in ascending order and its
    induced network with floors raised to the original least fixed point.
    Intersect the index tuples with the first `port_count` indices to read
    the finest independent partition. As in the original network, add
    identity loops at the factor's ports before counting pinned extensions.
    The extended equilibria of the factors in product recover the original
    observation counts, with portless factors giving scalar multipliers.
    The work is linear in the expanded threshold graph and input tables.
    """
    vertex_count = len(network.sizes)
    if not 0 <= port_count <= vertex_count:
        raise ValueError("port count must be within the vertex count")

    offsets = [0]
    for size in network.sizes:
        offsets.append(offsets[-1] + size - 1)
    forward: list[list[int]] = [[] for _ in range(offsets[-1])]
    seeds = [offsets[v] + floor - 1 for v, floor in enumerate(network.floors) if floor]
    for vertex in range(vertex_count):
        for bit in range(offsets[vertex] + 1, offsets[vertex + 1]):
            forward[bit].append(bit - 1)
    # A jump to the table value reaches every lower threshold by descent.
    for edge in network.edges:
        source, target = offsets[edge.source], offsets[edge.target]
        if edge.table[0]:
            seeds.append(target + edge.table[0] - 1)
        for level in range(1, len(edge.table)):
            image = edge.table[level]
            if image > edge.table[level - 1]:
                forward[source + level - 1].append(target + image - 1)

    forced = _reachable(forward, seeds)
    floors = tuple(sum(forced[offsets[v]:offsets[v + 1]]) for v in range(vertex_count))

    # Use only optional thresholds and add port loops for pinned extensions.
    forward = [[] for _ in forward]
    reverse: list[list[int]] = [[] for _ in forward]
    for vertex in range(vertex_count):
        for bit in range(offsets[vertex] + floors[vertex] + 1, offsets[vertex + 1]):
            forward[bit].append(bit - 1)
    for edge in network.edges:
        source, target = offsets[edge.source], offsets[edge.target]
        trigger = floors[edge.source] + 1
        for level in range(floors[edge.target] + 1, edge.table[-1] + 1):
            while edge.table[trigger] < level:
                trigger += 1
            forward[source + trigger - 1].append(target + level - 1)
    for port in range(port_count):
        for bit in range(offsets[port] + floors[port], offsets[port + 1]):
            forward[bit].append(bit)
    for source, targets in enumerate(forward):
        for target in targets:
            reverse[target].append(source)
    roots = _cyclic_roots(forward, reverse)
    from_cycle = _reachable(forward, roots)
    to_cycle = _reachable(reverse, roots)

    # Each retained weak component is closed under paths between cyclic SCCs.
    components = [-1] * len(forward)
    for root in range(len(forward)):
        if components[root] >= 0 or not (from_cycle[root] and to_cycle[root]):
            continue
        components[root] = root
        pending = [root]
        while pending:
            bit = pending.pop()
            for neighbors in (forward[bit], reverse[bit]):
                for neighbor in neighbors:
                    if components[neighbor] < 0 and from_cycle[neighbor] and to_cycle[neighbor]:
                        components[neighbor] = root
                        pending.append(neighbor)

    membership = [None] * vertex_count
    local_index = [0] * vertex_count
    members: dict[int, list[int]] = {}
    for vertex in range(vertex_count):
        component = next((components[bit] for bit in range(offsets[vertex], offsets[vertex + 1])
                          if components[bit] >= 0), None)
        if component is None:
            if vertex >= port_count:
                continue
            component = -1 - vertex
        membership[vertex] = component
        vertices = members.setdefault(component, [])
        local_index[vertex] = len(vertices)
        vertices.append(vertex)

    factor_edges: dict[int, list[Edge]] = {component: [] for component in members}
    for edge in network.edges:
        component = membership[edge.source]
        if component is not None and component == membership[edge.target]:
            factor_edges[component].append(
                Edge(local_index[edge.source], local_index[edge.target], edge.table)
            )
    return tuple(
        (tuple(vertices), Network(tuple(network.sizes[v] for v in vertices),
                                   tuple(floors[v] for v in vertices),
                                   tuple(factor_edges[component])))
        for component, vertices in members.items()
    )
