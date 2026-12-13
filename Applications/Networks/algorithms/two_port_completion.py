"""Complete two-port counts by matching two extensions of the same central order."""

from collections import Counter
from collections.abc import Iterator
from dataclasses import dataclass
from math import gcd

from boundary_network import Edge, Network
from two_port_binary import realize_binary
from two_port_comparable import realize_comparable
from two_port_pinned import realize_pinned
from two_port_scaling import family_network, min_scale
from two_port_search import _orders, _passes_bounds, exclusive_counts
from two_port_singleton import realize_singleton

Counts = tuple[int, ...]
Arcs = tuple[tuple[int, int], ...]


def _bits(mask: int) -> Iterator[int]:
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


@dataclass(frozen=True)
class Extension:
    """One group of omissions and one group of additions attached to a common center."""

    missing: Counts
    added: Counts
    first_addition: int
    size: int
    arcs: Arcs


def _extensions(center: Counts, n: int, missing: int, added: int,
                mixed: int) -> Iterator[Extension]:
    """Adjoin maximal points for omissions, then minimal points for additions."""
    core = (1 << n) - 1
    seen = set()

    def prepend(states: Counts, size: int, split: int, arcs: Arcs,
                need: int, pairs: int) -> Iterator[Extension]:
        mask = ((1 << split) - 1) ^ core
        if not need:
            if pairs:
                return
            omissions = Counter(s & core for s in states[:len(center) + missing])
            additions = Counter(s & core for s in states if s & mask == mask)
            key = (tuple(omissions[t] - 1 for t in center),
                   tuple(additions[t] - 1 for t in center))
            if key not in seen:
                seen.add(key)
                yield Extension(*key, split, size, arcs)
            return
        # An added minimal point may have any upset as its successor set.
        for above in states:
            extra = tuple(s | (1 << size) for s in states if s & above == above)
            pure = sum(s & mask == mask for s in extra)
            joint = len(extra) - pure
            if pure <= need and joint <= pairs:
                edges = tuple((size, j) for j in _bits(above))
                yield from prepend(states + extra, size + 1, split, arcs + edges,
                                   need - pure, pairs - joint)

    def append(states: Counts, size: int, arcs: Arcs, need: int) -> Iterator[Extension]:
        if not need:
            yield from prepend(states, size, size, arcs, added, mixed)
            return
        # An added maximal point may have any downset as its predecessor set.
        for complement in states:
            below = ((1 << size) - 1) ^ complement
            extra = tuple(s for s in states if not s & below)
            if len(extra) <= need:
                present = tuple(s | (1 << size) for s in states)
                edges = tuple((j, size) for j in _bits(below))
                yield from append(present + extra, size + 1, arcs + edges, need - len(extra))

    yield from append(center, n, (), missing)


def _dot(x: Counts, y: Counts) -> int:
    return sum(a * b for a, b in zip(x, y, strict=True))


class _Witness:
    """Two acyclic ports and hidden chains with identity loops."""

    def __init__(self) -> None:
        self.sizes = [2, 2]
        self.edges: list[Edge] = []

    def chain(self, length: int) -> int:
        vertex = len(self.sizes)
        self.sizes.append(length + 1)
        self.edges.append(Edge(vertex, vertex, tuple(range(length + 1))))
        return vertex

    def force(self, source: int, target: int) -> None:
        self.edges.append(Edge(source, target, (0,) + (self.sizes[target] - 1,)
                               * (self.sizes[source] - 1)))

    def finish(self, low: int, high: int) -> Network:
        # Each non-top lower slack level requires the old state to be all zero.
        # Each positive upper slack level requires the old state to be all one.
        if low:
            sink = self.chain(low)
            for source in range(sink):
                self.force(source, sink)
        if high:
            source = self.chain(high)
            for target in range(source):
                self.force(source, target)
        return Network(tuple(self.sizes), (0,) * len(self.sizes), tuple(self.edges))


def _combine(order: Counts, first: Extension, second: Extension, low: int, high: int) -> Network:
    graph = _Witness()
    common = [graph.chain(1) for _ in order]
    for j, below in enumerate(order):
        for i in _bits(below):
            graph.force(common[i], common[j])
    for port, part in enumerate((first, second)):
        nodes = common + [graph.chain(1) for _ in range(len(order), part.size)]
        for v in nodes[len(order):part.first_addition]:
            graph.force(port, v)
        for v in nodes[part.first_addition:]:
            graph.force(v, 1 - port)
        for i, j in part.arcs:
            graph.force(nodes[i], nodes[j])
    return graph.finish(low, high)


def _staircase(graph: _Witness, port: int, missing: int, added: int, pairs: int) -> None:
    """Use a monotone wire to permit an exact number of nonempty mixed choices."""
    sink, source = graph.chain(missing), graph.chain(added)
    graph.force(port, sink)
    graph.force(source, 1 - port)
    table = (0,) + tuple(missing - min(missing, max(0, pairs - i * missing))
                         for i in range(added))
    graph.edges.append(Edge(source, sink, table))


def _block_factors(cells: Counts) -> tuple[int, int]:
    _, f, i, g, m, k, j, h, _ = cells
    return gcd(f, i, m, k), gcd(g, j, m, h)


def _scaled_witness(cells: Counts, first_factor: int, second_factor: int,
                    scale: int) -> Network:
    """Attach the two reduced pinned blocks and fill the extreme corners."""
    low, f, i, g, m, k, j, h, high = cells
    graph = _Witness()
    blocks = ((f, i, m, k), (g, j, m, h))
    for port, (counts, factor) in enumerate(zip(blocks, (first_factor, second_factor), strict=True)):
        off, mixed, free, supplied = (n // factor for n in counts)
        if not mixed:
            # The two bits are threshold readings on this single looped chain.
            vertex = graph.chain(off + free + supplied - 1)
            graph.edges.append(Edge(port, vertex, (0, off)))
            graph.edges.append(Edge(vertex, 1 - port, (0,) * (off + free) + (1,) * supplied))
        else:
            block = realize_pinned((off, mixed, free, supplied))
            assert block is not None and not any(block.floors)
            start = len(graph.sizes)
            graph.sizes.extend(block.sizes)
            graph.edges.extend(Edge(start + edge.source, start + edge.target, edge.table)
                               for edge in block.edges)
            graph.force(port, start)
            graph.force(start + 1, 1 - port)
    copies = scale * first_factor * second_factor // m
    if copies > 1:
        graph.chain(copies - 1)
    return graph.finish(scale * low - scale * f * g // m, scale * high - scale * h * k // m)


def _acyclic(cells: Counts) -> Network | None:
    low, f, side, g, m, k, other, h, high = cells
    if m == 1:
        graph = _Witness()
        _staircase(graph, 0, f, k, side)
        _staircase(graph, 1, g, h, other)
        return graph.finish(low - f * g, high - h * k)
    first_factor, second_factor = _block_factors(cells)
    if first_factor * second_factor % m == 0:
        return _scaled_witness(cells, first_factor, second_factor, 1)

    # At saturation the one exceptional omission and addition occur at opposite ends.
    for swapped in (False, True):
        if f == k == 1 and g == m * low and h == m * high:
            graph = _Witness()
            center = graph.chain(m - 1)
            sink, source = graph.chain(1), graph.chain(1)
            graph.force(int(swapped), sink)
            graph.force(center, sink)
            graph.force(source, center)
            graph.force(source, 1 - int(swapped))
            _staircase(graph, 1 - int(swapped), low, high, other // m)
            return graph.finish(0, 0)
        f, g, h, k, side, other = g, f, k, h, other, side

    for n in range((m - 1).bit_length(), m):
        for order, center in _orders(n, m):
            right = tuple(_extensions(center, n, g, h, other))
            if not right:
                continue
            for first in _extensions(center, n, f, k, side):
                for second in right:
                    slack = low - _dot(first.missing, second.missing)
                    extra = high - _dot(first.added, second.added)
                    if min(slack, extra) >= 0:
                        return _combine(order, first, second, slack, extra)
    return None


def realize_counts(signature: Counts) -> Network | None:
    """Realize all nine counts, in display order and then request order, if feasible."""
    if len(signature) != 9 or min(signature) < 0 or not signature[-1]:
        return None
    _, x, b, y, c, *_ = signature
    if not _passes_bounds(signature):
        return None
    if not b or not c:
        return realize_comparable(signature)
    if y == c or x == b:
        return realize_binary(signature)
    if b == 1 or c == 1:
        return realize_singleton(signature)
    return _acyclic(exclusive_counts(signature))


def _minimum_family(cells: Counts) -> tuple[int, Network] | None:
    """Use the closed-form minimum for the divisibility family or its transpose."""
    r, f, i, g, m, k, j, h, s = cells
    if min(r, s) == 0:
        return None
    for port in (0, 1):
        if f == k == 1 and i == 0 and g == m * r and h == m * s:
            scale = min_scale(m, j)
            witness = family_network(m, r, s, j, scale)
            assert witness is not None
            tops, wires = witness
            sizes = tuple(top + 1 for top in tops)
            # The first two vertices have the same size and floor.
            vertices = (port, 1 - port, *range(2, len(sizes)))
            edges = tuple(Edge(vertices[source], vertices[target], table)
                          for source, target, table in wires)
            return scale, Network(sizes, (0,) * len(sizes), edges)
        f, i, g, k, j, h = g, j, f, h, i, k
    return None


def _realize_multiple(signature: Counts, minimum: bool) -> tuple[int, Network] | None:
    if len(signature) != 9 or min(signature) < 0 or not signature[-1]:
        return None
    cells = exclusive_counts(signature)
    r, f, i, g, m, k, j, h, s = cells
    if m == 0:
        witness = realize_counts(signature)
        return None if witness is None else (1, witness)
    if min(cells) < 0 or r * m < f * g or s * m < h * k or m * i > f * k or m * j > g * h:
        return None

    first_factor, second_factor = _block_factors(cells)
    bound = m // gcd(m, first_factor * second_factor)
    if minimum and bound > 1:
        family = _minimum_family(cells)
        if family is not None:
            return family
        for scale in range(1, bound):
            witness = realize_counts(tuple(scale * count for count in signature))
            if witness is not None:
                return scale, witness
    return bound, _scaled_witness(cells, first_factor, second_factor, bound)


def realize_scaled_counts(signature: Counts) -> tuple[int, Network] | None:
    """Realize a positive multiple of all nine counts, in the order of `realize_counts`.

    Return the sufficient multiplier and its network, or reject an infeasible ray.
    With positive simultaneous deficit count m, the multiplier is m divided by
    its gcd with the product of the two pinned block gcds. With zero simultaneous
    deficit count, use the exact boundary constructions at multiplier one.
    """
    return _realize_multiple(signature, minimum=False)


def realize_minimum_scale(signature: Counts) -> tuple[int, Network] | None:
    """Return the smallest positive multiplier and a witness, or reject an infeasible ray.

    Use the formula for the divisibility family. Otherwise, try all smaller
    multipliers in increasing order up to the sufficient bound from
    `realize_scaled_counts`. Each exact test can require a combinatorial search
    over orders, whose size grows with the scaled counts.
    """
    return _realize_multiple(signature, minimum=True)
