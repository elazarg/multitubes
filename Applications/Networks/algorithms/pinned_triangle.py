"""Triangle lower bounds and minimum-scale witnesses for positive three-port tables."""

from dataclasses import dataclass
from itertools import combinations
from math import prod
from typing import Literal

from boundary_network import Network
from two_port_pinned import _Builder

_MARKS = (4, 2, 1)


@dataclass(frozen=True, slots=True)
class TriangleResult:
    """A proved minimum, an unattained-by-this-construction bound, or infeasibility."""

    status: Literal["certified", "inconclusive", "infeasible"]
    lower_bound: int | None = None
    network: Network | None = None


def _triangle_terms(counts: tuple[int, ...]) -> tuple[int, int]:
    """Return the numerator and denominator of the triangle scale inequality."""
    pairs = prod(counts[a | b] for a, b in combinations(_MARKS, 2))
    return pairs, counts[7] * prod(counts[mark] for mark in _MARKS)


def scale_lower_bound(counts: tuple[int, ...]) -> int | None:
    """Return the larger of 1 and the two triangle bounds, or None if LSM fails.

    The eight counts must be positive and in binary order from 000 to 111.
    """
    if len(counts) != 8 or min(counts) <= 0:
        raise ValueError("Expected eight positive counts in binary order.")
    if any(counts[a] * counts[b] > counts[a & b] * counts[a | b]
           for a, b in combinations(range(8), 2)):
        return None
    return max((a + b - 1) // b for a, b in map(_triangle_terms, (counts, counts[::-1])))


def _cycle(
    counts: tuple[int, ...], scale: int, order: tuple[int, int, int], dual: bool
) -> Network | None:
    """Construct a private chain per mark and attach any missing corner extensions."""
    wires = tuple(zip(order, order[1:] + order[:1], strict=True))
    single = tuple(scale * counts[mask] for mask in _MARKS)
    lengths = []
    for source, target in wires:
        length, remainder = divmod(counts[_MARKS[source] | _MARKS[target]],
                                   counts[_MARKS[target]])
        if remainder or length < single[source]:
            return None
        lengths.append(length)

    graph = _Builder()
    for _ in _MARKS:
        graph.chain(2)

    def wire(source: int, target: int, threshold: int = 1, level: int = 1) -> None:
        if threshold >= graph.sizes[source]:
            return
        if dual:
            graph.wire(target, source, graph.sizes[target] - level,
                       graph.sizes[source] - threshold)
        else:
            graph.wire(source, target, threshold, level)

    for (source, target), length in zip(wires, lengths, strict=True):
        private = graph.chain(length)
        wire(private, source)
        wire(private, target, single[source])

    empty_slack = scale * counts[0] - 1
    if empty_slack:
        hidden = graph.chain(empty_slack + 1)
        for port in order:
            wire(port, hidden, level=empty_slack)

    top_slack = scale * counts[7] - prod(lengths)
    if top_slack:
        hidden = graph.chain(top_slack + 1)
        # Each positive level is an extra copy of the network's top equilibrium.
        for vertex in range(hidden):
            wire(hidden, vertex, level=graph.sizes[vertex] - 1)
    return graph.network()


def certify_minimum(counts: tuple[int, ...]) -> TriangleResult:
    """Try both cycle orientations and their duals at the triangle scale bound.

    An inconclusive result gives a lower bound without claiming it is attainable.
    A certified result gives a network with pinned counts equal to that bound times counts.
    The witness uses explicit chain tables, so its size can grow with the counts.
    """
    scale = scale_lower_bound(counts)
    if scale is None:
        return TriangleResult("infeasible")
    for data, dual in ((counts, False), (counts[::-1], True)):
        for order in ((0, 1, 2), (0, 2, 1)):
            witness = _cycle(data, scale, order, dual)
            if witness is not None:
                return TriangleResult("certified", scale, witness)
    return TriangleResult("inconclusive", scale)
