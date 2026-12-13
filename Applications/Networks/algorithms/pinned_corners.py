"""Minimum scale for positive pinned tables that factor away from one or both corners."""

from fractions import Fraction
from itertools import combinations
from math import gcd, prod

from boundary_network import Edge, Network
from two_port_pinned import _Builder, realize_pinned


def _blocks(counts: tuple[int, ...], excluded: set[int]) -> list[tuple[int, ...]]:
    """Find the interacting pairs on coordinate squares avoiding the exceptional displays."""
    n = len(counts).bit_length() - 1
    bits = [1 << i for i in reversed(range(n))]
    partners = {}
    for a, b in combinations(bits, 2):
        for x in range(len(counts)):
            if x & (a | b) or x in excluded or (x | a | b) in excluded:
                continue
            if counts[x] * counts[x | a | b] != counts[x | a] * counts[x | b]:
                if a in partners or b in partners:
                    return []
                partners[a], partners[b] = b, a
                break
    return [(a, partners[a]) if a in partners else (a,) for a in bits
            if a > partners.get(a, 0)]


def _factor(counts: tuple[int, ...], excluded: set[int]):
    """Read primitive factors from safe slices, then verify the whole proposed product."""
    blocks = _blocks(counts, excluded)
    if len(blocks) < 2 + len(excluded):
        return None
    factors = []
    for i, block in enumerate(blocks):
        # A different block is on and at least one more is off.
        base = sum(blocks[(i + 1) % len(blocks)])
        masks = (0, *reversed(block), sum(block)) if len(block) == 2 else (0, block[0])
        values = [counts[base | mask] for mask in masks]
        divisor = gcd(*values)
        factors.append(dict(zip(masks, (v // divisor for v in values), strict=True)))

    def weight(x: int) -> int:
        return prod(f[x & sum(block)] for block, f in zip(blocks, factors, strict=True))

    scalar = Fraction(counts[1], weight(1))
    if any(count != scalar * weight(x) for x, count in enumerate(counts) if x not in excluded):
        return None
    scale = scalar.denominator
    slack = [scale * counts[x] - scalar.numerator * weight(x) for x in (0, len(counts) - 1)]
    return blocks, factors, scalar, slack


def _analyze(counts: tuple[int, ...]):
    """Identify the primitive blocks and test their feasibility before building any chains."""
    n = len(counts).bit_length() - 1
    if n < 3 or len(counts) != 1 << n or min(counts) <= 0:
        raise ValueError("Expected a positive table on at least three Boolean ports.")
    for excluded in ({0}, {len(counts) - 1}, {0, len(counts) - 1}):
        data = _factor(counts, excluded)
        if data is not None:
            break
    else:
        raise ValueError("No supported factorization away from the corners.")
    _, factors, _, (low, high) = data
    if min(low, high) < 0:
        return None
    for factor in factors:
        if len(factor) == 4:
            a, b, c, d = factor.values()
            if a * d < b * c:
                return None
    return data


def minimum_corner_scale(counts: tuple[int, ...]) -> int | None:
    """Compute the minimum without building a witness, with the same domain as realize_corner_minimum."""
    data = _analyze(counts)
    return None if data is None else data[2].denominator


def realize_corner_minimum(counts: tuple[int, ...]) -> tuple[int, Network] | None:
    """Return the least multiplier and a network, or None for an impossible table in class.

    Counts are in binary order with the first port most significant. Require positive
    entries and a product over singletons and pairs away from one corner (at least three
    blocks) or both corners (at least four). Raise ValueError outside this class.
    """
    data = _analyze(counts)
    if data is None:
        return None
    n = len(counts).bit_length() - 1
    blocks, factors, scalar, (low, high) = data
    graph = _Builder()
    for _ in range(n):
        graph.chain(2)
    for block, factor in zip(blocks, factors, strict=True):
        ports = [n - bit.bit_length() for bit in block]
        if len(ports) == 1:
            graph.unary(ports[0], *factor.values())
            continue
        piece = realize_pinned(tuple(factor.values()))
        assert piece is not None
        vertices = ports + [graph.chain(size) for size in piece.sizes[2:]]
        graph.edges.extend(Edge(vertices[e.source], vertices[e.target], e.table)
                           for e in piece.edges if e.source != e.target)
    if scalar.numerator > 1:
        graph.chain(scalar.numerator)
    if low:
        sink = graph.chain(low + 1)
        for v in range(sink):
            graph.wire(v, sink, level=low)
    if high:
        source = graph.chain(high + 1)
        for v in range(source):
            graph.wire(source, v, level=graph.sizes[v] - 1)
    return scalar.denominator, graph.network()
