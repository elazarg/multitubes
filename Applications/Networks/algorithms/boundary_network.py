"""Finite-chain max-networks with the named ports first in the vertex order."""

from __future__ import annotations

from collections.abc import Callable, Iterable
from dataclasses import dataclass
from itertools import product

State = tuple[int, ...]
Join = Callable[[int, int], int]


@dataclass(frozen=True, slots=True)
class Edge:
    """A directed edge with a value table indexed by its source state."""

    source: int
    target: int
    table: State


@dataclass(frozen=True, slots=True)
class Network:
    """A finite transport with fixed floors and the ports at the start of each tuple."""

    sizes: State
    floors: State
    edges: tuple[Edge, ...]


def closure(floors: State, edges: tuple[Edge, ...], join: Join = max) -> State:
    """Sweep the original edges to compute the least lax majorant of the floors."""
    values = list(floors)
    while True:
        before = tuple(values)
        for edge in edges:
            values[edge.target] = join(values[edge.target], edge.table[values[edge.source]])
        if tuple(values) == before:
            return before


def port_response(piece: Network, inputs: State, join: Join = max) -> State:
    """Raise the port floors of the piece and read back its least port values."""
    ports = len(inputs)
    floors = tuple(join(a, b) for a, b in zip(piece.floors, inputs)) + piece.floors[ports:]
    return closure(floors, piece.edges, join)[:ports]


def join(x: State, y: State) -> State:
    """Take the coordinatewise maximum of two vectors on the same fibers."""
    return tuple(max(a, b) for a, b in zip(x, y, strict=True))


def configurations(sizes: State) -> Iterable[State]:
    """Enumerate the full product of the finite chains."""
    return product(*(range(size) for size in sizes))


def bellman(edges: tuple[Edge, ...], floors: State, values: State) -> State:
    """Evaluate the max-equations at a family, including each prescribed floor."""
    result = list(floors)
    for edge in edges:
        result[edge.target] = max(result[edge.target], edge.table[values[edge.source]])
    return tuple(result)


def equilibria(network: Network, inputs: State = ()) -> set[State]:
    """Enumerate solutions of the max-equations with the indicated port floors raised."""
    ports = len(inputs)
    floors = join(inputs, network.floors[:ports]) + network.floors[ports:]
    return {x for x in product(*(range(floor, size) for floor, size
                                 in zip(floors, network.sizes, strict=True)))
            if bellman(network.edges, floors, x) == x}


def canonical_piece(sizes: State, closure: dict[State, State]) -> Network:
    """Keep cross-port responses and only upward responses in each diagonal envelope."""
    n = len(sizes)
    edges = []
    for p, size in enumerate(sizes):
        single = [closure[(0,) * p + (a,) + (0,) * (n - p - 1)] for a in range(size)]
        for q in range(n):
            if q != p:
                edges.append(Edge(p, q, tuple(response[q] for response in single)))
        diagonal = []
        level = 0
        for a, response in enumerate(single):
            if a < response[p]:
                level = max(level, response[p])
            diagonal.append(level)
        edges.append(Edge(p, p, tuple(diagonal)))
    return Network(sizes, closure[(0,) * n], tuple(edges))
