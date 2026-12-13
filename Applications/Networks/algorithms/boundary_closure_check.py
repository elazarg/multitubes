#!/usr/bin/env python3
"""Differential checks for eliminating a monotone network piece at its ports.

Run with python3 boundary_closure_check.py [--quick].
The full run checks all port inputs on 1,000 random finite-chain pieces and
compares each piece in three surrounding contexts. Small glued networks are
also checked by enumerating pre-fixed points. Quick mode uses 100 pieces.

Each piece's response raises its port floors simultaneously, closes the full
piece and reads back the port values. The reduced context iterates ordinary
context edges and this response together. On chains, the zero-input response
and the single-port responses must reconstruct the simultaneous response by
coordinatewise maxima. Two counterexamples test what can be lost by keeping
only raw port walks or only single-port responses on a powerset lattice.
"""

from __future__ import annotations

import argparse
from collections.abc import Callable
from dataclasses import dataclass
from itertools import product
from math import prod
from operator import or_
from random import Random

State = tuple[int, ...]
Join = Callable[[int, int], int]
Response = Callable[[State], State]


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


def single_port_summary(piece: Network, ports: int, join: Join = max) -> Response:
    """Tabulate the baseline and the response to each individual port level."""
    baseline = port_response(piece, (0,) * ports, join)
    singles = [
        [port_response(piece, (0,) * v + (level,) + (0,) * (ports - v - 1), join)
         for level in range(size)]
        for v, size in enumerate(piece.sizes[:ports])
    ]

    def respond(inputs: State) -> State:
        values = baseline
        for v, level in enumerate(inputs):
            values = tuple(join(a, b) for a, b in zip(values, singles[v][level]))
        return values

    return respond


def close_context(context: Network, ports: int, respond: Response, join: Join = max) -> State:
    """Iterate synchronous context rounds with the piece replaced by its port response."""
    values = context.floors
    while True:
        updated = list(context.floors)
        for edge in context.edges:
            updated[edge.target] = join(updated[edge.target], edge.table[values[edge.source]])
        for v, value in enumerate(respond(values[:ports])):
            updated[v] = join(updated[v], value)
        following = tuple(updated)
        if following == values:
            return values
        values = following


def glue(piece: Network, context: Network, ports: int, join: Join = max) -> Network:
    """Identify the shared ports and keep the two sets of private vertices disjoint."""
    assert piece.sizes[:ports] == context.sizes[:ports]
    shift = len(piece.sizes) - ports

    def place(v: int) -> int:
        return v if v < ports else v + shift

    floors = tuple(join(a, b) for a, b in zip(piece.floors[:ports], context.floors[:ports]))
    edges = tuple(Edge(place(e.source), place(e.target), e.table) for e in context.edges)
    return Network(piece.sizes + context.sizes[ports:],
                   floors + piece.floors[ports:] + context.floors[ports:], piece.edges + edges)


def direct_context(piece: Network, context: Network, ports: int, join: Join = max) -> State:
    """Solve the full glued network and retain the ports and context vertices."""
    full = glue(piece, context, ports, join)
    values = closure(full.floors, full.edges, join)
    return values[:ports] + values[len(piece.sizes):]


def enumerate_least(network: Network) -> State:
    """Find the least pre-fixed point by enumerating finite-chain assignments in order."""
    for values in product(*(range(floor, size) for floor, size
                            in zip(network.floors, network.sizes))):
        if all(edge.table[values[edge.source]] <= values[edge.target] for edge in network.edges):
            return values
    raise AssertionError("the vector of top elements must be pre-fixed")


def random_network(rng: Random, sizes: State,
                   required_edges: tuple[tuple[int, int], ...] = ()) -> Network:
    """Sample floors and monotone edge tables, with loops and parallel edges allowed."""
    n = len(sizes)
    floors = tuple(rng.randrange(size) if rng.randrange(3) == 0 else 0 for size in sizes)
    endpoints = required_edges + tuple((rng.randrange(n), rng.randrange(n))
                                       for _ in range(rng.randrange(3 * n + 1)))
    edges = tuple(Edge(u, v, tuple(sorted(rng.randrange(sizes[v]) for _ in range(sizes[u]))))
                  for u, v in endpoints)
    return Network(sizes, floors, edges)


def random_cases(count: int) -> tuple[int, int, int]:
    """Compare simultaneous responses, joined single-port responses, and full gluing."""
    rng = Random(14071)
    inputs_checked = enumerated = feedback = 0
    for _ in range(count):
        ports = rng.randrange(4)
        shared = tuple(rng.randrange(1, 5) for _ in range(ports))
        piece_sizes = shared + tuple(rng.randrange(1, 5) for _ in range(rng.randrange(4)))
        piece = random_network(rng, piece_sizes, ((0, 1),) if ports >= 2 else ())
        by_singles = single_port_summary(piece, ports)
        simultaneous = {}
        for inputs in product(*(range(size) for size in shared)):
            exact = port_response(piece, inputs)
            assert by_singles(inputs) == exact, (piece, inputs)
            simultaneous[inputs] = exact
            inputs_checked += 1

        for j in range(3):
            sizes = shared + tuple(rng.randrange(1, 5) for _ in range(rng.randrange(1, 4)))
            required = ((1, 0),) if ports >= 2 and j == 0 else ()
            context = random_network(rng, sizes, required)
            feedback += bool(required)
            full = glue(piece, context, ports)
            values = closure(full.floors, full.edges)
            if prod(full.sizes) <= 512:
                assert values == enumerate_least(full), full
                enumerated += 1
            expected = values[:ports] + values[len(piece.sizes):]
            assert close_context(context, ports, simultaneous.__getitem__) == expected, (
                piece, context, ports, expected,
            )
            assert close_context(context, ports, by_singles) == expected, (
                piece, context, ports, expected,
            )
    return inputs_checked, enumerated, feedback


def raw_port_walk_targets(piece: Network, ports: int,
                          start: tuple[int, int]) -> set[tuple[int, int]]:
    """Follow individual transported records and retain the reached port records."""
    seen, pending = {start}, [start]
    while pending:
        v, value = pending.pop()
        for edge in piece.edges:
            if edge.source == v:
                target = edge.target, edge.table[value]
                if target not in seen:
                    seen.add(target)
                    pending.append(target)
    return {(v, value) for v, value in seen if v < ports}


def check_hidden_constant() -> None:
    """A constant emitted from a private source changes closure without changing raw port walks."""
    sizes, floors = (2, 2), (0, 0)
    silent = Network(sizes, floors, (Edge(1, 0, (0, 0)),))
    emitting = Network(sizes, floors, (Edge(1, 0, (1, 1)),))
    for x in range(2):
        assert raw_port_walk_targets(silent, 1, (0, x)) == {(0, x)}
        assert raw_port_walk_targets(emitting, 1, (0, x)) == {(0, x)}
    context = Network(sizes, floors, (Edge(0, 1, (0, 1)),))
    for piece, expected in ((silent, (0, 0)), (emitting, (1, 1))):
        assert direct_context(piece, context, 1) == expected
        assert close_context(context, 1, single_port_summary(piece, 1)) == expected


def check_hidden_merge() -> None:
    """A monotone powerset map can detect a join of two inputs absent in all single-port tests."""
    sizes, floors = (2, 2, 2, 4), (0, 0, 0, 0)
    # The private vertex stores a subset of two elements, with union implemented by bitwise OR.
    inputs = (Edge(0, 3, (0, 1)), Edge(1, 3, (0, 2)))
    both = (0, 0, 0, 1)
    assert all(both[x] <= both[y] for x, y in product(range(4), repeat=2) if x | y == y)
    assert both[1 | 2] != (both[1] | both[2])
    silent = Network(sizes, floors, inputs + (Edge(3, 2, (0, 0, 0, 0)),))
    detecting = Network(sizes, floors, inputs + (Edge(3, 2, both),))
    summaries = [single_port_summary(piece, 3, or_) for piece in (silent, detecting)]
    for seed in product(range(2), repeat=3):
        assert summaries[0](seed) == summaries[1](seed)
        if sum(seed) <= 1:
            assert port_response(silent, seed, or_) == port_response(detecting, seed, or_)
    seed = (1, 1, 0)
    assert port_response(silent, seed, or_) == seed
    assert port_response(detecting, seed, or_) == (1, 1, 1)
    context = Network((2,) * 4, seed + (0,), (Edge(2, 3, (0, 1)),))
    for piece, expected in ((silent, seed + (0,)), (detecting, (1, 1, 1, 1))):
        assert direct_context(piece, context, 3, or_) == expected
        assert close_context(context, 3, lambda x: port_response(piece, x, or_), or_) == expected
    assert close_context(context, 3, summaries[1], or_) == seed + (0,)


def check_feedback() -> None:
    """Exercise repeated crossings where a single response application cannot close the graph."""
    sizes, floors = (5, 5, 5), (0, 0, 0)
    identity = tuple(range(5))
    piece = Network(sizes, floors, (Edge(0, 2, identity), Edge(2, 1, (1, 2, 3, 4, 4))))
    context = Network(sizes, floors, (Edge(1, 2, identity), Edge(2, 0, identity)))
    assert port_response(piece, (0, 0)) == (0, 1)
    expected = (4, 4, 4)
    assert direct_context(piece, context, 2) == expected
    assert close_context(context, 2, single_port_summary(piece, 2)) == expected


def main() -> None:
    """Run the targeted checks and the reproducible randomized suite."""
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--quick", action="store_true", help="test 100 random pieces")
    args = parser.parse_args()
    check_feedback()
    check_hidden_constant()
    check_hidden_merge()
    count = 100 if args.quick else 1_000
    inputs, enumerated, feedback = random_cases(count)
    print(f"Passed {inputs:,} port inputs on {count:,} pieces and {3 * count:,} contexts "
          f"({feedback:,} with an imposed cross-boundary cycle, {enumerated:,} enumerated).")
    print("The targeted feedback example and both counterexamples passed.")


if __name__ == "__main__":
    main()
