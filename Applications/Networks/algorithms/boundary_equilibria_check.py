#!/usr/bin/env python3
"""Differential checks for the equilibrium response of a finite-chain network piece.

Run with python3 boundary_equilibria_check.py [--quick]. The full run samples
1,000 pieces and three surrounding contexts per piece. Every port input and
every state of those contexts is tested. Quick mode uses 100 pieces.

A boundary closure C and the projected equilibrium set S predict the response
at raised port floors u as the set of coordinatewise maxima max(C(u), s) for
s in S. The checker compares that prediction with literal enumeration, then
checks the canonical presentation and its augmentation with optional Boolean
vertices. Small augmentations are enumerated with all Boolean states intact.
"""

from __future__ import annotations

import argparse
from collections import Counter
from collections.abc import Callable
from dataclasses import dataclass
from itertools import product
from math import prod
from random import Random

from boundary_closure_check import glue, random_network
from boundary_network import (
    Edge, Network, State, bellman, canonical_piece, configurations, equilibria, join, port_response,
)

EXPLICIT_STATE_LIMIT = 8_192


def piece_in_context(piece: Network, context: Network, ports: int) -> set[State]:
    """Keep the shared ports and the context-private coordinates of all glued equilibria."""
    full = glue(piece, context, ports)
    return {x[:ports] + x[len(piece.sizes):] for x in equilibria(full)}


def context_from_response(context: Network, ports: int,
                          respond: Callable[[State], set[State]]) -> set[State]:
    """At shared ports the context's update adds floors to the piece's equations."""
    result = set()
    for x in configurations(context.sizes):
        update = bellman(context.edges, context.floors, x)
        if x[ports:] == update[ports:] and x[:ports] in respond(update[:ports]):
            result.add(x)
    return result


def add_optional_vertices(core: Network, seeds: set[State]) -> Network:
    """Use one Boolean identity loop per seed and emit the seed when it is active."""
    n = len(core.sizes)
    edges = list(core.edges)
    for v, seed in enumerate(sorted(seeds), n):
        edges.append(Edge(v, v, (0, 1)))
        edges.extend(Edge(v, p, (0, value)) for p, value in enumerate(seed))
    return Network(core.sizes + (2,) * len(seeds), core.floors + (0,) * len(seeds), tuple(edges))


def possible_emissions(seeds: set[State], n: int) -> set[State]:
    """Enumerate distinct maxima emitted by all choices of Boolean loop values."""
    emitted = {(0,) * n}
    for seed in seeds:
        emitted |= {join(previous, seed) for previous in emitted}
    return emitted


@dataclass(slots=True)
class Responses:
    """The tabulated original closure and the two replacement presentations."""

    closure: dict[State, State]
    seeds: set[State]
    core: Network
    core_table: dict[State, set[State]]
    augmented: Network
    augmented_table: dict[State, set[State]]

    def original(self, inputs: State) -> set[State]:
        """Predict the raised-floor response from the closure and original equilibria."""
        return {join(self.closure[inputs], seed) for seed in self.seeds}


def check_piece(piece: Network, ports: int, counts: Counter[str]) -> Responses:
    """Check every input to the piece against the relation and both presentations."""
    sizes = piece.sizes[:ports]
    closure = {u: port_response(piece, u) for u in configurations(sizes)}
    seeds = {x[:ports] for x in equilibria(piece)}
    zero = (0,) * ports
    assert closure[zero] in seeds, piece
    core = canonical_piece(sizes, closure)
    core_seeds = equilibria(core)
    assert core_seeds <= seeds, (piece, core, core_seeds, seeds)
    counts["strict cores"] += core_seeds < seeds
    augmented = add_optional_vertices(core, seeds)
    emitted = possible_emissions(seeds, ports)
    assert emitted == seeds | {zero}, (piece, emitted, seeds)
    core_table = {u: equilibria(core, u) for u in closure}
    enumerate_augmented = prod(augmented.sizes) <= EXPLICIT_STATE_LIMIT
    table = {}
    for u, least in closure.items():
        counts["inputs"] += 1
        actual = {x[:ports] for x in equilibria(piece, u)}
        expected = {join(least, seed) for seed in seeds}
        assert actual == expected, (piece, u, actual, expected)
        assert port_response(core, u) == least, (piece, core, u, least)
        assert core_table[u] == {join(least, seed) for seed in core_seeds}, (piece, core, u)
        restored = set().union(*(core_table[join(u, seed)] for seed in emitted))
        assert restored == actual, (piece, core, u, restored, actual)
        if enumerate_augmented:
            explicit = {x[:ports] for x in equilibria(augmented, u)}
            assert explicit == restored, (piece, augmented, u, explicit, restored)
            counts["explicit optional inputs"] += 1
        table[u] = restored
    return Responses(closure, seeds, core, core_table, augmented, table)


def check_context(piece: Network, context: Network, ports: int,
                  responses: Responses, counts: Counter[str]) -> None:
    """Compare contextual predictions with literal glued equilibrium enumeration."""
    expected = piece_in_context(piece, context, ports)
    predicted = context_from_response(context, ports, responses.original)
    assert predicted == expected, (piece, context, predicted, expected)
    core = piece_in_context(responses.core, context, ports)
    assert core == context_from_response(context, ports, responses.core_table.__getitem__)
    assert core <= expected, (piece, context, core, expected)
    augmented = context_from_response(context, ports, responses.augmented_table.__getitem__)
    assert augmented == expected, (piece, context, augmented, expected)
    if prod(responses.augmented.sizes) * prod(context.sizes[ports:]) <= EXPLICIT_STATE_LIMIT:
        explicit = piece_in_context(responses.augmented, context, ports)
        assert explicit == expected, (piece, context, explicit, expected)
        counts["explicit optional contexts"] += 1
    counts["contexts"] += 1


def random_cases(count: int) -> Counter[str]:
    """Check random monotone transports, including cross-boundary feedback cycles."""
    rng = Random(90531)
    counts: Counter[str] = Counter()
    for _ in range(count):
        ports = rng.randrange(4)
        sizes = tuple(rng.randrange(1, 5) for _ in range(ports))
        piece_sizes = sizes + tuple(rng.randrange(1, 5) for _ in range(rng.randrange(3)))
        piece = random_network(rng, piece_sizes, ((0, 1),) if ports >= 2 else ())
        responses = check_piece(piece, ports, counts)
        for j in range(3):
            context_sizes = sizes + tuple(rng.randrange(1, 5) for _ in range(rng.randrange(1, 3)))
            required = ((1, 0),) if ports >= 2 and j == 0 else ()
            context = random_network(rng, context_sizes, required)
            counts["imposed cycles"] += bool(required)
            check_context(piece, context, ports, responses, counts)
    return counts


def check_feedback() -> None:
    """Two one-way pieces can support extra equilibria when they close a feedback cycle."""
    identity = (0, 1)
    piece = Network((2, 2, 2), (0, 0, 0), (Edge(0, 2, identity), Edge(2, 1, identity)))
    context = Network((2, 2, 2), (0, 0, 0), (Edge(1, 0, identity), Edge(1, 2, identity)))
    counts: Counter[str] = Counter()
    responses = check_piece(piece, 2, counts)
    assert responses.seeds == {(0, 0)}
    assert piece_in_context(piece, context, 2) == {(0, 0, 0), (1, 1, 1)}
    check_context(piece, context, 2, responses, counts)


def check_identity_closures() -> int:
    """Exhaust small join-closed families containing zero for the identity closure."""
    tested = 0
    for sizes in ((2,), (2, 2, 2), (3, 3)):
        n = len(sizes)
        zero = (0,) * n
        points = tuple(configurations(sizes))
        core = canonical_piece(sizes, {x: x for x in points})
        assert equilibria(core) == {zero}
        for bits in product((False, True), repeat=len(points) - 1):
            seeds = {zero, *(x for x, use in zip(points[1:], bits) if use)}
            if not all(join(x, y) in seeds for x, y in product(seeds, repeat=2)):
                continue
            augmented = add_optional_vertices(core, seeds)
            for u in points:
                assert port_response(augmented, u) == u, (sizes, seeds, u)
                actual = {x[:n] for x in equilibria(augmented, u)}
                assert actual == {join(u, s) for s in seeds}, (sizes, seeds, u, actual)
            tested += 1
    return tested


def main() -> None:
    """Run the targeted and seeded randomized comparisons."""
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--quick", action="store_true", help="test 100 random pieces")
    args = parser.parse_args()
    check_feedback()
    identity = check_identity_closures()
    count = 100 if args.quick else 1_000
    stats = random_cases(count)
    print(f"Passed {stats['inputs']:,} raised-floor queries on {count:,} pieces and "
          f"{stats['contexts']:,} contexts ({stats['imposed cycles']:,} with imposed feedback).")
    print(f"Explicitly enumerated optional vertices on {stats['explicit optional inputs']:,} "
          f"inputs and {stats['explicit optional contexts']:,} contexts. "
          f"The canonical core lost equilibria on {stats['strict cores']:,} pieces.")
    print(f"Passed the feedback example and {identity:,} join-closed families for C = id.")


if __name__ == "__main__":
    main()
