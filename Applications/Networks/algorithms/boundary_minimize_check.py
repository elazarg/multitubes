#!/usr/bin/env python3
"""Check minimum boundary presentations against finite enumeration.

Run with python3 boundary_minimize_check.py [--quick]. Every candidate's
summary is checked by enumerating equilibria, and its certificate is checked
by computing the hidden generators independently. The smallest products also
admit exhaustive searches over valid summaries and zero-hidden networks.
"""

from __future__ import annotations

import argparse
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from random import Random

from boundary_closure_check import random_network
from boundary_network import Edge, Network, State, canonical_piece, configurations, equilibria
from boundary_equilibria_check import piece_in_context
from boundary_minimize import (
    MinimumPresentation, _strict_generators, minimize_boundary, minimize_network,
)


def below(x: State, y: State) -> bool:
    """Check coordinatewise order without using the solver's order test."""
    return all(x[p] <= y[p] for p in range(len(x)))


def maximum(*states: State) -> State:
    """Join nonempty families coordinatewise."""
    return tuple(map(max, zip(*states)))


def summarize(network: Network, ports: int) -> tuple[dict[State, State], set[State]]:
    """Compute the summary solely by enumerating solutions, even for the least response."""
    table = {}
    for u in configurations(network.sizes[:ports]):
        projected = {values[:ports] for values in equilibria(network, u)}
        least = min(projected)
        assert all(below(least, z) for z in projected), (network, u, projected)
        table[u] = least
    seeds = {values[:ports] for values in equilibria(network)}
    return table, seeds


def hidden_generators(sizes: State, table: dict[State, State], seeds: set[State]) -> set[State]:
    """Compute irreducibles by joining all their proper predecessors in the seed set."""
    baseline = table[(0,) * len(sizes)]
    unary = {out for u, out in table.items() if sum(level > 0 for level in u) <= 1}
    return {s for s in seeds - unary
            if maximum(baseline, *(t for t in seeds if t != s and below(t, s))) != s}


def incomparable(x: State, y: State) -> bool:
    """Both coordinatewise inequalities fail."""
    return not below(x, y) and not below(y, x)


def brute_width(generators: set[State]) -> int:
    """Find the width by trying subsets in decreasing cardinality."""
    return next(k for k in range(len(generators), -1, -1)
                if any(all(incomparable(x, y) for x, y in combinations(subset, 2))
                       for subset in combinations(generators, k)))


def check_presentation(sizes: State, table: dict[State, State], seeds: set[State],
                       counts: Counter[str]) -> MinimumPresentation:
    """Check closure, unforced and raised equilibria, chain cover and lower certificate."""
    strict = {table[(0,) * len(sizes)]}
    for generator in _strict_generators(sizes, table):
        strict |= {maximum(z, generator) for z in strict}
    assert strict == equilibria(canonical_piece(sizes, table)), (sizes, table, strict)
    counts["strict summaries"] += 1

    result = minimize_boundary(sizes, table, seeds)
    network, chains, antichain = result.network, result.chains, result.antichain
    assert minimize_network(network, len(sizes)) == result
    ports = len(sizes)
    assert network.sizes[:ports] == sizes
    assert network.sizes[ports:] == tuple(len(chain) + 1 for chain in chains)
    for edge in network.edges:
        assert len(edge.table) == network.sizes[edge.source]
        assert all(0 <= x < network.sizes[edge.target] for x in edge.table)
        assert tuple(sorted(edge.table)) == edge.table

    j = hidden_generators(sizes, table, seeds)
    flat = [x for chain in chains for x in chain]
    assert set(flat) == j and len(flat) == len(j), (j, chains)
    assert all(x != y and below(x, y) for chain in chains for x, y in zip(chain, chain[1:]))
    assert set(antichain) <= j and len(set(antichain)) == result.hidden_vertices
    assert len(antichain) == result.hidden_vertices
    assert all(incomparable(x, y) for x, y in combinations(antichain, 2)), antichain
    if len(j) <= 12:
        assert result.hidden_vertices == brute_width(j), (j, chains, antichain)
        counts["brute widths"] += 1

    assert {x[:ports] for x in equilibria(network)} == seeds, (network, seeds)
    for u, least in table.items():
        expected = {maximum(least, seed) for seed in seeds}
        actual = {x[:ports] for x in equilibria(network, u)}
        assert min(actual) == least and actual == expected, (network, u, actual, expected)
        counts["port inputs"] += 1
    return result


def check_named_cases(counts: Counter[str]) -> None:
    """Check an empty interface, visible generators, long chains, and a wide middle layer."""
    assert check_presentation((), {(): ()}, {()}, counts).hidden_vertices == 0

    sizes = (3,)
    identity = {x: x for x in configurations(sizes)}
    assert check_presentation(sizes, identity, set(identity), counts).hidden_vertices == 0

    sizes = (4, 4)
    identity = {x: x for x in configurations(sizes)}
    diagonal = {(a, a) for a in range(4)}
    result = check_presentation(sizes, identity, diagonal, counts)
    assert result.hidden_vertices == 1 and result.network.sizes[-1] == 4

    sizes = (2,) * 4
    identity = {x: x for x in configurations(sizes)}
    middle = {x for x in identity if sum(x) >= 2} | {(0,) * 4}
    result = check_presentation(sizes, identity, middle, counts)
    assert result.hidden_vertices == 6 and all(len(chain) == 1 for chain in result.chains)


def check_invalid() -> int:
    """Reject malformed tables and each independent consistency failure."""
    binary = {(0,): (0,), (1,): (1,)}
    boolean_pair = {x: x for x in configurations((2, 2))}
    coupled = {x: (max(x), max(x)) for x in boolean_pair}
    single_jump = {(0,): (0,), (1,): (2,), (2,): (2,)}
    merge = {(x, y, z): (x, y, max(z, min(x, y)))
             for x, y, z in configurations((2, 2, 2))}
    invalid = (
        ((0,), {}, set(), "port sizes"),
        ((2,), {(0,): (0,)}, {(0,)}, "one row"),
        ((2,), {(False,): (0,), (1,): (1,)}, {(0,)}, "closure input"),
        ((2,), {(0,): (2,), (1,): (1,)}, {(0,)}, "closure output"),
        ((2,), {(0,): (0,), (1,): (0,)}, {(0,)}, "extensive"),
        ((3,), {(0,): (1,), (1,): (2,), (2,): (2,)}, {(2,)}, "idempotent"),
        ((3,), {(0,): (2,), (1,): (1,), (2,): (2,)}, {(1,), (2,)}, "monotone"),
        ((2, 2, 2), merge, {(0, 0, 0)}, "decompose"),
        ((2,), binary, {(2,)}, "invalid equilibrium"),
        ((2,), binary, set(), "strict canonical equilibrium"),
        ((2, 2), coupled, {(0, 0), (1, 0), (1, 1)}, "fixed"),
        ((2, 2), coupled, {(0, 0)}, "strict canonical equilibrium"),
        ((3,), single_jump, {(0,)}, "strict canonical equilibrium"),
        ((2, 2), boolean_pair, {(0, 0), (0, 1), (1, 0)}, "join-closed"),
    )
    for sizes, closure, seeds, explanation in invalid:
        try:
            minimize_boundary(sizes, closure, seeds)
        except ValueError as error:
            assert explanation in str(error), (explanation, error)
        else:
            raise AssertionError((sizes, closure, seeds, explanation))
    return len(invalid)


def no_hidden_summaries(sizes: State) -> set[tuple[State, ...]]:
    """Exhaust all graphs on the ports after merging parallel maps by their pointwise max."""
    n = len(sizes)
    pairs = tuple(product(range(n), repeat=2))
    maps = [tuple(combinations_with_replacement(range(sizes[q]), sizes[p])) for p, q in pairs]
    summaries = set()
    for tables in product(*maps):
        edges = tuple(Edge(p, q, table) for (p, q), table in zip(pairs, tables, strict=True))
        for floors in configurations(sizes):
            closure, seeds = summarize(Network(sizes, floors, edges), n)
            summaries.add(tuple(closure.values()) + tuple(sorted(seeds)))
    return summaries


def exhaustive_small(counts: Counter[str]) -> int:
    """Exhaust all valid summaries on one chain of length 3 or two Boolean ports."""
    tested = 0
    for sizes in ((3,), (2, 2)):
        points = tuple(configurations(sizes))
        attainable = no_hidden_summaries(sizes)
        for outputs in product(points, repeat=len(points)):
            table = dict(zip(points, outputs, strict=True))
            if not all(below(x, table[x]) and table[table[x]] == table[x] for x in points):
                continue
            if not all(below(table[x], table[y]) for x, y in product(points, repeat=2)
                       if below(x, y)):
                continue
            if not all(table[maximum(x, y)] == maximum(table[x], table[y])
                       for x, y in product(points, repeat=2)):
                continue
            core_seeds = equilibria(canonical_piece(sizes, table))
            optional = tuple(set(outputs) - core_seeds)
            for mask in product((False, True), repeat=len(optional)):
                seeds = core_seeds | {s for s, use in zip(optional, mask, strict=True) if use}
                if not all(maximum(x, y) in seeds for x, y in product(seeds, repeat=2)):
                    continue
                result = check_presentation(sizes, table, seeds, counts)
                signature = outputs + tuple(sorted(seeds))
                assert (result.hidden_vertices == 0) == (signature in attainable), (
                    sizes, table, seeds, result,
                )
                tested += 1
    return tested


def random_cases(samples: int, counts: Counter[str]) -> int:
    """Minimize random pieces and compare against their original size and feedback behavior."""
    rng = Random(59433)
    reduced = 0
    for _ in range(samples):
        ports = rng.randrange(4)
        sizes = tuple(rng.randrange(1, 5) for _ in range(ports))
        private = tuple(rng.randrange(1, 5) for _ in range(rng.randrange(4)))
        piece = random_network(rng, sizes + private)
        table, seeds = summarize(piece, ports)
        result = check_presentation(sizes, table, seeds, counts)
        assert minimize_network(piece, ports) == result
        assert result.hidden_vertices <= len(private), (piece, result)
        reduced += result.hidden_vertices < len(private)
        ctx = random_network(rng, sizes + (rng.randrange(1, 4),))
        expected = piece_in_context(piece, ctx, ports)
        assert piece_in_context(result.network, ctx, ports) == expected, (piece, ctx, result)
    return reduced


def check_poset_reduction() -> int:
    """Recover every order on up to five labels whose natural order is a linear extension."""
    tested = 0
    for n in range(1, 6):
        ports = n + 1
        pairs = tuple(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            order = {(i, i) for i in range(n)}
            order.update(pair for bit, pair in enumerate(pairs) if mask & (1 << bit))
            if any((a, d) not in order for a, b in order for c, d in order if b == c):
                continue
            # Port n is the common extra coordinate in every nonzero output.
            edges = []
            for i in range(n):
                v = ports + i
                targets = [j for j in range(n) if (j, i) in order] + [n, v]
                edges.extend(Edge(v, p, (0, 1)) for p in targets)
            piece = Network((2,) * (ports + n), (0,) * (ports + n), tuple(edges))
            answer = minimize_network(piece, ports)
            actual = {x for chain in answer.chains for x in chain}
            principal = [tuple(int((j, i) in order) for j in range(n)) + (1,) for i in range(n)]
            assert actual == set(principal)
            assert all(below(a, b) == ((i, j) in order) for i, a in enumerate(principal)
                       for j, b in enumerate(principal))
            tested += 1
    return tested


def check_large_network() -> None:
    """Sixty-four Boolean ports in independent pairs have 2**32 unforced tuples."""
    pairs = 32
    edges = []
    for i in range(pairs):
        v = 2 * pairs + i
        edges.extend(Edge(v, q, (0, 1)) for q in (v, 2 * i, 2 * i + 1))
    piece = Network((2,) * (3 * pairs), (0,) * (3 * pairs), tuple(edges))
    result = minimize_network(piece, 2 * pairs)
    assert result.hidden_vertices == len(result.antichain) == pairs
    assert all(len(chain) == 1 for chain in result.chains)


def main() -> None:
    """Run exhaustive small cases, larger targeted cases, and the seeded random sample."""
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--quick", action="store_true", help="test 100 random pieces")
    args = parser.parse_args()
    counts: Counter[str] = Counter()
    orders = check_poset_reduction()
    check_large_network()
    check_named_cases(counts)
    invalid = check_invalid()
    small = exhaustive_small(counts)
    samples = 100 if args.quick else 1_000
    reduced = random_cases(samples, counts)
    print(f"Recovered {orders} partial orders and passed the 64-port example.")
    print(f"Passed {small:,} exhaustive summaries, {samples:,} random pieces and feedback "
          f"contexts, {invalid} invalid summaries, and the targeted cases.")
    print(f"Checked {counts['port inputs']:,} port inputs and {counts['brute widths']:,} "
          f"brute-force widths. Reduced the hidden vertex count on {reduced:,} random pieces.")
    print(f"Compared {counts['strict summaries']:,} strict generating sets with enumeration.")


if __name__ == "__main__":
    main()
