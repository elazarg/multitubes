#!/usr/bin/env python3
"""Enumerate extension multiplicities in small max-networks with two Boolean ports."""

from collections import Counter
from collections.abc import Iterator
from dataclasses import dataclass
from itertools import chain, combinations_with_replacement, product
from math import prod

from boundary_network import Edge, Network, State, bellman, configurations, equilibria
from two_port_pinned import one_chain_size
from two_port_search import minimum_realizations
from two_port_singleton import mixed_lengths, realize_singleton

DISPLAYS = tuple(configurations((2, 2)))
QUERIES = tuple((request, display) for display in DISPLAYS for request in DISPLAYS
                if all(u <= z for u, z in zip(request, display, strict=True)))
Signature = tuple[int, ...]


@dataclass(frozen=True)
class Row:
    """One Bellman coordinate with its equation masks at request zero and one."""

    floor: int
    edges: tuple[Edge, ...]
    exact: int
    forced: int


def bellman_rows(sizes: State, target: int, states: tuple[State, ...]) -> Iterator[Row]:
    """Enumerate effective unary tables and check the original target equation."""
    for floor in range(sizes[target]):
        # Absorb constant parts into the floor and clip every table from below by it.
        # Pointwise maxima merge all parallel edges without changing the equation.
        signals = [tuple((floor,) + tail for tail in combinations_with_replacement(
            range(floor, sizes[target]), size - 1)) for size in sizes]
        for tables in product(*signals):
            edges = tuple(Edge(source, target, table) for source, table in enumerate(tables)
                          if table[-1] > floor)
            exact = 0
            forced = 0
            for index, state in enumerate(states):
                supply = max((floor, *(edge.table[state[edge.source]] for edge in edges)))
                exact |= int(supply == state[target]) << index
                if target < 2:
                    forced |= int(max(supply, 1) == state[target]) << index
            yield Row(floor, edges, exact, forced)


def network_tables(sizes: State) -> Iterator[tuple[Signature, Network]]:
    """Yield the nine request/display counts with a realization for each effective system."""
    states = tuple(configurations(sizes))
    display_masks = [sum(1 << i for i, state in enumerate(states) if state[:2] == display)
                     for display in DISPLAYS]
    rows = [tuple(bellman_rows(sizes, target, states)) for target in range(len(sizes))]
    query_indices = [(2 * request[0] + request[1], 2 * display[0] + display[1])
                     for request, display in QUERIES]
    for first, second, *hidden in product(*rows):
        hidden_mask = (1 << len(states)) - 1
        for row in hidden:
            hidden_mask &= row.exact
        request_masks = (first.exact & second.exact, first.exact & second.forced,
                         first.forced & second.exact, first.forced & second.forced)
        signature = tuple((hidden_mask & request_masks[u] & display_masks[z]).bit_count()
                          for u, z in query_indices)
        all_rows = (first, second, *hidden)
        yield signature, Network(sizes, tuple(row.floor for row in all_rows),
                                 tuple(edge for row in all_rows for edge in row.edges))


def boolean_tables(hidden: int) -> Iterator[tuple[Signature, Network]]:
    """Yield counts and networks with the given number of labelled hidden Boolean vertices."""
    yield from network_tables((2,) * (2 + hidden))


def literal_signature(piece: Network) -> Signature:
    """Count solutions by evaluating the full original Bellman equations at each request."""
    counts = {request: Counter(state[:2] for state in equilibria(piece, request))
              for request in DISPLAYS}
    return tuple(counts[request][display] for request, display in QUERIES)


def check_pinned_counts(signature: Signature) -> None:
    """Check the multiplicative inequality for pinned counts."""
    counts = dict(zip(QUERIES, signature, strict=True))
    a, b, c, d = (counts[display, display] for display in DISPLAYS)
    assert a * d >= b * c, (a, b, c, d)


def deficit_table(signature: Signature) -> tuple[tuple[int, ...], ...]:
    """Arrange extension counts by off, deficit and supported status at each port."""
    a, b, c, d, e, f, g, h, i = signature
    return ((a, c - b, b), (e - d, i - g - h + f, h - f), (d, g - f, f))


def literal_deficit_table(piece: Network) -> tuple[tuple[int, ...], ...]:
    """Read both original port supplies at each pinned extension."""
    table = [[0] * 3 for _ in range(3)]
    for display in DISPLAYS:
        for state in equilibria(piece, display):
            if state[:2] != display:
                continue
            supply = bellman(piece.edges, piece.floors, state)
            p, q = (display[i] + supply[i] for i in range(2))
            table[p][q] += 1
    return tuple(map(tuple, table))


def check_deficit_table(signature: Signature) -> None:
    """Check nonnegativity and every two-by-two minor of the deficit table."""
    table = deficit_table(signature)
    assert all(value >= 0 for row in table for value in row), table
    for u, v in ((0, 1), (0, 2), (1, 2)):
        for a, b in ((0, 1), (0, 2), (1, 2)):
            assert table[u][a] * table[v][b] >= table[u][b] * table[v][a], table
    for rows in (table, tuple(zip(*table, strict=True))):
        assert rows[1][0] <= rows[0][0], table
        assert rows[1][1] <= rows[0][1], table
        assert sum(rows[1][1:]) <= sum(rows[0][1:]), table
        if signature[2] and signature[4]:
            assert rows[1][2] <= rows[0][2], table


def check_pin_counterexample() -> None:
    """Reject a singleton-fiber additive bound using one switch feeding both ports."""
    identity = (0, 1)
    piece = Network((2, 2, 2), (0, 0, 0),
                    (Edge(2, 2, identity), Edge(2, 0, identity), Edge(2, 1, identity)))
    counts = dict(zip(QUERIES, literal_signature(piece), strict=True))
    a, b, c, d = (counts[display, display] for display in DISPLAYS)
    assert (a, b, c, d) == (1, 1, 1, 2)
    assert c < a + d - 1


def check_network_tables(tables: Iterator[tuple[Signature, Network]]) -> tuple[int, int, int]:
    """Test pinned inequalities and replay one representative of every signature."""
    checked = 0
    singletons = 0
    signatures = set()
    for signature, piece in tables:
        checked += 1
        if signature in signatures:
            continue
        assert signature == literal_signature(piece), (piece, signature)
        assert deficit_table(signature) == literal_deficit_table(piece), (piece, signature)
        check_pinned_counts(signature)
        check_deficit_table(signature)
        pinned = tuple(signature[i] for i in (0, 2, 4, 8))
        if len(piece.sizes) <= 3 and min(pinned):
            size = one_chain_size(pinned)
            assert size is not None and size <= prod(piece.sizes[2:]), (piece, signature)
        if signature[2] == 1 or signature[4] == 1:
            realization = realize_singleton(signature)
            assert realization is not None, (piece, signature)
            assert literal_signature(realization) == signature, (realization, signature)
            singletons += 1
        signatures.add(signature)
    return checked, len(signatures), singletons


def check_singleton_lengths() -> int:
    """Compare the closed-form length search with all residual length pairs."""
    tested = 0
    for a, d in product(range(1, 7), repeat=2):
        for c in range(1, a * d + 2):
            for fixed_left, fixed_right in product((None, *range(1, d + 1)),
                                                   (None, *range(1, a + 1))):
                candidates = {(l, r) for l, r in product(range(1, d + 1), range(1, a + 1))
                              if fixed_left in (None, l) and fixed_right in (None, r)
                              and l + r - 1 <= c <= l * r}
                chosen = mixed_lengths(a, c, d, fixed_left, fixed_right)
                if candidates:
                    assert chosen in candidates, (a, c, d, fixed_left, fixed_right)
                else:
                    assert chosen is None, (a, c, d, fixed_left, fixed_right, chosen)
                tested += 1
    return tested


def check_singleton_targets() -> int:
    """Verify realizations against exact equations for every small permitted signature."""
    signatures = set()
    for a, d, p_loop, q_loop in product(range(6), range(1, 6), range(2), range(2)):
        q_forced = d - 1 + p_loop
        if a >= 1 - q_loop:
            signatures.add((a, q_loop, 1, 0, 0, q_forced, q_forced, d, d))
        for l, r in product(range(1, d + 1), range(1, a + 1)):
            p_forced = d - (1 - q_loop) * l
            both_unforced = q_forced if q_loop else p_forced
            for c in range(l + r - 1, l * r + 1):
                p_unforced = c - (1 - p_loop) * r
                signatures.add((a, q_loop, 1, p_unforced, c, both_unforced,
                                q_forced, p_forced, d))

    for signature in signatures:
        realization = realize_singleton(signature)
        assert realization is not None, signature
        assert literal_signature(realization) == signature, (realization, signature)
    return len(signatures)


def hidden_cost(piece: Network) -> tuple[int, int]:
    """Return the number of hidden vertices and product of their chain sizes."""
    return len(piece.sizes) - 2, prod(piece.sizes[2:])


def small_targets() -> Iterator[Signature]:
    """Enumerate all tables with at most three solutions per request and maximal total at 00."""
    for a, x, y, z in product(range(4), repeat=4):
        total = a + x + y + z
        if not 1 <= total <= 3:
            continue
        pairs = tuple((b, u) for b in range(total + 1) for u in range(total - b + 1))
        for (b, u), (c, v), d in product(pairs, pairs, range(1, total + 1)):
            yield a, x, b, y, c, z, u, v, d


def check_minimum_search() -> tuple[int, int]:
    """Cross-check both optima with directly enumerated systems for up to three solutions."""
    by_vertices = {}
    by_configurations = {}
    tables = chain.from_iterable(network_tables(sizes)
                                 for sizes in ((2, 2), (2, 2, 2), (2, 2, 2, 2), (2, 2, 3)))
    for signature, piece in tables:
        if sum(signature[i] for i in (0, 1, 3, 5)) > 3:
            continue
        by_vertex = hidden_cost(piece)
        by_configuration = by_vertex[::-1]
        by_vertices[signature] = min(by_vertices.get(signature, by_vertex), by_vertex)
        by_configurations[signature] = min(by_configurations.get(signature, by_configuration),
                                           by_configuration)

    rejected = 0
    seen = set()
    for signature in small_targets():
        result = minimum_realizations(signature)
        if signature not in by_vertices:
            assert result is None, (signature, result)
            rejected += 1
            continue
        cost = by_vertices[signature]
        seen.add(signature)
        assert result is not None, signature
        assert hidden_cost(result.fewest_vertices) == cost, signature
        assert hidden_cost(result.fewest_configurations)[::-1] == by_configurations[signature]
        assert literal_signature(result.fewest_vertices) == signature
        assert literal_signature(result.fewest_configurations) == signature

    assert seen == by_vertices.keys()
    # Inversion alone and nonnegative minors plus cumulative bounds each miss an obstruction.
    assert minimum_realizations((1, 1, 1, 2, 2, 1, 1, 1, 1)) is None
    assert minimum_realizations((4, 1, 3, 1, 2, 2, 3, 4, 6)) is None
    # Raising the floors cannot turn one unforced solution into two solutions.
    assert minimum_realizations((1, 0, 1, 0, 1, 0, 0, 0, 2)) is None

    # Two independent switches have incomparable supplies at forced display 11.
    independent = (1, 1, 2, 1, 2, 1, 2, 2, 4)
    result = minimum_realizations(independent)
    assert result is not None
    for piece in (result.fewest_vertices, result.fewest_configurations):
        assert hidden_cost(piece) == (2, 4)
        assert literal_signature(piece) == independent
    return len(by_vertices), rejected


def main() -> None:
    """Check small Boolean systems and systems with one short hidden chain."""
    check_pin_counterexample()
    for hidden in range(3):
        checked, signatures, singletons = check_network_tables(boolean_tables(hidden))
        print(f"{hidden} hidden Boolean vertices: {checked:,} systems, {signatures:,} signatures "
              f"including {singletons:,} mixed-singleton realizations.")
    for size in (3, 4):
        checked, signatures, singletons = check_network_tables(network_tables((2, 2, size)))
        print(f"A {size}-level hidden chain: {checked:,} systems, {signatures:,} signatures "
              f"including {singletons:,} mixed-singleton realizations.")
    targets = check_singleton_targets()
    lengths = check_singleton_lengths()
    print(f"Realized {targets:,} small mixed-singleton targets and checked {lengths:,} length "
          "searches by exhaustive enumeration.")
    optima, rejected = check_minimum_search()
    print(f"Rejected {rejected:,} unattainable small tables.")
    print(f"Checked both minimum hidden costs for {optima:,} signatures with at most three "
          "unforced solutions and for two independent switches.")


if __name__ == "__main__":
    main()
