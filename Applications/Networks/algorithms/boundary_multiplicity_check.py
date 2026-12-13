#!/usr/bin/env python3
"""Check extension multiplicities and their deficit histograms by enumeration.

Run with python3 -B boundary_multiplicity_check.py.
"""

from collections import Counter
from collections.abc import Iterable
from itertools import combinations, product
from math import prod
from random import Random

from boundary_closure_check import random_network
from boundary_network import Edge, Network, State, bellman, configurations, equilibria


def subsets(points: Iterable[int]) -> Iterable[frozenset[int]]:
    """Enumerate subsets in increasing cardinality."""
    points = tuple(points)
    for size in range(len(points) + 1):
        yield from map(frozenset, combinations(points, size))


def deficit_histogram(piece: Network, display: State,
                      extensions: Iterable[State]) -> Counter[frozenset[int]]:
    """Count which port coordinates require their own request to sustain the display."""
    histogram = Counter()
    for x in extensions:
        supplied = bellman(piece.edges, piece.floors, x)
        deficit = frozenset(p for p, level in enumerate(display) if supplied[p] < level)
        histogram[deficit] += 1
    return histogram


def reachable(successors: list[set[int]], start: int) -> set[int]:
    """Find the thresholds reachable from a single threshold."""
    pending = [start]
    seen = {start}
    while pending:
        new = successors[pending.pop()] - seen
        seen.update(new)
        pending.extend(new)
    return seen


def check_cyclic_components(piece: Network, ports: int,
                            extensions: dict[State, set[State]]) -> None:
    """Compare threshold supports from residual upsets with enumerated extensions."""
    levels = tuple((v, a) for v, size in enumerate(piece.sizes) for a in range(1, size))
    index = {level: i for i, level in enumerate(levels)}
    successors = [set() for _ in levels]
    seeds = {i for i, (v, a) in enumerate(levels) if a <= piece.floors[v]}
    for i, (v, a) in enumerate(levels):
        if a > 1:
            successors[i].add(index[v, a - 1])
    for edge in piece.edges:
        for a in range(1, piece.sizes[edge.target]):
            source = next((k for k, value in enumerate(edge.table) if a <= value), None)
            target = index[edge.target, a]
            if source == 0:
                seeds.add(target)
            elif source is not None:
                successors[index[edge.source, source]].add(target)

    reach = [reachable(successors, i) for i in range(len(levels))]
    remaining = set(range(len(levels)))
    cyclic = []
    while remaining:
        i = min(remaining)
        component = {j for j in reach[i] if i in reach[j]}
        remaining.difference_update(component)
        if len(component) > 1 or i in successors[i]:
            cyclic.append(i)

    for display, solutions in extensions.items():
        visible = {i for i, (v, a) in enumerate(levels) if v < ports and a <= display[v]}
        forbidden = {i for i, (v, a) in enumerate(levels) if v < ports and display[v] < a}
        forced = set().union(*(reach[i] for i in seeds | visible))
        actual = {frozenset(i for i, (v, a) in enumerate(levels) if a <= x[v])
                  for x in solutions if x[:ports] == display}
        predicted = set()
        if forced.isdisjoint(forbidden):
            optional = {i for i in cyclic if i not in forced and reach[i].isdisjoint(forbidden)}
            for choice in subsets(sorted(optional)):
                if all(reach[i].isdisjoint(optional - choice) for i in choice):
                    support = frozenset(forced.union(*(reach[i] for i in choice)))
                    assert support not in predicted, (piece, display, choice)
                    predicted.add(support)
        assert predicted == actual, (piece, display, predicted, actual)


def check_piece(piece: Network, ports: int) -> tuple[int, int]:
    """Check each request and invert its counts to recover every display's histogram."""
    requests = tuple(configurations(piece.sizes[:ports]))
    extensions = {u: equilibria(piece, u) for u in requests}
    counts = {u: Counter(x[:ports] for x in solutions) for u, solutions in extensions.items()}

    for display in requests:
        histogram = deficit_histogram(piece, display,
                                      (x for x in extensions[display] if x[:ports] == display))
        for request in requests:
            predicted = 0
            if all(a <= b for a, b in zip(request, display, strict=True)):
                active = frozenset(p for p in range(ports) if request[p] == display[p])
                predicted = sum(count for deficit, count in histogram.items() if deficit <= active)
            assert predicted == counts[request][display], (piece, display, request, histogram)

        recovered = Counter()
        for active in subsets(p for p, level in enumerate(display) if level > 0):
            request = tuple(level if p in active else 0 for p, level in enumerate(display))
            proper = sum(count for deficit, count in recovered.items() if deficit < active)
            recovered[active] = counts[request][display] - proper
            assert recovered[active] >= 0, (piece, display, active, recovered)
        assert recovered == histogram, (piece, display, histogram, recovered)
    check_cyclic_components(piece, ports, extensions)
    return len(requests) ** 2, len(requests)


def check_switches() -> tuple[int, int]:
    """Compare switches whose unforced counts coincide and whose forced counts differ."""
    independent = Network((2, 2), (0, 0), (Edge(1, 1, (0, 1)), Edge(1, 0, (0, 1))))
    feedback = Network(independent.sizes, independent.floors,
                       independent.edges + (Edge(0, 1, (0, 1)),))
    assert equilibria(independent, (0,)) == equilibria(feedback, (0,)) == {(0, 0), (1, 1)}
    assert equilibria(independent, (1,)) == {(1, 0), (1, 1)}
    assert equilibria(feedback, (1,)) == {(1, 1)}
    queries_a, inversions_a = check_piece(independent, 1)
    queries_b, inversions_b = check_piece(feedback, 1)
    return queries_a + queries_b, inversions_a + inversions_b


def check_posets() -> int:
    """Count antichains via extensions for orders with up to five elements."""
    checked = 0
    for size in range(6):
        pairs = tuple(combinations(range(size), 2))
        for order in subsets(range(len(pairs))):
            less = {pairs[i] for i in order}
            if any((a, d) not in less for a, b in less for c, d in less if b == c):
                continue
            edges = [Edge(v + 1, v + 1, (0, 1)) for v in range(size)]
            edges.extend(Edge(v + 1, w + 1, (0, 1)) for w, v in less)
            edges.extend(Edge(v + 1, 0, (0, 1)) for v in range(size))
            piece = Network((2,) * (size + 1), (0,) * (size + 1), tuple(edges))
            antichains = sum(not any(a in subset and b in subset for a, b in less)
                             for subset in subsets(range(size)))
            assert len(equilibria(piece, (1,))) == antichains, (size, less, antichains)
            checked += 1
    return checked


def one_port_counts(piece: Network) -> tuple[int, int, int]:
    """Count unforced extensions at either display and forced extensions at one."""
    unforced = equilibria(piece)
    a = sum(x[0] == 0 for x in unforced)
    b = len(unforced) - a
    c = len(equilibria(piece, (1,)))
    return a, b, c


def check_one_port_constructions() -> int:
    """Check the sharp one-chain construction for each small feasible count triple."""
    checked = 0
    for a, c in product(range(7), range(1, 8)):
        for b in range(max(c - a, 0), c + 1):
            d = c - b
            m = a + b if d > 0 else max(a, b)
            threshold = a - d if d > 0 else max(a - b, 0)
            edges = (Edge(1, 1, tuple(range(m))),
                     Edge(1, 0, tuple(int(h >= a) for h in range(m))),
                     Edge(0, 1, (0, threshold)))
            if d == 0:
                edges += (Edge(0, 0, (0, 1)),)
            piece = Network((2, m), (0, 0), edges)
            assert one_port_counts(piece) == (a, b, c), (a, b, c, piece)
            assert prod(piece.sizes[1:]) == m
            checked += 1
    return checked


def check_one_port_boolean_networks() -> int:
    """Check necessity and the product lower bound on all Boolean graphs through size three."""
    checked = 0
    for size in range(1, 4):
        sizes = (2,) * size
        pairs = tuple(product(range(size), repeat=2))
        for arcs in subsets(range(len(pairs))):
            # Constant Boolean signals are absorbed into the floors.
            edges = tuple(Edge(*pairs[i], (0, 1)) for i in sorted(arcs))
            for floors in configurations(sizes):
                piece = Network(sizes, floors, edges)
                a, b, c = one_port_counts(piece)
                d = c - b
                assert c >= 1 and 0 <= d <= a, (piece, a, b, c)
                m = a + b if d > 0 else max(a, b)
                assert prod(sizes[1:]) >= m, (piece, a, b, c, m)
                checked += 1
    return checked


def main() -> None:
    """Check the switches, small posets and a deterministic random sample."""
    queries, inversions = check_switches()
    orders = check_posets()
    one_port_triples = check_one_port_constructions()
    boolean_networks = check_one_port_boolean_networks()
    rng = Random(86023)
    samples = 1_000
    for _ in range(samples):
        ports = rng.randrange(4)
        sizes = tuple(rng.randrange(1, 5) for _ in range(ports + rng.randrange(4)))
        piece = random_network(rng, sizes)
        checked, recovered = check_piece(piece, ports)
        queries += checked
        inversions += recovered
    print(f"Checked {queries:,} request/display counts and inverted {inversions:,} histograms "
          f"on {samples:,} random networks and the two switches.")
    print(f"Compared cyclic-component upsets with extensions at {inversions:,} forced displays.")
    print(f"Verified antichain counts for {orders} partial orders.")
    print(f"Checked {one_port_triples} one-port constructions and the lower bound on "
          f"{boolean_networks:,} Boolean networks.")


if __name__ == "__main__":
    main()
