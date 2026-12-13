"""Verify graph equality allocation certificates and replay their pinned counts."""

from collections.abc import Iterator
from itertools import combinations, product
from math import gcd, prod
from random import Random

from boundary_network import Network, equilibria
from pinned_double import _adjacency
from pinned_equality import EqualityObstruction, equality_by_blocks, find_allocations, realize_equality


def _demand(t: int, n: int) -> Iterator[tuple[int, int, int]]:
    """Read the token parameters independently by direct prime and valuation tests."""
    for prime in range(2, t + 1):
        if any(prime % divisor == 0 for divisor in range(2, prime)):
            continue
        capacity = sum(t % prime ** power == 0 for power in range(1, t.bit_length()))
        demand = sum(t % prime ** power == 0 and n % prime ** power != 0
                     for power in range(1, t.bit_length()))
        if demand:
            yield prime, capacity, demand


def _check_allocation(vertices: int, edges: tuple[tuple[int, int], ...], t: int, n: int) -> None:
    result = find_allocations(vertices, edges, t, n)
    masks = tuple((1 << a) | (1 << b) for a, b in edges)
    obstructed = any(
        demand * sum(edge & mask == edge for edge in masks) > capacity * mask.bit_count()
        for _, capacity, demand in _demand(t, n) for mask in range(1 << vertices)
    )
    assert isinstance(result, EqualityObstruction) == obstructed, (edges, t, n, result)
    if isinstance(result, EqualityObstruction):
        inside = sum(a in result.vertices and b in result.vertices for a, b in edges)
        assert t ** len(result.vertices) % (t // gcd(t, n)) ** inside
    else:
        factors = [1] * vertices
        for (a, b), (first, second) in zip(edges, result, strict=True):
            assert n * first * second % t == 0
            factors[a] *= first
            factors[b] *= second
        assert all(t % value == 0 for value in factors)


def check_allocations() -> None:
    """Compare the augmenting paths with every induced-set inequality on small graphs."""
    checked = 0
    for vertices in range(3, 5):
        pairs = tuple(combinations(range(vertices), 2))
        for edge_count in range(vertices, len(pairs) + 1):
            for edges in combinations(pairs, edge_count):
                try:
                    _adjacency(vertices, edges)
                except ValueError:
                    continue
                for n in range(1, 14):
                    for t in range(1, n + 1):
                        _check_allocation(vertices, edges, t, n)
                        checked += 1
    clique = tuple(combinations(range(6), 2))
    _check_allocation(6, clique, 4, 6)
    assert realize_equality(6, clique, 4, 6) is None
    extended = clique + tuple((0, leaf) for leaf in range(6, 11))
    _check_allocation(11, extended, 4, 6)
    failure = find_allocations(11, extended, 4, 6)
    assert isinstance(failure, EqualityObstruction) and len(failure.vertices) < 11
    print(f"Compared {checked} token allocations with exhaustive induced-set inequalities.")


def check_blocks() -> None:
    """Compare unequal edge counts against exhaustive divisibility and local messages."""
    rng = Random(331)
    blocks = (((0, 1), (1, 2), (2, 0)), ((0, 3), (3, 4), (4, 0)), ((3, 5),))
    edges = sum(blocks, ())
    for _ in range(400):
        t = rng.randint(1, 50)
        counts = tuple(rng.randint(t, 2 * t) for _ in edges)
        demands = tuple(t // gcd(t, n) for n in counts)

        def passes(mask: int) -> bool:
            need = prod(d for (a, b), d in zip(edges, demands, strict=True)
                        if (mask >> a) & (mask >> b) & 1)
            return t ** mask.bit_count() % need == 0

        expected = all(map(passes, range(64)))
        result = find_allocations(6, edges, t, counts)
        assert equality_by_blocks(6, blocks, t, counts) == expected
        if isinstance(result, EqualityObstruction):
            assert not expected and not passes(sum(1 << i for i in result.vertices))
        else:
            assert expected
            factors = [1] * 6
            for (a, b), (i, j), d in zip(edges, result, demands, strict=True):
                assert i * j == d
                factors[a] *= i
                factors[b] *= j
            assert all(t % value == 0 for value in factors)
    # Even with no tokens to assign, the proposed block structure must be valid.
    try:
        equality_by_blocks(6, [(edge,) for edge in edges], 1, 2)
    except ValueError as error:
        assert "forest" in str(error)
    else:
        raise AssertionError("Accepted a cycle in the incidence graph.")
    # No prime factorization of this common divisor is required.
    h = (2 ** 127 - 1) * (2 ** 521 - 1)
    assert equality_by_blocks(6, blocks, h ** 2, h ** 2 + h)
    assert not equality_by_blocks(6, blocks, h, h + 1)
    print("Checked local and global solvers for 400 heterogeneous inputs and large divisors.")


def _factorized_count(network: Network, fixed: dict[int, int]) -> int:
    """Count solutions by replaying the original tables in each unfixed component."""
    edges = network.edges
    free = set(range(len(network.sizes))) - fixed.keys()
    neighbors = {vertex: set() for vertex in free}
    for edge in edges:
        a, b = edge.source, edge.target
        if a in free and b in free:
            neighbors[a].add(b)
            neighbors[b].add(a)
        if a in fixed and b in fixed and edge.table[fixed[a]] > fixed[b]:
            return 0

    count = 1
    while free:
        queue = [free.pop()]
        for vertex in queue:
            unseen = neighbors[vertex] & free
            free -= unseen
            queue.extend(unseen)
        component = set(queue)
        constraints = [edge for edge in edges
                       if edge.source in component or edge.target in component]
        ranges = [range(network.floors[v], network.sizes[v]) for v in queue]
        matches = 0
        for levels in product(*ranges):
            state = fixed | dict(zip(queue, levels, strict=True))
            if all(edge.table[state[edge.source]] <= state[edge.target]
                   for edge in constraints):
                matches += 1
        count *= matches
    return count


def _replay(vertices: int, edges: tuple[tuple[int, int], ...], t: int, n: int | tuple[int, ...],
            slack: int = 0) -> None:
    counts = (n,) * len(edges) if isinstance(n, int) else n
    top = prod(counts) // t ** (len(edges) - vertices)
    witness = realize_equality(vertices, edges, t, n, top + slack)
    assert witness is not None
    observations = [((), t)] + [((i,), t) for i in range(vertices)]
    observations += [(edge, t * x) for edge, x in zip(edges, counts, strict=True)]
    observations.append((tuple(range(vertices)), top + slack))
    for marks, expected in observations:
        fixed = {vertex: int(vertex in marks) for vertex in range(vertices)}
        if slack:
            extra = len(witness.sizes) - 1
            actual = sum(_factorized_count(witness, fixed | {extra: level})
                         for level in range(witness.sizes[extra]))
        else:
            actual = _factorized_count(witness, fixed)
        assert actual == expected, (t, n, marks, actual, expected)


def check_witnesses() -> None:
    """Verify explicit witnesses, including nondividing and multiple-prime scales."""
    triangle = ((0, 1), (1, 2), (2, 0))
    clique = tuple(combinations(range(4), 2))
    witness = realize_equality(3, triangle, 2, 3, 28)
    assert witness is not None
    states = equilibria(witness)
    counts = [0] * 8
    for a, b, c, *_ in states:
        counts[4 * a + 2 * b + c] += 1
    assert counts == [2, 2, 2, 6, 2, 6, 6, 28]

    # Charging the whole scale t to one endpoint could cover only four of the
    # six edges of K4. The prime deficit is smaller and gives a feasible allocation.
    assert all(max(choice.count(vertex) for vertex in range(4)) > 1 for choice in product(*clique))
    assert not isinstance(find_allocations(4, clique, 4, 6), EqualityObstruction)
    assert realize_equality(4, clique, 4, 6, 2915) is None
    for t, n, slack in ((1, 2, 0), (4, 6, 3), (6, 12, 0), (36, 42, 0)):
        _replay(4, clique, t, n, slack)
    _replay(4, clique, 6, (7, 8, 9, 10, 12, 15))
    print("Verified Bellman and factorized replay of six equality witnesses.")


if __name__ == "__main__":
    check_allocations()
    check_blocks()
    check_witnesses()
