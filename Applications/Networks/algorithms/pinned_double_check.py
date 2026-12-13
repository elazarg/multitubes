"""Compare the scale-two optimum with exhaustive orientations and Bellman replay."""

from itertools import combinations, product
from math import prod

from boundary_network import equilibria
from pinned_double import minimum_doubled_top, realize_doubled


def check_orientations() -> None:
    """Compare with every orientation of every connected cyclic graph on 3 to 5 ports."""
    checked = 0
    for vertices in range(3, 6):
        pairs = tuple(combinations(range(vertices), 2))
        for size in range(vertices, len(pairs) + 1):
            for edges in combinations(pairs, size):
                reached = {0}
                while True:
                    expanded = reached | {v for edge in edges if reached.intersection(edge)
                                          for v in edge}
                    if expanded == reached:
                        break
                    reached = expanded
                if len(reached) < vertices:
                    continue
                minima = {}
                for selected in product(*edges):
                    degrees = tuple(selected.count(i) for i in range(vertices))
                    for n in (2, 3, 5):
                        count = prod((n // 2) ** d + ((n + 1) // 2) ** d for d in degrees)
                        minima[n] = min(count, minima.get(n, count))
                for n, expected in minima.items():
                    assert minimum_doubled_top(vertices, edges, n) == expected, (edges, n)
                checked += 1
    print(f"Matched exhaustive orientation minima on {checked} labelled graphs.")


def _replay(vertices: int, edges: tuple[tuple[int, int], ...], n: int, d: int | None) -> None:
    """Read the observed counts from the original max-equations."""
    network = realize_doubled(vertices, edges, n, d)
    assert network is not None
    counts = {}
    for state in equilibria(network):
        mask = sum(bit << port for port, bit in enumerate(state[:vertices]))
        counts[mask] = counts.get(mask, 0) + 1
    assert counts[0] == 2
    assert all(counts[1 << port] == 2 for port in range(vertices))
    assert all(counts[(1 << a) | (1 << b)] == 2 * n for a, b in edges)
    expected = minimum_doubled_top(vertices, edges, n) if d is None else 2 * d
    assert counts[(1 << vertices) - 1] == expected, (edges, n, d, counts)


def check_four_port_rounding() -> None:
    """Try every increasing square of total six independently on all six edges."""
    squares = [(a, b, c, d) for a, b, c, d in product(range(1, 4), repeat=4)
               if a <= min(b, c) and max(b, c) <= d and a + b + c + d == 6]
    edges = tuple(combinations(range(4), 2))
    assignments = [tuple(2 * bits[i] + bits[j] for i, j in edges)
                   for bits in product(range(2), repeat=4)]
    best = min(sum(prod(table[index] for table, index in zip(tables, row, strict=True))
                   for row in assignments) for tables in product(squares, repeat=len(edges)))
    assert best == minimum_doubled_top(4, edges, 3) == 225


def check_witnesses() -> None:
    """Check raw minima, rounding at odd minima, and larger top counts."""
    triangle = ((0, 1), (1, 2), (2, 0))
    branched = triangle + ((2, 3), (3, 4))
    clique = tuple(combinations(range(4), 2))
    cases = ((3, triangle, 2, 8), (3, triangle, 3, 27), (5, branched, 3, 243),
             (4, clique, 3, 225), (4, clique, 4, 1024))
    for vertices, edges, n, minimum in cases:
        assert minimum_doubled_top(vertices, edges, n) == minimum
        assert realize_doubled(vertices, edges, n, (minimum - 1) // 2) is None
        _replay(vertices, edges, n, None)
        _replay(vertices, edges, n, (minimum + 1) // 2)
        _replay(vertices, edges, n, (minimum + 1) // 2 + 1)
    print("Replayed 15 scale-two witnesses against the original equations.")


if __name__ == "__main__":
    check_orientations()
    check_four_port_rounding()
    check_witnesses()
