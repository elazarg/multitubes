"""Check scale-three edge rounding, orientation minima and explicit witnesses."""

from collections.abc import Iterator
from itertools import combinations, product
from math import prod

from boundary_network import equilibria
from pinned_double import _adjacency
from pinned_triple import minimum_tripled_top, realize_tripled


def _matrices(total: int) -> Iterator[tuple[int, ...]]:
    """Generate positive increasing 3×3 matrices with nonnegative adjacent minors."""
    cells: list[int] = []

    def extend(remaining: int) -> Iterator[tuple[int, ...]]:
        index = len(cells)
        if index == 9:
            if remaining == 0:
                yield tuple(cells)
            return
        row, column = divmod(index, 3)
        above = cells[index - 3] if row else 1
        left = cells[index - 1] if column else 1
        lo = max(above, left)
        if row and column:
            corner = cells[index - 4]
            lo = max(lo, (above * left + corner - 1) // corner)
        # Every cell to the southeast must be at least as large as this one.
        maximum = min(remaining - (8 - index), remaining // ((3 - row) * (3 - column)))
        for value in range(lo, maximum + 1):
            cells.append(value)
            yield from extend(remaining - value)
            cells.pop()

    yield from extend(total)


def check_rounding() -> None:
    """Check stochastic domination over all upper sets in small LSM matrices."""
    upper_sets = []
    for mask in range(1 << 9):
        up = {index for index in range(9) if mask >> index & 1}
        if all((i % 3 == 2 or i + 1 in up) and (i // 3 == 2 or i + 3 in up) for i in up):
            upper_sets.append(tuple(sorted(up)))
    checked = 0
    for n in range(3, 15):
        low, remainder = divmod(n, 3)
        weights = (low,) * (3 - remainder) + (low + 1,) * remainder
        candidates = tuple(tuple(sum(weights[index // 3 if rows else index % 3]
                                     for index in up) for up in upper_sets)
                           for rows in (True, False))
        for matrix in _matrices(3 * n):
            masses = tuple(sum(matrix[i] for i in up) for up in upper_sets)
            assert any(all(a >= b for a, b in zip(masses, stripe, strict=True))
                       for stripe in candidates), (n, matrix)
            checked += 1
    print(f"Verified edge rounding on {checked:,} increasing log-supermodular matrices.")


def check_orientations() -> None:
    """Compare with every orientation of every connected cyclic graph on 3 to 5 ports."""
    checked = 0
    for vertices in range(3, 6):
        pairs = tuple(combinations(range(vertices), 2))
        for size in range(vertices, len(pairs) + 1):
            for edges in combinations(pairs, size):
                try:
                    _adjacency(vertices, edges)
                except ValueError:
                    continue
                minima = {}
                for selected in product(*edges):
                    degrees = tuple(selected.count(i) for i in range(vertices))
                    for n in (3, 4, 5):
                        low, r = divmod(n, 3)
                        count = prod((3 - r) * low ** d + r * (low + 1) ** d for d in degrees)
                        minima[n] = min(count, minima.get(n, count))
                for n, expected in minima.items():
                    assert minimum_tripled_top(vertices, edges, n) == expected, (edges, n)
                checked += 1
    print(f"Matched exhaustive orientation minima on {checked} labelled graphs.")


def _replay(vertices: int, edges: tuple[tuple[int, int], ...], n: int, d: int | None) -> None:
    network = realize_tripled(vertices, edges, n, d)
    assert network is not None
    counts = {}
    for state in equilibria(network):
        mask = sum(bit << port for port, bit in enumerate(state[:vertices]))
        counts[mask] = counts.get(mask, 0) + 1
    assert counts[0] == 3
    assert all(counts[1 << port] == 3 for port in range(vertices))
    assert all(counts[(1 << a) | (1 << b)] == 3 * n for a, b in edges)
    expected = minimum_tripled_top(vertices, edges, n) if d is None else 3 * d
    assert counts[(1 << vertices) - 1] == expected, (edges, n, d, counts)


def check_witnesses() -> None:
    """Check raw minima, rounding to a multiple of three and positive slack."""
    triangle = ((0, 1), (1, 2), (2, 0))
    branched = triangle + ((2, 3),)
    clique = tuple(combinations(range(4), 2))
    cases = ((3, triangle, 3, 27), (3, triangle, 4, 64), (4, branched, 5, 625),
             (4, clique, 4, 576), (4, clique, 5, 2025))
    for vertices, edges, n, minimum in cases:
        assert minimum_tripled_top(vertices, edges, n) == minimum
        assert realize_tripled(vertices, edges, n, (minimum - 1) // 3) is None
        _replay(vertices, edges, n, None)
        _replay(vertices, edges, n, (minimum + 2) // 3 + 1)
    print("Replayed 10 scale-three witnesses against the original equations.")


if __name__ == "__main__":
    check_rounding()
    check_orientations()
    check_witnesses()
