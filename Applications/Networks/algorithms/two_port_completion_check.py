#!/usr/bin/env python3
"""Compare the two-port synthesis algorithms with enumeration and replay every witness."""

from collections import Counter
from collections.abc import Iterator
from itertools import product

from boundary_network import Network, State, bellman
from two_port_completion import realize_counts
from two_port_multiplicity_check import QUERIES, literal_signature, network_tables, small_targets
from two_port_obstruction_check import candidate_histograms, realize_histograms
from two_port_search import minimum_realizations


def histogram_signature(cells: State) -> State:
    """Read request counts from the status histogram in row-major order."""
    a, b, c, d, e, f, g, h, i = cells
    return a, c, b + c, g, d + g, i, h + i, f + i, e + f + h + i


def exclusive_signature(cells: State) -> State:
    """Recover the histogram by letting each free mark be off or deficient."""
    a, b, c, d, e, f, g, h, i = cells
    return histogram_signature((a + b + d + e, b + e, c + f, d + e, e, f, g + h, h, i))


def replay(piece: Network) -> State:
    """Solve the actual equations by exhaustive interval subdivision at each request."""
    def visit(lower: State, upper: State) -> Iterator[State]:
        while True:
            # Monotonicity encloses every fixed point in this box between its endpoint images.
            low = tuple(map(max, lower, bellman(piece.edges, floors, lower)))
            high = tuple(map(min, upper, bellman(piece.edges, floors, upper)))
            if any(x > y for x, y in zip(low, high, strict=True)):
                return
            if low == lower and high == upper:
                break
            lower, upper = low, high
        for i, (x, y) in enumerate(zip(low, high, strict=True)):
            if x < y:
                mid = (x + y) // 2
                yield from visit(low, high[:i] + (mid,) + high[i + 1:])
                yield from visit(low[:i] + (mid + 1,) + low[i + 1:], high)
                return
        assert bellman(piece.edges, floors, low) == low
        yield low

    counts = {}
    for request in product(range(2), repeat=2):
        floors = tuple(map(max, request, piece.floors[:2])) + piece.floors[2:]
        counts[request] = Counter(x[:2] for x in visit(floors, tuple(s - 1 for s in piece.sizes)))
    return tuple(counts[u][z] for u, z in QUERIES)


def check_saturation() -> None:
    """All and only the multiples of m survive in the specified family."""
    tested = 0
    for r, s, m in product(range(1, 4), range(1, 4), range(2, 6)):
        for j in range(m * r * s + 1):
            cells = (r, 1, 0, m * r, m, 1, j, m * s, s)
            for data in (cells, tuple(cells[3 * (i % 3) + i // 3] for i in range(9))):
                signature = exclusive_signature(data)
                piece = realize_counts(signature)
                assert (piece is not None) == (j % m == 0), signature
                if piece is not None:
                    assert replay(piece) == signature, (piece, signature)
                else:
                    assert minimum_realizations(signature) is None
                tested += 1
    print(f"Checked {tested:,} divisibility targets in both orientations.")


def check_comparable() -> None:
    """Check tables with a missing mixed display, including forced and coincident marks."""
    seen = set()
    for sizes in ((2, 2), (2, 2, 2), (2, 2, 2, 2), (2, 2, 3), (2, 2, 4)):
        for signature, _ in network_tables(sizes):
            if not signature[2] or not signature[4]:
                seen.add(signature)
    for signature in seen:
        piece = realize_counts(signature)
        assert piece is not None and literal_signature(piece) == replay(piece) == signature
    for signature in small_targets():
        if not signature[2] or not signature[4]:
            assert (realize_counts(signature) is not None) == (signature in seen), signature
    print(f"Replayed {len(seen):,} tables with a missing mixed display.")


def main() -> None:
    check_saturation()
    check_comparable()
    realized = realize_histograms(11)
    tested = 0
    for n in range(1, 12):
        for cells in candidate_histograms(n):
            signature = histogram_signature(cells)
            piece = realize_counts(signature)
            assert (piece is not None) == (cells in realized[n]), signature
            if piece is not None:
                assert replay(piece) == signature, (piece, signature)
                tested += 1
    print(f"Replayed all four requests on {tested:,} feasible incomparable tables.")


if __name__ == "__main__":
    main()
