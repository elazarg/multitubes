#!/usr/bin/env python3
"""Check scalar gluing, threshold monitors, and counting bases by enumeration.

Run with python3 -B counting_abstraction_check.py.
"""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

from boundary_closure_check import glue, random_network
from boundary_network import Edge, Network, State, bellman, configurations, equilibria

Histogram = Counter[tuple[State, frozenset[int]]]


def histogram(piece: Network, ports: int) -> Histogram:
    """Count hidden solutions with bounded port supplies by display and deficit set."""
    counts: Histogram = Counter()
    for state in configurations(piece.sizes):
        supplied = bellman(piece.edges, piece.floors, state)
        if supplied[ports:] != state[ports:]:
            continue
        display = state[:ports]
        supply = supplied[:ports]
        if all(a <= z for a, z in zip(supply, display, strict=True)):
            deficit = frozenset(p for p in range(ports) if supply[p] < display[p])
            counts[display, deficit] += 1
    return counts


def pairing(left: Histogram, right: Histogram) -> int:
    """Sum products of equal-display counts whose deficits are disjoint."""
    return sum(a * b for (z, d), a in left.items() for (w, e), b in right.items()
               if z == w and d.isdisjoint(e))


def check_monitors(piece: Network, ports: int) -> int:
    """Enumerate the added Boolean vertex and compare each request and threshold."""
    tuples = tuple(configurations(piece.sizes[:ports]))
    h = len(piece.sizes)
    loop = Edge(h, h, (0, 1))
    sizes = piece.sizes + (2,)
    floors = piece.floors + (0,)
    for threshold in tuples:
        incoming = tuple(Edge(p, h, tuple(int(level > t) for level in range(piece.sizes[p])))
                         for p, t in enumerate(threshold))
        monitored = Network(sizes, floors, piece.edges + (loop,) + incoming)
        for request in tuples:
            baseline = Counter(x[:ports] for x in equilibria(piece, request))
            expected = Counter({
                z: count * (2 if all(a <= b for a, b in zip(z, threshold, strict=True)) else 1)
                for z, count in baseline.items()
            })
            observed = Counter(x[:ports] for x in equilibria(monitored, request))
            assert observed == expected, (piece, request, threshold, observed, expected)
    return len(tuples) ** 2


def basis(sizes: State) -> list[Network]:
    """Form products of constant floors and adjacent-level threshold loops."""
    choices = [[(i, False) for i in range(size)] + [(i, True) for i in range(1, size)]
               for size in sizes]
    pieces = []
    for factors in product(*choices):
        floors = tuple(i - int(loop) for i, loop in factors)
        edges = tuple(Edge(p, p, tuple(i if x >= i else 0 for x in range(sizes[p])))
                      for p, (i, loop) in enumerate(factors) if loop)
        pieces.append(Network(sizes, floors, edges))
    return pieces


def determinant(matrix: list[list[int]]) -> Fraction:
    """Use rational elimination so the determinant comparison is exact."""
    rows = [list(map(Fraction, row)) for row in matrix]
    det = Fraction(1)
    for j, row in enumerate(rows):
        pivot = next((i for i in range(j, len(rows)) if rows[i][j]), None)
        if pivot is None:
            return Fraction(0)
        if pivot != j:
            rows[j], rows[pivot] = rows[pivot], row
            det = -det
        diag = rows[j][j]
        det *= diag
        for i in range(j + 1, len(rows)):
            ratio = rows[i][j] / diag
            if ratio:
                for k in range(j + 1, len(rows)):
                    rows[i][k] -= ratio * rows[j][k]
                rows[i][j] = Fraction(0)
    return det


def check_basis(sizes: State) -> int:
    """Use feasible histogram coordinates and direct equilibrium counts as matrix entries."""
    ports = len(sizes)
    coordinates = [
        (z, frozenset(p for p, flag in enumerate(flags) if flag))
        for z in configurations(sizes)
        for flags in product(*(range(2 if level else 1) for level in z))
    ]
    pieces = basis(sizes)
    assert len(pieces) == len(coordinates)
    counts = [histogram(piece, ports) for piece in pieces]
    histogram_matrix = [[row[c] for c in coordinates] for row in counts]
    connection_matrix = [
        [len(equilibria(glue(left, right, ports))) for right in pieces]
        for left in pieces
    ]
    assert connection_matrix == [[pairing(left, right) for right in counts] for left in counts]
    histogram_det = determinant(histogram_matrix)
    connection_det = determinant(connection_matrix)
    assert abs(histogram_det) == abs(connection_det) == 1, (sizes, histogram_det, connection_det)
    print(f"{sizes}: {len(pieces)} × {len(pieces)}, "
          f"histogram determinant {histogram_det}, connection determinant {connection_det}")
    return len(pieces) ** 2


def main() -> None:
    rng = Random(31903)
    trials = 120
    monitor_checks = 0
    for _ in range(trials):
        ports = rng.randrange(4)
        shared = tuple(rng.randrange(1, 5) for _ in range(ports))
        left, right = (random_network(rng, shared + (2, rng.randrange(1, 4))) for _ in range(2))
        predicted = pairing(histogram(left, ports), histogram(right, ports))
        actual = len(equilibria(glue(left, right, ports)))
        assert predicted == actual, (left, right, predicted, actual)
        monitor_checks += check_monitors(left, ports)

    basis_checks = sum(check_basis(sizes) for sizes in ((2, 2), (2, 3), (2, 2, 2), (1, 3)))
    print(f"Checked {trials} glued pairs with private vertices, {basis_checks} basis pairings, "
          f"and {monitor_checks} request/threshold pairs.")


if __name__ == "__main__":
    main()
