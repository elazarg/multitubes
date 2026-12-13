"""Replay the scaling constructions using the original max-network equations."""

from itertools import product
from math import gcd

from boundary_network import Edge, Network
from two_port_completion import realize_counts, realize_minimum_scale, realize_scaled_counts
from two_port_completion_check import exclusive_signature, replay
from two_port_scaling import family_network, min_scale


def check_scaled() -> None:
    """Replay the reduced bound across positive centers and check the zero-center boundary."""
    tested = reduced = 0
    for f, g, h, k, m in product(range(3), range(3), range(3), range(3), range(1, 4)):
        for i, j in product(range(f * k // m + 1), range(g * h // m + 1)):
            for slack in (0, 1):
                r, s = (f * g + m - 1) // m + slack, (h * k + m - 1) // m + slack
                signature = exclusive_signature((r, f, i, g, m, k, j, h, s))
                result = realize_scaled_counts(signature)
                assert result is not None
                scale, piece = result
                assert scale == m // gcd(m, gcd(f, i, m, k) * gcd(g, j, m, h))
                assert replay(piece) == tuple(scale * count for count in signature)
                tested += 1
                reduced += scale < m

    cases = (
        ((0, 0, 0, 0, 0, 0, 0, 0, 1), 1),
        ((1, 0, 0, 0, 0, 0, 0, 0, 0), None),
        ((1, 1, 0, 0, 0, 0, 1, 1, 2), 1),
        ((1, 0, 1, 1, 0, 1, 0, 0, 2), 1),
        ((1, 2, 0, 3, 6, 2, 0, 3, 1), 1),
        ((1, 1, 0, 4, 4, 1, 1, 4, 1), 2),
        ((1, 4, 1, 1, 4, 4, 0, 1, 1), 2),
        ((1, 1, 0, 2, 2, 1, 1, 2, 1), 2),
        ((1, 1, 0, 1, 2, 1, 0, 1, 1), 1),
        ((0, 1, 0, 1, 2, 1, 0, 1, 1), None),
    )
    for cells, expected in cases:
        signature = exclusive_signature(cells)
        result = realize_minimum_scale(signature)
        if expected is None:
            assert result is None and realize_scaled_counts(signature) is None
        else:
            assert result is not None and result[0] == expected, (signature, result)
            assert replay(result[1]) == tuple(expected * count for count in signature)
            if expected == 1:
                exact = realize_counts(signature)
                assert exact is not None and replay(exact) == signature
    print(f"Replayed {tested:,} scaled tables, including {reduced:,} with a reduced bound.")


def tests() -> None:
    check_scaled()
    count = 0
    for m in (2, 3, 4, 6, 8, 9, 12):
        for j in range(m+1):
            t = min_scale(m, j)
            tops, edges = family_network(m, 1, 1, j, t)
            graph = Network(tuple(x+1 for x in tops), (0,)*len(tops),
                            tuple(Edge(*edge) for edge in edges))
            cells = (1, 1, 0, m, m, 1, j, m, 1)
            assert replay(graph) == exclusive_signature(tuple(t*x for x in cells))
            count += 1
    print("MN3: all nine request counts at", count, "minimum multipliers")


if __name__ == "__main__":
    tests()
