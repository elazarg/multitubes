"""Realize two-port extension counts with a vanishing mixed pinned count."""

from boundary_network import Edge, Network


def _realize_missing_10(signature: tuple[int, ...]) -> Network | None:
    """Construct the witness with port p implying port q."""
    a, x, b, y, c, z, u, v, d = signature
    if (c != 0 or y != 0 or d == 0 or u != z or v != d
            or not 0 <= b - x <= a or not 0 <= d - z <= b):
        return None

    p, q, hidden = range(3)
    p_supply = a + x
    size = p_supply + z
    edges = (
        Edge(p, q, (0, 1)),
        Edge(q, hidden, (0, p_supply - b)),
        Edge(p, hidden, (0, p_supply - (d - z))),
        Edge(hidden, q, (0,) * a + (1,) * (size - a)),
        Edge(hidden, p, (0,) * p_supply + (1,) * z),
        Edge(hidden, hidden, tuple(range(size))),
    )
    return Network((2, 2, size), (0, 0, 0), edges)


def realize_comparable(signature: tuple[int, ...]) -> Network | None:
    """Return a witness exactly for feasible signatures with b = 0 or c = 0.

    Within each display group 00, 01, 10, 11, the signature gives the counts
    for the requests below that display in lexicographic order.
    """
    if len(signature) != 9 or any(count < 0 for count in signature):
        return None
    if signature[4] == 0:
        return _realize_missing_10(signature)
    if signature[2] != 0:
        return None

    swapped = (0, 3, 4, 1, 2, 5, 7, 6, 8)
    piece = _realize_missing_10(tuple(signature[index] for index in swapped))
    if piece is None:
        return None
    vertices = (1, 0, 2)
    return Network(tuple(piece.sizes[index] for index in vertices),
                   tuple(piece.floors[index] for index in vertices),
                   tuple(Edge(vertices[edge.source], vertices[edge.target], edge.table)
                         for edge in piece.edges))
