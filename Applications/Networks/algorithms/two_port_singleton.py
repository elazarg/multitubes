"""Realize two-port extension counts with a singleton mixed pinned fiber."""

from boundary_network import Edge, Network


def mixed_lengths(a: int, c: int, d: int, left: int | None,
                  right: int | None) -> tuple[int, int] | None:
    """Complete the residual chain lengths subject to the sum and product bounds."""
    if left is not None and not 1 <= left <= d:
        return None
    if right is not None and not 1 <= right <= a:
        return None
    if a < 1:
        return None

    if left is None and right is None:
        total = min(a + d, c + 1)
        # At a fixed sum the product is maximized by the closest feasible pair.
        left = min(max(total // 2, total - a, 1), d, total - 1)
        right = total - left
    elif left is None:
        left = (c + right - 1) // right
    elif right is None:
        right = (c + left - 1) // left

    if 1 <= left <= d and 1 <= right <= a and left + right - 1 <= c <= left * right:
        return left, right
    return None


def _chain_realization(a: int, c: int, d: int, p_loop: int, q_loop: int,
                       lengths: tuple[int, int] | None) -> Network:
    """Use the lengths of two active final segments as the hidden chain levels."""
    p, q, left, right = range(4)
    sizes = (2, 2, d, max(a, 1))
    floors = (0, int(a == 0), 0, 0)
    identity = (0, 1)
    edges = [Edge(left, left, tuple(range(d))), Edge(right, right, tuple(range(max(a, 1)))),
             Edge(left, p, (0,) + (1,) * (d - 1)), Edge(q, right, (0, max(a - 1, 0)))]
    if p_loop:
        edges.append(Edge(p, p, identity))
    if q_loop:
        edges.append(Edge(q, q, identity))
    if lengths is None:
        if a > 0:
            edges.append(Edge(p, q, identity))
    else:
        l, r = lengths
        edges.extend((Edge(left, q, (0,) * l + (1,) * (d - l)), Edge(p, right, (0, a - r))))
        missing = l * r - c
        # Pack the missing pairs into the last rows, giving a monotone staircase.
        extra = (max(0, min(r - 1, missing - (l - 1 - s) * (r - 1))) for s in range(1, l))
        staircase = (0,) + tuple(a - r + amount if amount else 0 for amount in extra)
        edges.append(Edge(left, right, staircase + (staircase[-1],) * (d - l)))
    return Network(sizes, floors, tuple(edges))


def _realize_01(signature: tuple[int, ...]) -> Network | None:
    """Realize a valid signature with N(01,01) equal to one."""
    a, q_loop, b, p_unforced, c, both_unforced, q_forced, p_forced, d = signature
    p_loop = 1 + q_forced - d
    if b != 1 or not 0 <= p_loop <= 1 or not 0 <= q_loop <= 1 or d < 1:
        return None

    if c == 0:
        if (a < 1 - q_loop or p_unforced != 0 or p_forced != d
                or both_unforced != q_forced):
            return None
        return _chain_realization(a, c, d, p_loop, q_loop, None)

    if (p_loop and p_unforced != c) or (q_loop and p_forced != d):
        return None
    left = None if q_loop else d - p_forced
    right = None if p_loop else c - p_unforced
    expected_unforced = q_forced if q_loop else p_forced
    if both_unforced != expected_unforced:
        return None
    lengths = mixed_lengths(a, c, d, left, right)
    if lengths is None:
        return None
    return _chain_realization(a, c, d, p_loop, q_loop, lengths)


def realize_singleton(signature: tuple[int, ...]) -> Network | None:
    """Return a realization exactly for feasible signatures with a mixed singleton.

    Within each display group 00, 01, 10, 11, the signature gives the counts
    for the requests below that display in lexicographic order.
    """
    if len(signature) != 9 or any(count < 0 for count in signature):
        return None
    if signature[2] == 1:
        return _realize_01(signature)
    if signature[4] != 1:
        return None

    swapped = (0, 3, 4, 1, 2, 5, 7, 6, 8)
    piece = _realize_01(tuple(signature[i] for i in swapped))
    if piece is None:
        return None
    vertices = (1, 0, 2, 3)
    return Network(piece.sizes, tuple(piece.floors[i] for i in vertices),
                   tuple(Edge(vertices[edge.source], vertices[edge.target], edge.table)
                         for edge in piece.edges))
