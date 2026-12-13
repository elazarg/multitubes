"""Exact scale-three top counts for graph-indexed pinned observations."""

from collections.abc import Iterable

from boundary_network import Network
from pinned_double import _balanced_orientation, _realize_balanced


def minimum_tripled_top(vertices: int, edges: Iterable[tuple[int, int]], n: int) -> int:
    """Return the minimum top count with empty and singles 3 and edge counts 3*n.

    Require n >= 3 and a simple connected graph with a cycle.
    """
    _, minimum = _balanced_orientation(vertices, edges, n, 3)
    return minimum


def realize_tripled(
    vertices: int, edges: Iterable[tuple[int, int]], n: int, d: int | None = None
) -> Network | None:
    """Construct a witness attaining the minimum top count or the requested top 3*d.

    With d omitted, return the minimum witness. Return None when 3*d is too small.
    The witness uses explicit chain tables.
    """
    return _realize_balanced(vertices, edges, n, 3, d)
