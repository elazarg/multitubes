"""Exact colour PPT interval when one opposite-colour gate has variable phase."""

from collections.abc import Iterable, Sequence
from fractions import Fraction

if __package__:
    from .graph_ppt import ppt
    from .phase_response import _partition
else:
    from graph_ppt import ppt
    from phase_response import _partition


def phase_interval(
    coherences: Sequence[Fraction | int],
    edges: Iterable[tuple[int, int]],
    pair: tuple[int, int],
    order: Sequence[int] | None = None,
) -> tuple[Fraction, Fraction] | None:
    """Return the closed interval of sin²(angle/2) passing PPT, or None if empty.

    The variable pair is additional to the listed CZ edges. Their union must
    be a simple bipartite graph. Zero coherences and separate components are
    allowed. The result also tests simultaneous PPT across all cuts.
    """
    levels = tuple(map(Fraction, coherences))
    n = len(levels)
    perm = tuple(range(n)) if order is None else tuple(order)
    graph = tuple(edges)
    # Validate even the zero-coherence vertices and the variable pair.
    ppt([0]*n, graph+(pair,), perm)
    if any(not 0 <= t <= 1 for t in levels):
        raise ValueError("Coherences must lie in [0, 1].")
    i, j = sorted(pair)
    for k in (i, j):
        deletion = list(levels)
        deletion[k] = Fraction(0)
        if not ppt(deletion, graph, perm):
            return None
    zero, one = Fraction(0), Fraction(1)
    if not levels[i] or not levels[j]:
        return zero, one

    adjacency = [set() for _ in levels]
    for a, b in graph:
        if levels[a] and levels[b]:
            adjacency[a].add(b)
            adjacency[b].add(a)
    component = {i, j}
    queue = [i, j]
    for a in queue:
        for b in adjacency[a] - component:
            component.add(b)
            queue.append(b)
    idx = {a: k for k, a in enumerate(sorted(component))}
    edges_here = {(idx[a], idx[b]) for a in component for b in adjacency[a] if a < b}
    order_here = tuple(idx[a] for a in perm if a in component)
    i, j = idx[i], idx[j]
    value, marks, joint = _partition([levels[a] for a in idx], edges_here,
                                     [*sorted(edges_here), (i, j)], order_here)
    D = joint[i, j]
    B, C = D-marks[i], D-marks[j]
    A = value+B+C-D
    assert A > 0 and min(B, C) > 0 and D >= 0
    lo = max(zero, ((B+C)**2-(A+D)**2)/(4*B*C))
    hi = min(one, ((A-D)**2-(B-C)**2)/(4*B*C))
    return (lo, hi) if lo <= hi else None
