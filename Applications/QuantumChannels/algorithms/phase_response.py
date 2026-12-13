"""Exact second-order response to controlled-phase errors at a color PPT threshold."""

from collections.abc import Iterable, Sequence
from fractions import Fraction

if __package__:
    from .graph_ppt import ppt
else:
    from graph_ppt import ppt


Edge = tuple[int, int]


def _partition(levels, edges, pairs, order):
    """Contract Z and differentiate all singleton and pair factors without division."""
    n = len(order)
    position = {v: i for i, v in enumerate(order)}
    buckets = [[] for _ in order]
    tables = []
    steps = []

    def store(scope, values):
        index = len(tables)
        tables.append(values)
        if scope:
            buckets[min(position[v] for v in scope)].append((index, scope))
        return index

    for i, t in enumerate(levels):
        store((i,), [1, -t])
    for pair in pairs:
        store(pair, [1, 1, 1, -1 if pair in edges else 1])

    for i, v in enumerate(order):
        inputs = buckets[i]
        union = set().union(*(scope for _, scope in inputs))
        rest = tuple(sorted(union - {v}))
        offsets = {u: j for j, u in enumerate((v,) + rest)}
        output = [0] * (1 << len(rest))
        dest = store(rest, output)
        for mask in range(2 * len(output)):
            value = 1
            factors = []
            for index, scope in inputs:
                slot = sum(((mask >> offsets[u]) & 1) << j for j, u in enumerate(scope))
                factors.append((index, slot, value))
                value *= tables[index][slot]
            output[mask >> 1] += value
            steps.append((dest, mask >> 1, factors))

    # The graph is connected. Only the last table has empty scope.
    adjoint = [[0] * len(row) for row in tables]
    adjoint[-1][0] = 1
    for dest, slot, factors in reversed(steps):
        tail = adjoint[dest][slot]
        for index, pos, prefix in reversed(factors):
            adjoint[index][pos] += prefix * tail
            tail *= tables[index][pos]
    marked = [table[-1] * adj[-1] for table, adj in zip(tables, adjoint, strict=True)]
    return tables[-1][0], marked[:n], dict(zip(pairs, marked[n:n + len(pairs)], strict=True))


def phase_response(
    coherences: Sequence[Fraction | int],
    edges: Iterable[Edge],
    extra_pairs: Iterable[Edge] = (),
    order: Sequence[int] | None = None,
) -> dict[Edge, Fraction]:
    """Return coefficients of squared angle errors in the critical coherence scale.

    The input must be a connected, positive-coherence bipartite CZ graph at
    its exact color PPT boundary. Change each controlled phase from pi to
    pi + delta (from zero to delta for extra opposite-color pairs). Scale
    all coherences by a common s. The new PPT threshold is
    s = 1 + sum(response[e] * delta[e]**2) + O(norm(delta)**4).
    See local-separability.md for when this also tracks full separability.
    Keys are sorted pairs. The elimination width includes the extra pairs.
    """
    levels = tuple(map(Fraction, coherences))
    n = len(levels)
    permutation = tuple(range(n)) if order is None else tuple(order)
    graph = tuple(edges)
    if n < 2 or not all(levels) or not ppt(levels, graph, permutation):
        raise ValueError("Expected positive coherences at a passing color threshold.")
    adjacency = [set() for _ in levels]
    for i, j in graph:
        adjacency[i].add(j)
        adjacency[j].add(i)
    colors = {0: 0}
    queue = [0]
    for i in queue:
        for j in adjacency[i]:
            if j not in colors:
                queue.append(j)
                colors[j] = 1 - colors[i]
    if len(colors) != n:
        raise ValueError("The graph must be connected.")
    actual = {(min(i, j), max(i, j)) for i, j in graph}
    pairs = actual.copy()
    for i, j in extra_pairs:
        if (type(i) is not int or type(j) is not int or i not in colors or j not in colors
                or colors[i] == colors[j]):
            raise ValueError("An extra pair must join opposite colors.")
        pairs.add((min(i, j), max(i, j)))
    value, singles, joint = _partition(levels, actual, sorted(pairs), permutation)
    if value:
        raise ValueError("The all-minus eigenvalue must vanish exactly.")
    one = [-2 * x for x in singles]
    scale = 8 * sum(one)
    result = {}
    for (i, j), both in joint.items():
        two = one[i] + one[j] + 4 * both
        result[i, j] = (two - (one[i] - one[j])**2 / two) / scale
    return result
