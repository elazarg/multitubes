"""Certify separability from the finite trees of nonbacktracking walks.

The lower certificate works on any simple graph. The two-sided interval
also requires bipartiteness and tree balls of the indicated depth.
See local-threshold.md. Use rational inputs and moderate depths, since
exact fractions on a branching computation tree can grow rapidly.
"""

from fractions import Fraction as Q
from math import prod


def _graph(n, edges):
    g = [set() for _ in range(n)]
    for i, j in edges:
        if not (0 <= i < n and 0 <= j < n) or i == j or j in g[i]:
            raise ValueError("Provide the edges of a simple graph once each.")
        g[i].add(j)
        g[j].add(i)
    return g


def _r(x):
    return (1 + x) / (1 - x)


def _updates(g, arcs, messages):
    # Include a copy of the root recurrence with no forbidden neighbour.
    all_products = [prod((_r(messages[j, i]) for j in row), start=Q(1))
                    for i, row in enumerate(g)]
    return {(i, j): all_products[i] / (_r(messages[j, i]) if j is not None else 1)
            for i, j in arcs}


def _certificate(g, levels, depth, check_only=False):
    if depth < 1:
        raise ValueError("Use positive depth.")
    arcs = [(i, j) for i, row in enumerate(g) for j in (*row, None)]
    current = {(i, j): levels[i] for i, j in arcs}
    total = dict.fromkeys(arcs, Q(0))
    weight = 0
    for k in range(depth):
        if any(x >= 1 for x in current.values()):
            return None
        w = min(k + 1, depth - k)**2
        weight += w
        for a in (() if check_only else arcs):
            total[a] += w * current[a]
        products = _updates(g, arcs, current)
        current = {a: levels[a[0]] * products[a] for a in arcs}
    if any(x >= 1 for x in current.values()):
        return None
    if check_only:
        return True
    avg = {a: total[a] / weight for a in arcs}
    products = _updates(g, arcs, avg)
    safe = levels.copy()
    for i, j in arcs:
        safe[i] = min(safe[i], avg[i, j] / products[i, j])
    return safe, avg


def certificate(levels, edges, depth):
    """Return safe levels and directed bounds, or None if a tree failed."""
    p = list(map(Q, levels))
    if any(not 0 <= x <= 1 for x in p):
        raise ValueError("Use coherences between zero and one.")
    return _certificate(_graph(len(p), edges), p, depth)


def _tree_balls(g, depth):
    colors = {}
    for i in range(len(g)):
        if i in colors:
            continue
        colors[i] = 0
        queue = [i]
        for v in queue:
            for u in g[v]:
                if u not in colors:
                    colors[u] = 1 - colors[v]
                    queue.append(u)
                elif colors[u] == colors[v]:
                    return False
    # In a bipartite graph no two vertices in the final layer are adjacent.
    for root in range(len(g)):
        parent = {root: None}
        layer = [root]
        for _ in range(depth):
            following = []
            for v in layer:
                for u in g[v]:
                    if u == parent[v]:
                        continue
                    if u in parent:
                        return False
                    parent[u] = v
                    following.append(u)
            layer = following
            if not layer:
                break
    return True


def interval(n, edges, depth, bits=16):
    """Enclose all three uniform thresholds, width <= 36/depth^2 + 2^-bits."""
    if min(n, depth, bits) < 1:
        raise ValueError("Use positive graph size, depth and bisection count.")
    g = _graph(n, edges)
    if not _tree_balls(g, depth):
        raise ValueError("Need a bipartite graph with induced tree balls.")
    low, high = Q(0), Q(1)
    for _ in range(bits):
        p = (low + high) / 2
        result = _certificate(g, [p] * n, depth, check_only=True)
        if result is None:
            high = p
        else:
            low = p
    safe, _ = _certificate(g, [low] * n, depth)
    return min(safe), high
