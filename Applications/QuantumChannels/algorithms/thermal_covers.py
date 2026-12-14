"""Exact tests for all finite covers and a cycle correction on the base graph.

Use rational inputs. See thermal-covers.md for the distinction between
the two tests. Neither failure is an entanglement witness for the base.
"""

from fractions import Fraction as Q

from tree_window import _certificate, _graph


def cover_interval(n, edges, depth, bits=16):
    """Bracket the infimum of uniform separability thresholds over all finite covers.

    No bipartiteness or girth assumption on the base is needed.
    """
    if min(n, depth, bits) < 1:
        raise ValueError("Use positive graph size, depth and bisection count.")
    g = _graph(n, edges)
    lo, hi = Q(0), Q(1)
    for _ in range(bits):
        mid = (lo + hi) / 2
        if _certificate(g, [mid] * n, depth, check_only=True):
            lo = mid
        else:
            hi = mid
    levels, _ = _certificate(g, [lo] * n, depth)
    return min(levels), hi


def _sides(g, ring):
    left = 0
    seen = set()
    i = next(iter(ring))
    seen.add(i)
    left |= 1 << i
    queue = [i]
    for v in queue:
        for u in g[v] & ring:
            if u not in seen:
                if not left >> v & 1:
                    left |= 1 << u
                seen.add(u)
                queue.append(u)
            elif (left >> v ^ left >> u) & 1 == 0:
                raise ValueError("Expected an even cycle.")
    if seen != ring:
        raise ValueError("Expected a single induced cycle.")
    return left


def _components(mask, adj):
    while mask:
        todo = mask & -mask
        part = 0
        while todo:
            v = todo & -todo
            part |= v
            todo ^= v
            todo |= adj[v.bit_length() - 1] & mask & ~part
        yield part
        mask ^= part


def _coordinates(g, levels):
    """All connected-set sums and product coordinates by subset summation."""
    n = len(g)
    adj = [sum(1 << j for j in row) for row in g]
    full = (1 << n) - 1
    terms, closed, sums = [Q(1)], [0], [Q(1)]
    for s in range(1, full + 1):
        v = s & -s
        i = v.bit_length() - 1
        terms.append(terms[s ^ v] * levels[i])
        closed.append(closed[s ^ v] | adj[i] | v)
        sums.append((-1)**len(list(_components(s, adj))) * terms[s])
    for i in range(n):
        for s in range(full + 1):
            if s >> i & 1:
                sums[s] += sums[s ^ (1 << i)]
    return sums, [terms[s] * sums[full ^ closed[s]] for s in range(full + 1)]


def cycle_certificate(levels, edges, cycles):
    """Return ordinary weights and (side, side, weight) corrections, or None.

    Cycles are vertex sets of induced even cycles in preferred order. Greedily
    spend as much as needed or available on each. Output sets are bit masks.
    """
    levels = list(map(Q, levels))
    if any(not 0 <= x <= 1 for x in levels):
        raise ValueError("Use coherences in [0,1].")
    g = _graph(len(levels), edges)
    _, w = _coordinates(g, levels)
    corrections = []
    for vertices in cycles:
        ring = set(vertices)
        if (not ring or not ring <= set(range(len(g)))
                or any(len(g[i] & ring) != 2 for i in ring)):
            raise ValueError("Expected an induced cycle.")
        left = _sides(g, ring)
        r = sum(1 << i for i in ring)
        a, b = r & left, r & ~left
        cost = {r: 1}
        for side in (a, b):
            s = side
            while s:
                cost[s] = 1 if s.bit_count() % 2 else -1
                s = (s - 1) & side
        amount = min(-w[0] / 2, *(w[s] for s in cost if cost[s] > 0))
        if amount > 0:
            corrections.append((a, b, amount))
            w[0] += 2 * amount
            for s, sign in cost.items():
                w[s] -= amount * sign
    return (w, corrections) if min(w) >= 0 else None
