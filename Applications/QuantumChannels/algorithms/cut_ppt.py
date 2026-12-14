"""Exact twin compression and cut-rank test for independently dephased graph states."""

from collections.abc import Iterable, Sequence
from fractions import Fraction


def _components(adj, active):
    """Bipartitions of the components induced by active vertices."""
    color = {}
    for start in range(len(adj)):
        if not active[start] or start in color:
            continue
        color[start] = 0
        queue = [start]
        sides = ([], [])
        for i in queue:
            sides[color[i]].append(i)
            for j in adj[i]:
                if not active[j]:
                    continue
                if j not in color:
                    color[j] = 1 - color[i]
                    queue.append(j)
                elif color[i] == color[j]:
                    raise ValueError("The crossing graph must be bipartite.")
        yield sides


def compress(coherences: Sequence[Fraction | int], edges: Iterable[tuple[int, int]]):
    """Yield (left levels, right levels, binary rows) of nontrivial quotient components.

    Zero-coherence vertices and isolates are discarded. Equal neighbourhoods
    are identified on each side. Use only edges crossing the chosen cut.
    PPT and separability across that cut each hold iff they hold on all outputs.
    """
    levels = tuple(map(Fraction, coherences))
    if any(not 0 <= t <= 1 for t in levels):
        raise ValueError("Coherences must lie in [0, 1].")
    n = len(levels)
    adj = [set() for _ in levels]
    for i, j in edges:
        if type(i) is not int or type(j) is not int or not (0 <= i < n and 0 <= j < n):
            raise ValueError("Edges must use valid vertex indices.")
        if i == j or i in adj[j]:
            raise ValueError("Expected a simple crossing graph.")
        adj[i].add(j)
        adj[j].add(i)
    for _ in _components(adj, [True]*n):
        pass  # Validate even the deleted part.
    for left, right in _components(adj, levels):
        if not right:
            continue

        def group(side):
            lookup, codes, values = {}, {}, []
            for i in side:
                key = frozenset(j for j in adj[i] if levels[j])
                k = lookup.setdefault(key, len(lookup))
                codes[i] = k
                if k == len(values):
                    values.append(levels[i])
                else:
                    t, u = values[k], levels[i]
                    values[k] = (t + u) / (1 + t*u)
            return values, codes

        a, x = group(left)
        b, y = group(right)
        rows = [0]*len(a)
        for i in left:
            for j in adj[i]:
                if levels[j]:
                    rows[x[i]] |= 1 << y[j]
        yield a, b, rows


def _factor(rows, width):
    """Factor a binary matrix into row labels and column labels with dot-product entries."""
    basis = {}
    x = []
    y = [0]*width
    for row in rows:
        code = 0
        while row:
            pivot = row.bit_length()-1
            if pivot not in basis:
                bit = 1 << len(basis)
                basis[pivot] = row, bit
                for j in range(width):
                    if row >> j & 1:
                        y[j] |= bit
            vector, bit = basis[pivot]
            row ^= vector
            code ^= bit
        x.append(code)
    return x, y, len(basis)


def _products(levels, labels, rank):
    """All products of 1 - (-1)^(label dot k) t by a multiplicative Walsh transform."""
    table = [(Fraction(1), Fraction(1))] * (1 << rank)
    for t, label in zip(levels, labels, strict=True):
        table[label] = (1 - t, 1 + t)
    for i in range(rank):
        step = 1 << i
        for k in range(len(table)):
            if not k & step:
                a, b = table[k]
                c, d = table[k + step]
                table[k] = a*c, b*d
                table[k + step] = a*d, b*c
    return [p for p, _ in table]


def _walsh(table):
    for i in range(len(table).bit_length() - 1):
        step = 1 << i
        for k in range(len(table)):
            if not k & step:
                a, b = table[k], table[k + step]
                table[k], table[k + step] = a + b, a - b


def _passes(left, right, rows):
    if 1 in left or 1 in right:
        return False  # A positive neighbour already fails the edge test.
    x, y, rank = _factor(rows, len(right))
    sums = _products(left, x, rank)
    _walsh(sums)  # Subset sums grouped by label XOR, times 2^rank.
    for k, factor in enumerate(_products(right, y, rank)):
        sums[k] *= factor
    _walsh(sums)  # One representative per sign pattern in the column space.
    return min(sums) >= 0


def ppt(coherences: Sequence[Fraction | int], edges: Iterable[tuple[int, int]]) -> bool:
    """Decide PPT on a crossing graph in O(n + r 2^r) rational operations at cut rank r.

    This also decides separability across the cut at every rank. See cut-preparation.md.
    Graph processing and binary elimination are additional discrete work.
    """
    return all(_passes(*part) for part in compress(coherences, edges))
