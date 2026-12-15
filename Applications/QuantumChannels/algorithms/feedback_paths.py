"""Cycle and spanning-forest bounds for unevenly subdivided bipartite graphs.

Edges are sorted pairs of distinct nonnegative integers. Weights are exact
rationals in [0,1]. A path of odd length 2k+1 gives weight 1/2**k.
"""

from fractions import Fraction
from math import prod


def chords(weights):
    """Return the edges omitted by a maximum-weight spanning forest."""
    parent = {i: i for e in weights for i in e}

    def root(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    for i, j in sorted(weights, key=weights.get, reverse=True):
        a, b = root(i), root(j)
        if a == b:
            yield i, j
        else:
            parent[b] = a


def even_sets(edges):
    """Generate the nonempty even edge sets by binary elimination."""
    basis = {}
    free = []
    for i, j in edges:
        assert 0 <= i < j
        row = (1 << i) | (1 << j)
        cycle = {(i, j)}
        while row:
            pivot = row & -row
            if pivot not in basis:
                basis[pivot] = row, cycle
                break
            other, part = basis[pivot]
            row ^= other
            cycle ^= part
        if not row:
            free.append(cycle)
    active = set()
    for step in range(1, 1 << len(free)):
        active ^= free[(step & -step).bit_length()-1]
        yield frozenset(active)


def forest_bound(weights):
    """A polynomial-time upper bound on the cycle test."""
    prices = [weights[e] for e in chords(weights)]
    return prod(1 + 2*p for p in prices) - prod(1 + p for p in prices)


def loss(weights):
    """Product of one plus each omitted edge weight."""
    return prod(1 + weights[e] for e in chords(weights))


def cycle_bound(weights):
    """Return the absolute correction bound. A value at most one suffices."""
    assert all(0 <= p <= 1 for p in weights.values())
    total = Fraction(0)
    for a in even_sets(weights):
        tail = {e: p for e, p in weights.items() if e not in a}
        total += prod(weights[e] for e in a)*loss(tail)
    return total


def selection_bound(weights):
    """Largest correction bound by selection, with an attaining vertex set.

    Use a vertex mask for the selection and a bit mask of edges when caching
    the spanning-forest calculation. Isolated vertices need not be enumerated.
    """
    from functools import cache

    edges = list(weights)
    incident = {v: 0 for e in edges for v in e}
    for j, e in enumerate(edges):
        for v in e:
            incident[v] |= 1 << j
    if not edges:
        return Fraction(0), frozenset()
    full = (1 << len(edges)) - 1
    cycles = [(sum(1 << i for i, e in enumerate(edges) if e in a),
               prod(weights[e] for e in a)) for a in even_sets(edges)]

    @cache
    def remaining(mask):
        return loss({e: weights[e] for i, e in enumerate(edges) if mask >> i & 1})

    upper = {a: p * remaining(full ^ a) for a, p in cycles}
    vertices = list(incident)
    best, example = Fraction(0), frozenset()
    for s in range(1, 1 << len(vertices)):
        touched = internal = 0
        t = s
        while t:
            hit = incident[vertices[(t & -t).bit_length()-1]]
            internal |= touched & hit
            touched |= hit
            t &= t-1
        admissible = [(a, p) for a, p in cycles if a & touched and not a & internal]
        if sum(upper[a] for a, _ in admissible) <= best:
            continue
        value = sum(p * remaining(full ^ (a | touched)) for a, p in admissible)
        if value > best:
            best = value
            example = frozenset(v for j, v in enumerate(vertices) if s >> j & 1)
    return best, example
