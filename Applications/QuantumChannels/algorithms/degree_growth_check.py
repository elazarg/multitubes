"""Degree growth for marked tables and uniform certificates for mixed arrays."""

from fractions import Fraction
from functools import cache

from scipy.optimize import linprog
from scipy.sparse import csc_matrix

from squarefree import _bits, _subsets, _tables
from squarefree_check import blocks


def growth(graph):
    """Compute marked reciprocals directly on all induced subgraphs."""
    odd, h, b = _tables(graph)
    tables = [{0: 1}]
    count = 0
    for u in range(1, 1 << len(graph)):
        row = {}
        for s in _subsets(u):
            marks = s & odd[s]
            for a, value in tables[u ^ s].items():
                t = a | marks
                row[t] = row.get(t, 0) - h[s]*value
        tables.append(row)
        assert sum(row.values()) == b[u]
        for v in _bits(u):
            z = u ^ v
            smaller = tables[z]
            neighbours = graph[v.bit_length()-1] & z
            d = neighbours.bit_count()
            assert b[u] >= (1+2*d)*b[z]
            for a in (0, *_subsets(z)):
                if a.bit_count() % 2:
                    lower = sum(smaller.get(a ^ i, 0) for i in _bits(neighbours))
                    assert row.get(a | v, 0) >= lower
                else:
                    assert row.get(a, 0) >= (1+d)*smaller.get(a, 0)
                count += 1
    return count


def flow(graph):
    full = (1 << len(graph))-1
    left = (graph[0] & -graph[0])-1
    right = full ^ left
    odd = [sum(1 << i for i, n in enumerate(graph) if (n & s).bit_count() % 2)
           for s in range(full+1)]
    assert all(not (s & odd[s]) for s in (left, right))
    rows = {s: i for i, s in enumerate(s for s in range(full+1)
                                       if s & left and s & right and not s & odd[s])}

    @cache
    def factor(t, s):
        if t == s:
            return 1
        return max((1+(graph[i.bit_length()-1] & ~t).bit_count())*factor(t | i, s)
                   for i in _bits(s ^ t))

    columns = []
    for s in rows:
        if s.bit_count() % 2:
            for side in (left, right):
                for x in _subsets(s & side):
                    y = (s & side) ^ x
                    if x < y and not odd[x] & s:
                        columns.append((s, s ^ x, s ^ y))
    bounds = {s: (-1) ** s.bit_count() for s in rows}
    if not columns:
        assert all(v == 1 for v in bounds.values())
        return 0
    r, c, values = [], [], []
    for j, (s, t, u) in enumerate(columns):
        r.extend([rows[s], rows[t], rows[u]])
        c.extend([j]*3)
        values.extend([-1, 1/factor(t, s), 1/factor(u, s)])
    matrix = csc_matrix((values, (r, c)), shape=(len(rows), len(columns)))
    sol = linprog([1]*len(columns), A_ub=matrix, b_ub=list(bounds.values()))
    assert sol.success
    used = 0
    for value, (s, t, u) in zip(sol.x, columns, strict=True):
        if value <= 1e-9:
            continue
        weight = Fraction(float(value)).limit_denominator(10**7)
        assert weight > 0 and s.bit_count() % 2 and s == t | u
        assert t in rows and u in rows and t != u
        assert (t & u) in (s & left, s & right)
        assert not (odd[t] & s or odd[u] & s)
        bounds[s] += weight
        bounds[t] -= weight/factor(t, s)
        bounds[u] -= weight/factor(u, s)
        used += 1
    assert min(bounds.values()) >= 0
    return used


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for n in range(4, 9):
        graphs = list(blocks(n))
        tests = sum(growth(g) for g in graphs)
        splits = sum(flow(g) for g in graphs)
        print(n, len(graphs), tests, splits)
