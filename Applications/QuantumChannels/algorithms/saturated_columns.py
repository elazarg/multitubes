"""Find and verify product columns that have coefficient +1 at their full support.

Work in stabilizer coordinates. The LP is a search aid only. A returned
certificate is checked directly against the squarefree convolution.
"""

from fractions import Fraction
from functools import cache

from scipy.optimize import linprog
from scipy.sparse import csc_matrix

from squarefree import _basis, _subsets, _tables


def kernel(t, odd):
    """Even cuts of t, including the trivial ones."""
    return [0] + [x for x in _subsets(t) if not (x & odd[t ^ x] or (t ^ x) & odd[x])]


def characters(t, odd, sign):
    """Maximal compatible columns with top sign +1 and zero face evaluation."""
    basis = []
    span = {0}
    for x in kernel(t, odd):
        if x not in span:
            basis.append(x)
            span |= {x ^ y for y in span}
    assert basis[0] == t
    for assignment in range(1, len(span), 2):
        col = {0: 1}
        for i, x in enumerate(basis):
            a = 1 if assignment >> i & 1 else -1
            col.update({x ^ y: a*v for y, v in col.items()})
        if any(sign[y] != v for y, v in col.items()):
            yield col


def certificate(graph):
    """Try a sparse repair of the triangular expansion. Return None if inconclusive."""
    odd, sign, b = _tables(graph)
    basis = _basis(graph, odd, sign)
    size = len(b)
    residual = b[::-1]
    for t in range(size-1, 0, -1):
        for x, v in basis[t].items():
            if x != t:
                residual[x] -= v*residual[t]

    @cache
    def inverse(t):
        row = {t: 1}
        for x, v in basis[t].items():
            if x != t:
                for a, z in inverse(x).items():
                    row[a] = row.get(a, 0)-v*z
        return {a: z for a, z in row.items() if z}

    bad = [i for i, v in enumerate(residual) if v < 0]
    active = set()
    for i in bad:
        # Any column reaching a deficit in these coordinates must
        # contain it and add even incidence at every retained site.
        free = (size-1) ^ i
        active.add(i)
        active.update(i | d for d in _subsets(free) if not i & odd[d])

    columns = []
    ii, jj, values = [], [], []
    for t in sorted(active):
        for col in characters(t, odd, sign):
            row = {}
            for x, v in col.items():
                for a, z in inverse(x).items():
                    row[a] = row.get(a, 0)+v*z
            if any(z < 0 for z in row.values()):
                for a, z in row.items():
                    if z:
                        ii.append(a)
                        jj.append(len(columns))
                        values.append(z)
                columns.append(col)

    terms = []
    if bad:
        if not columns:
            return None
        mat = csc_matrix((values, (ii, jj)), shape=(size, len(columns)))
        result = linprog([1]*len(columns), A_ub=mat, b_ub=residual)
        if not result.success:
            return None
        for col, weight in zip(columns, result.x, strict=True):
            if weight > 0:
                q = Fraction(float(weight)).limit_denominator(10**6)
                if not q:
                    continue
                terms.append((q, col))
                for x, v in col.items():
                    for a, z in inverse(x).items():
                        residual[a] -= q*v*z
    if min(residual) < 0:
        return None
    terms.extend((q, basis[t]) for t, q in enumerate(residual) if q)
    verify(graph, terms)
    return terms


def verify(graph, terms):
    """Verify arbitrary rational certificates with integer arithmetic."""
    from math import lcm
    denom = lcm(*(q.denominator for q, _ in terms))
    full = (1 << len(graph))-1
    total = [0]*(full+1)
    odd = [sum(1 << i for i, row in enumerate(graph) if (s & row).bit_count() % 2)
           for s in range(full+1)]
    sign = []
    for s in range(full+1):
        twice = sum((row & s).bit_count() for i, row in enumerate(graph) if s >> i & 1)
        sign.append((-1)**(s.bit_count()+twice//2))
    for q, col in terms:
        assert isinstance(q, (int, Fraction)) and q > 0 and col[0] == 1
        scale = int(q*denom)
        top = 0
        span = {0: 1}
        generators = []
        for x, v in col.items():
            assert 0 <= x <= full and v in (-1, 1)
            top |= x
            total[x] += v*scale
            if x in span:
                continue
            assert all((x & odd[y]) == (y & odd[x]) for y in generators)
            generators.append(x)
            span.update({x ^ y: v*z for y, z in span.items()})
        assert span == col and col[top] == 1
        assert not full or sum(sign[x]*v for x, v in col.items()) == 0
    for t in range(full+1):
        value = total[full ^ t]
        for x in _subsets(t):
            value += sign[x]*total[full ^ t ^ x]
        assert value == (0 if t else denom)
