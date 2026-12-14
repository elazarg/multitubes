"""Exact certificates for replacing a possible edge by a bipartite graph."""

from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from itertools import product

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

from branch_products_check import solve
from incidence_split_check import sign, subsets, tables, times
from odd_parity_check import insert
from squarefree import _tables
from transverse_price_check import columns, verify
from two_hub_rate_check import pieces


def both(g, a, d):
    """Columns allowing both endpoint bits to vary freely."""
    odd = _tables(g)[0]
    size = len(odd)
    seen = set()
    for axes in product((1, 2, 3), repeat=len(g)):
        x = sum(1 << i for i, r in enumerate(axes) if r & 1)
        y = sum(1 << i for i, r in enumerate(axes) if r == 3)
        cosets = {}
        for s in subsets(x):
            cosets.setdefault((odd[s] & x) ^ (s & y), []).append(s)
        if a & x not in cosets or d & x not in cosets:
            continue
        group = tuple(cosets[0])
        u, v = cosets[a & x][0], cosets[d & x][0]
        if (group, u, v) in seen:
            continue
        seen.add((group, u, v))
        edge = sign(u & d)
        assert edge == sign(v & a)
        chars = set()
        for t in subsets(x):
            c = tuple(sign(s & t) for s in group)
            if c in chars:
                continue
            chars.add(c)
            for q, r in product((-1, 1), repeat=2):
                row = [0]*(6*size)
                for i, (j, k) in enumerate(((0, 1), (0, edge), (u, q), (v, r), (u ^ v, q*r))):
                    for s, b in zip(group, c, strict=True):
                        row[i*size+(s ^ j)] = k*b
                yield row
            if len(chars) == len(group):
                break


def candidates(g, a, d):
    """Rows are ordered M, C, X, Y, Z, then the diagonal balance."""
    size = 1 << len(g)
    zero = [0]*size
    for j, m in enumerate((0, a, d, a ^ d)):
        for u, v in columns(g, m):
            if j == 3 and any(x and sign(s & a) == -1 for s, x in enumerate(u)):
                continue
            for p in (-1, 1):
                for q in ((-1, 1) if j else (1,)):
                    yield u+[p*x for x in u]+[
                        q*x if i == j else 0 for i in range(1, 4) for x in v]+zero
    for j, m in enumerate((a, d)):
        for u, v in columns(g, m):
            for q in (-1, 1):
                yield (u if j == 0 else zero)+zero+[
                    q*x if k == j else 0 for k in range(3) for x in v]+[
                    (-1)**j*x for x in u]
    yield from both(g, a, d)


def check(args):
    g, left, a, d = args
    assert a & left == a and d & left == 0
    inv, ratio = tables(g)
    size = len(inv)
    factors = (times(ratio(a), ratio(d)), ratio(a ^ d), ratio(d), ratio(a), ratio(0))
    rhs = [x for m in factors for x in times(inv, m)[::-1]]+[0]*size
    odd = [_tables(insert(insert(g, a), d | (edge*size)))[0] for edge in (0, 1)]
    # Check the two extractions directly from the reciprocal of each graph.
    for edge in (0, 1):
        direct = _tables(insert(insert(g, a), d | (edge*size)))[2][::-1]
        assert direct == [2*rhs[s]-(-1)**edge*rhs[size+s] for s in range(size)]+rhs[2*size:5*size]

    mat = csc_matrix(np.asarray(list(candidates(g, a, d)), dtype=np.int8).T)
    result = linprog(np.zeros(mat.shape[1]), A_eq=mat, b_eq=rhs, method='highs')
    assert result.success, args
    active = np.flatnonzero(result.x > 1e-8)
    small = mat[:, active].tocsr()
    weights = [Fraction(float(result.x[j])).limit_denominator(1000000) for j in active]
    for i, x in enumerate(rhs):
        start, end = small.indptr[i:i+2]
        if sum(int(small.data[j])*weights[small.indices[j]] for j in range(start, end)) != x:
            weights = solve(small.toarray().tolist(), rhs, [1]*len(active))
            break
    assert min(weights) >= 0
    # Rebuild all six tables using only verified signed subgroups.
    total = [0]*len(rhs)
    for row, w in zip(small.T.toarray().tolist(), weights, strict=True):
        m, c, x, y, z, diff = (row[i:i+size] for i in range(0, len(row), size))
        if not any(diff):
            assert c[0] in (-1, 1) and c == [c[0]*b for b in m]
            verify(m+x+y+z, odd[int(c[0] < 0)])
        elif diff[0] == 1:
            assert m == diff and not any(c+y+z)
            verify(m+x+y+z, odd[0])
        else:
            assert diff[0] == -1 and not any(m+c+x+z)
            verify([-b for b in diff]+x+y+z, odd[0])
        for i, b in enumerate(row):
            if b:
                total[i] += w*b
    assert total == rhs
    return len(active)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    with ProcessPoolExecutor(max_workers=4) as pool:
        for n in range(2, 7):
            cases = (q for q in pieces(n) if not q[1] & q[-1])
            counts = list(pool.map(check, cases))
            print(n, len(counts), sum(counts), flush=True)
