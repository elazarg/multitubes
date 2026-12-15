"""Verify exact replacement rules for two boundary sites of the same colour."""

from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from itertools import chain

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

from branch_products_check import solve
from incidence_split_check import tables, times
from odd_parity_check import insert
from squarefree import _tables
from tilted_columns import characters
from transverse_price_check import verify
from two_hub_rate_check import pieces


def spaces(odd, size):
    """Match Pauli axes on all sites except the auxiliary qubit."""
    groups = {tuple(range(8*size))}
    bit = 1
    while bit < 4*size:
        groups = {tuple(s for s in group if not value[s] & bit)
                  for value in (range(8*size), odd, [s ^ x for s, x in enumerate(odd)])
                  for group in groups}
        bit *= 2
    return groups


# The tables M, C, X, Y, Z are followed by two copies of the common
# identity sectors and one balance equation for the strict comparisons.
ROWS = {
    'plain': {0: [(0, 1), (1, 1)], 1: [(2, 1)], 2: [(3, 1)], 3: [(4, 1)]},
    'Z': {0: [(0, 5), (1, 1), (5, 1), (7, 1)], 1: [(2, 3)], 2: [(3, 3)],
          3: [(4, 1), (6, 1), (8, 1)]},
    'X': {0: [(5, -1)], 3: [(6, -1)], 4: [(0, 1), (1, 1)], 7: [(4, 1)]},
    'Y': {0: [(7, -1)], 3: [(8, -1)], 5: [(2, 1)], 6: [(3, 1)]},
    'first': {0: [(0, 1), (9, 1)], 1: [(2, 1)]},
    'second': {0: [(9, -1)], 2: [(3, 1)]},
}


def candidates(odd, h, size):
    groups = spaces(odd, size)
    for axis, rows in ROWS.items():
        allowed = {tuple(s for s in group if s//size in rows) for group in groups}
        for space in sorted(allowed):
            for word in characters(space):
                # Search only columns having the same signed sums in all
                # participating sectors after removing the two endpoint signs.
                sums = dict.fromkeys(rows, 0)
                for s, v in word.items():
                    t = s//size
                    sums[t] += h[s]*v*(-1 if t in (1, 2, 5, 6) else 1)
                if len(set(sums.values())) == 1:
                    yield axis, word


def reconstruct(mat, rhs):
    lp = linprog(np.zeros(mat.shape[1]), A_eq=mat, b_eq=rhs)
    assert lp.success, lp.message
    active = np.flatnonzero(lp.x > 1e-8).tolist()
    small = mat[:, active].tocsr()
    weights = [Fraction(float(lp.x[j])).limit_denominator(1000000) for j in active]
    for i, x in enumerate(rhs):
        start, end = small.indptr[i:i+2]
        if sum(int(small.data[j])*weights[small.indices[j]] for j in range(start, end)) != x:
            weights = solve(small.toarray().tolist(), rhs, [1]*len(active))
            break
    assert min(weights) >= 0
    return list(zip(active, weights, strict=True))


def check(case):
    g, left, a, d = case
    assert a & left == a and d & left == d
    size = 1 << len(g)
    core = insert(insert(g, a), d)
    graph = insert(core, 3*size)
    odd, h, _ = _tables(graph)
    inv, ratio = tables(g)
    factors = (times(ratio(a), ratio(d)), ratio(a ^ d), ratio(d), ratio(a), ratio(0))
    target = [times(inv, t)[::-1] for t in factors]
    # Ordinary graph without the auxiliary site.
    m, c, x, y, z = target
    assert _tables(core)[2][::-1] == [2*i-j for i, j in zip(m, c)]+list(x+y+z)
    rhs = list(chain.from_iterable(target))+[0]*(5*size)
    data, indices, offsets = [], [], [0]
    options = list(candidates(odd, h, size))
    for axis, word in options:
        for s, v in word.items():
            for row, scale in ROWS[axis][s//size]:
                indices.append(row*size+s%size)
                data.append(scale*v)
        offsets.append(len(data))
    mat = csc_matrix((data, indices, offsets), shape=(len(rhs), len(options)))
    cert = reconstruct(mat, rhs)
    # Check the local products and rebuild all five tables independently.
    sectors = {axis: [[0]*size for _ in range(8)] for axis in ROWS}
    for j, w in cert:
        axis, word = options[j]
        col = [0]*(8*size)
        for s, v in word.items():
            letter = ('I', 'Z', 'X', 'Y')[2*int(bool(s & (4*size)))+int(bool(odd[s] & (4*size)))]
            if axis in ('X', 'Y', 'Z'):
                assert letter in ('I', axis)
            else:
                assert s < 4*size
                assert axis != 'first' or not s & (2*size)
                assert axis != 'second' or not s & size
            col[s] = v
            sectors[axis][s//size][s%size] += v*w
        verify(col, odd)
    plain, first, second, ex, ey, ez = (sectors[k] for k in ('plain', 'first', 'second', 'X', 'Y', 'Z'))
    assert first[0] == second[0]
    for t in (0, 3):
        assert ex[t] == ey[t] == ez[t]
    for u in range(size):
        assert plain[0][u]+first[0][u]+5*ez[0][u]+ex[4][u] == m[u]
        assert plain[0][u]+ez[0][u]+ex[4][u] == c[u]
        assert plain[1][u]+first[1][u]+3*ez[1][u]+ey[5][u] == x[u]
        assert plain[2][u]+second[2][u]+3*ez[2][u]+ey[6][u] == y[u]
        assert plain[3][u]+ez[3][u]+ex[7][u] == z[u]
    return len(cert)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    print('Doubling', check(((0, 0), 3, 3, 3)), flush=True)
    with ProcessPoolExecutor(max_workers=4) as pool:
        for n in range(1, 7):
            cases = (q for q in pieces(n) if q[1] & q[-1])
            counts = list(pool.map(check, cases))
            print(n, len(counts), sum(counts), flush=True)
