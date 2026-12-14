"""Exact factor-one certificates using the transverse and diagonal Pauli columns."""

from fractions import Fraction
from itertools import product

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, eye, hstack, kron, vstack

from branch_products_check import solve
from incidence_split_check import sign, subsets, tables, times
from mark_choice_check import relabel
from odd_parity_check import insert
from squarefree import _tables
from squarefree_check import blocks


def columns(g, contacts):
    """Common axes away from f. The second support is a coset of the first."""
    odd = _tables(g)[0]
    size = len(odd)
    seen = set()
    for axes in product((1, 2, 3), repeat=len(g)):
        x = sum(1 << i for i, a in enumerate(axes) if a & 1)
        y = sum(1 << i for i, a in enumerate(axes) if a == 3)
        group = tuple(s for s in subsets(x) if odd[s] & x == s & y)
        coset = tuple(s for s in subsets(x) if (odd[s] ^ contacts) & x == s & y)
        if not coset or (group, coset) in seen:
            continue
        seen.add((group, coset))
        assert {s ^ coset[0] for s in coset} == set(group)
        assert all(sign(s & contacts) == 1 for s in group)
        chars = set()
        for mask in subsets(x):
            word = tuple(sign(mask & s) for s in group)
            if word in chars:
                continue
            chars.add(word)
            a = [0]*size
            b = [0]*size
            for s in group:
                a[s] = sign(mask & s)
                b[s ^ coset[0]] = a[s]
            yield a, b
            if len(chars) == len(group):
                break


def verify(column, odd):
    """Independently test the local commutators and the character table."""
    support = [s for s, x in enumerate(column) if x]
    assert column[0] == 1
    for s in support:
        for t in support:
            assert s & odd[t] == t & odd[s]
            assert column[s ^ t] == column[s]*column[t]


def check(g, n):
    inv, ratio = tables(g)
    size = len(inv)
    colour = n
    for _ in g:
        other = sum(1 << i for i, t in enumerate(g) if colour & t)
        colour = sum(1 << i for i, t in enumerate(g) if other & t)
    assert colour & n == n and colour | other == size-1
    diag = []
    for t in subsets(colour):
        if (t ^ n) < t:
            continue
        values = times(times(ratio(t), ratio(t ^ n)), inv)
        diag.append([sign(t & s)*x for s, x in enumerate(reversed(values))])
    return certify(g, n, inv[::-1], diag)


def certify(g, n, target, diag):
    """Prove a specified flip and simultaneous allowances in the Pauli cone."""
    size = len(target)
    k = len(diag)
    pairs = list(columns(g, n))
    single = [a for a, _ in columns(g, 0)]
    a, b = (csc_matrix(np.asarray(v).T) for v in zip(*pairs, strict=True))
    e = csc_matrix(np.asarray(single).T)
    aa = vstack([a]*k)
    matrix = vstack([hstack([b, -b, csc_matrix((size, k*len(single)))]),
                     hstack([aa, aa, kron(eye(k), e)])], format='csc')
    rhs = list(target)+[x for row in diag for x in row]
    p = linprog(np.zeros(matrix.shape[1]), A_eq=matrix, b_eq=rhs)
    assert p.success
    active = np.flatnonzero(p.x > 1e-8).tolist()
    mat = matrix[:, active].astype(int).tocsr()
    weights = [Fraction(float(p.x[j])).limit_denominator(1000000) for j in active]
    for i, x in enumerate(rhs):
        start, end = mat.indptr[i:i+2]
        if sum(int(mat.data[j])*weights[mat.indices[j]] for j in range(start, end)) != x:
            weights = solve(mat.toarray().tolist(), rhs, [1]*len(active))
            break
    assert min(weights) >= 0
    # Rebuild the transverse coefficients and every price without the LP matrix.
    odd = _tables(insert(g, n))[0]
    flip = [0]*size
    paid = [[0]*size for _ in diag]
    for j, w in zip(active, weights, strict=True):
        if j < 2*len(pairs):
            u, v = pairs[j % len(pairs)]
            if j >= len(pairs):
                v = [-x for x in v]
            verify(u+v, odd)
            for s, x in enumerate(v):
                if x:
                    flip[s] += w*x
            rows = paid
        else:
            r, c = divmod(j-2*len(pairs), len(single))
            u = single[c]
            verify(u, odd[:size])
            rows = [paid[r]]
        for s, x in enumerate(u):
            if x:
                for row in rows:
                    row[s] += w*x
    assert flip == list(target) and paid == diag
    return k, len(active)


def attachment_check():
    """Compare the lifted scalar bound and all dressed stabilizer coefficients."""
    count = 0
    # g has neighbours among 0, 1 on the base and 3, 4 on the attachment.
    # The other sites 2 and 5 have g's colour. g is the last bit in each graph.
    for i, j, k, l in product(range(4), repeat=4):
        base = (4*(i & 1), 2*(i & 2), i)
        side = (4*(k & 1), 2*(k & 2), k)
        h = insert(base, j)
        b = insert(side, l)
        joined = insert(base+tuple(t << 3 for t in side), j | (l << 3))
        old, rho = tables(h)
        ext, _ = tables(b)
        inv, sigma = tables(joined)
        r = tables(side)[1](l)
        for t, d, u in [*product(subsets(3), subsets(3), subsets(3)),
                        *product(subsets(12), subsets(12), subsets(4))]:
            x = times(rho(t), rho(d))
            xt = times(x, old)
            lift = tuple(x[(m & 7) | ((m & 64) >> 3)] *
                         (r[m >> 3 & 7] if m & 64 else int(m & 56 == 0)) for m in range(128))
            bound = times(lift, sigma(u << 3))
            s = (t & 7) | (t & 8) << 3 | u << 3
            v = (d & 7) | (d & 8) << 3 | u << 3
            full = times(sigma(s), sigma(v))
            assert all(x <= y for x, y in zip(bound, full, strict=True))
            # Compare the cost of copying the computational bit with direct division.
            for m, value in enumerate(times(lift, inv)):
                assert value == xt[(m & 7) | (m & 64) >> 3]*ext[m >> 3]
                if not u:
                    assert bound[m] == full[m]
            count += 128
    print('Attachments:', count, 'scalar comparisons and as many gluing coefficients')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    for order in range(4, 8):
        cases = [check(*relabel(g, i)) for g in blocks(order) for i in range(order)]
        print(order, len(cases), sum(x for x, y in cases), sum(y for x, y in cases), flush=True)
    print('Shared branches:', check((96, 32, 32, 64, 64, 7, 25), 31))
    attachment_check()
