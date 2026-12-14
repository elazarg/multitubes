"""Exact local tests and gluing checks for the exponential rate with two shared sites."""

from concurrent.futures import ProcessPoolExecutor
from itertools import permutations, product

from incidence_split_check import sign, subsets, tables, times
from odd_parity_check import insert
from squarefree import _tables
from squarefree_check import connected
from transverse_price_check import certify, columns, verify


def relabel(mask, perm):
    return sum(1 << i for j, i in enumerate(perm) if mask >> j & 1)


def pieces(n):
    """Connected branch graphs with distinguished colours and ordered nonempty ports."""
    if n == 1:
        yield (0,), 1, 1, 1
        return
    for x in range(1, n):
        y = n-x
        left = (1 << x)-1
        right = (1 << n)-1-left
        perms = [a+b for a in permutations(range(x)) for b in permutations(range(x, n))]
        for mask in range(1 << (x*y)):
            cols = tuple((mask >> (x*j)) & left for j in range(y))
            if not all(cols) or list(cols) != sorted(cols):
                continue
            rows = tuple(sum(1 << (x+j) for j in range(y) if cols[j] >> i & 1) for i in range(x))
            g = rows+cols
            if not connected(g, left | right):
                continue
            autos = []
            for p in perms:
                moved = tuple(sorted(relabel(c, p) for c in cols))
                if moved < cols:
                    break
                if all(relabel(g[i], p) == g[p[i]] for i in range(n)):
                    autos.append(p)
            else:
                for a, d in product(subsets(left)[1:], subsets(left)[1:]+subsets(right)[1:]):
                    if all((a, d) <= (relabel(a, p), relabel(d, p)) for p in autos):
                        yield g, left, a, d


def local(g, left, a, d):
    inv, ratio = tables(g)
    diag = []
    for t in subsets(left):
        x = times(ratio(t), ratio(a ^ t))
        m = times(x, ratio(d))
        values = times(m, inv)
        diag.append([sign(t & s)*v for s, v in enumerate(values[::-1])])
    if len(g) <= 4:
        certify(g, a, times(ratio(d), inv)[::-1], diag)
    certify(g, a ^ d, inv[::-1], diag)


def direct(g, left, a, d, edge):
    """Compute the flip targets and the diagonal and off-diagonal at the second hub."""
    inv, ratio = tables(g)
    h = insert(g, d)
    size = len(inv)
    n = a | (size if edge else 0)
    big, rho = tables(h)
    assert tuple(big) == tuple(inv)+times(ratio(d), inv)
    count = 0
    for t in subsets(left | (size if not (d & left) else 0)):
        mask = t & (size-1)
        first = ratio(mask)
        second = ratio(mask ^ a)
        x = times(first, second)
        m = times(x, ratio(d))
        ell = times(second, ratio(mask ^ d))
        r = times(first, ratio(mask ^ a ^ d))
        delta = [2*u-sign(t & size)*v-sign((t ^ n) & size)*w
                 for u, v, w in zip(m, ell, r, strict=True)]
        assert min(delta) >= 0 and delta[-1] > 0
        # The (+,+) effective signs minimize the full scalar coefficient.
        least = 2*m[-1]-ell[-1]-r[-1]
        assert 6*sum(times(m, inv)) <= 267*least
        full = times(rho(t), rho(t ^ n))
        diag = tuple(v+w for v, w in zip(m, delta, strict=True))
        assert full[:size] == x and full[size:] == tuple(delta)
        limit = 5 if t & size else 4
        assert all(v <= limit*w for v, w in zip(diag, m, strict=True))
        assert times(full, big) == times(x, inv)+times(diag, inv)
        count += 2*size
    return count


def lifts(g, a, d, edge):
    """Split each merged coset and check the converse restrictions on every column."""
    size = 1 << len(g)
    n = a | (size if edge else 0)
    h = insert(g, d)
    odd = _tables(insert(h, n))[0]
    first = _tables(insert(g, a))[0]
    second = _tables(insert(g, a ^ d))[0]
    count = 0
    for u, v in columns(g, a ^ d):
        cost = [x if sign(t & d) == 1 else 0 for t, x in enumerate(u)]
        for parity in (-1, 1):
            part = [x if sign(t & d) == parity else 0 for t, x in enumerate(v)]
            # One may also include a zero flip as a purely diagonal cost.
            verify(cost+[0]*(2*size)+part, odd)
            count += 1
    for u, v in columns(h, n):
        if any(v[:size]):
            verify(u[:size]+v[:size], first)
        if any(v[size:]):
            verify(u[:size]+v[size:], second)
        count += 1
    return count


def check(args):
    g, left, a, d = args
    coeffs = cases = 0
    for edge in ((0,) if d & left else (0, 1)):
        coeffs += direct(g, left, a, d, edge)
        if len(g) <= 4:
            cases += lifts(g, a, d, edge)
    # The existing factor-one theorem through seven vertices covers alpha
    # and the same-colour beta. Also test them directly on the smaller inputs.
    if len(g) <= 4 or not d & left:
        local(g, left, a, d)
    return int(bool(d & left)), int(not (d & left)), coeffs, cases


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    with ProcessPoolExecutor(max_workers=3) as pool:
        for order in range(1, 7):
            rows = pool.map(check, pieces(order), chunksize=3)
            print(order, *(sum(column) for column in zip(*rows, strict=True)), flush=True)
