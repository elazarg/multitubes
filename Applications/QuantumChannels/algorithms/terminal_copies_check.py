"""Exact arithmetic for the two axis bounds and the even-copy construction."""

from itertools import product
from math import comb

from incidence_split_check import tables, times
from outerplanar_check import add, insert, scale
from squarefree import _tables


def check_path(g, w, s):
    """Compute (2) and the computational contribution by independent division."""
    size = 1 << len(g)
    _, ratios = tables(g)
    r, a, c = ratios(w), ratios(s), ratios(w ^ s)
    ar = times(a, r)
    delta = add(ar, scale(-1, c))
    assert min(delta) >= 0
    base, _ = tables(g)
    extended = insert(insert(g, w), size)
    full, masks = tables(extended)
    assert masks(s | 2*size) == a + delta + scale(2, a) + scale(4, ar)
    # At full degree in w,i the four entries correspond to I,P,U,PU.
    rf = times(r, base)
    assert tuple(full) == tuple(base) + rf + tuple(base) + scale(3, rf)
    af = times(a, base)
    arf = times(ar, base)
    zero = (0,)*size
    axes = (scale(2, arf), zero, af, af)
    spare = (arf, arf, zero, zero)
    assert tuple(add(x, y) for x, y in zip(axes, spare)) == tuple(
        times(a, full[k*size:(k+1)*size]) for k in (3, 1, 2, 0))
    return 8*size


def check_base(g, contacts):
    """Check the first three margins using direct reciprocals and sign ratios."""
    size = 1 << len(g)
    _, ratios = tables(g)
    ext = g
    for mark in contacts:
        ext = insert(ext, mark)
    inv, masks = tables(ext)
    # Form Z_B/Z_L without the expansion by contacts.
    h = _tables(g)[1]
    b = times(tuple(h) + (0,)*(len(inv)-size), inv)
    linear = tuple(x if (i//size).bit_count() < 2 else 0 for i, x in enumerate(b))
    diff = add(times(masks(len(inv)-size), linear), scale(-1, times(b, b)))
    assert min(diff) >= 0
    a, d, e = contacts
    assert diff[size:2*size] == ratios(a)
    assert diff[3*size:4*size] == scale(2, add(times(ratios(a), ratios(d)), ratios(a ^ d)))
    terms = [times(ratios(j), ratios(a ^ d ^ e ^ j)) for j in contacts]
    assert diff[7*size:] == scale(4, add(*terms))
    return len(diff)


def check_copies(limit):
    """Use integer Laurent polynomials in R and derivatives at log R = 0."""
    # H_n is the reciprocal coefficient on a fixed n-set, in ascending powers of R.
    h = [[1]]
    cases = 0
    for n in range(1, limit+1):
        row = [0]*(n+1)
        for k in range(1, n+1):
            sign = 1 if k % 2 else -1
            for j, val in enumerate(h[n-k]):
                row[j + k % 2] += sign * comb(n, k) * val
        h.append(row)
        # H_n/R has nonnegative derivatives with respect to log R.
        for order in range(limit+1):
            assert sum(x*(j-1)**order for j, x in enumerate(row)) >= 0
            cases += 1
        if n < 2 or n % 2:
            continue
        assert h[2] == [-1, 0, 2]
        # Give one pair of even selections combined weight 2R.
        left = [0]*(n+2)
        right = [0]*(n+2)
        left[2] = 2
        for k in range(1, n+1):
            for j, x in enumerate(h[k]):
                if k % 2:
                    right[j+1] += comb(n, k)*x
                else:
                    left[j] += (comb(n, k) - int(k == 2))*x
        assert left == right
    return cases


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    paths = bases = 0
    for rows in product(range(4), repeat=2):
        graph = (0, 0)
        for row in rows:
            graph = insert(graph, row)
        for W, S in product(range(4), repeat=2):
            paths += check_path(graph, W, S)
            for E in range(4):
                bases += check_base(graph, (W, S, E))
    print(paths, 'path entries,', bases, 'base entries,', check_copies(40), 'derivatives')
