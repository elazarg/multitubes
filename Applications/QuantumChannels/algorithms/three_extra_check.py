"""Exact sign-ratio test for a split with at most one private contact on one side."""

from itertools import product

from incidence_split_check import sign, tables, times


def check(ratio, base_ratio, neighbors, i, J, Y):
    # In the graph with i deleted, X selects i's neighbours.
    X = neighbors
    D = J ^ Y
    a, b, d, r, p, q, t = map(base_ratio, (J, Y, D, X, J ^ X, Y ^ X, D ^ X))
    assert all(u >= v for u, v in zip(d, b))
    # O_D r - O_J r + O_Y r is nonnegative, even without signs
    # of prescribed interactions on this smaller graph.
    for m, value in enumerate(r):
        assert (1 - sign(D & m) + sign(J & m) - sign(Y & m))*value >= 0
    ar = times(a, r)
    dr = times(d, r)
    adiff = times(a, [x-y for x, y in zip(dr, t)])
    pos = times([2*(x+y) for x, y in zip(ar, p)], [x-y for x, y in zip(d, b)])
    aq, bp = times(a, q), times(b, p)
    low = times(a, [2*x-y for x, y in zip(d, b)])
    # Compare directly to the ratio product on the original graph.
    A = J | i
    lhs = times(ratio(A), [2*x-y for x, y in zip(ratio(D), ratio(A ^ D))])
    for m in range(i):
        assert adiff[m] >= 0 and adiff[m] >= aq[m]-bp[m]
        assert lhs[m] == low[m] >= 0
        assert lhs[i | m] == pos[m]+2*adiff[m]+bp[m]-aq[m] >= 0


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    count = 0
    for n in (3, 4):
        i = 1 << (n+2)
        masks = [(a, b) for a in range(1 << n) for b in range(1 << n) if not a & b]
        for rows in product(range(1 << n), repeat=2):
            g = tuple(sum(1 << (n+k) for k, row in enumerate(rows) if row >> j & 1)
                      for j in range(n)) + rows
            _, base_ratio = tables(g)
            for contacts in range(4):
                x = contacts << n
                G = tuple(v | (i if (1 << j) & x else 0) for j, v in enumerate(g)) + (x,)
                _, ratio = tables(G)
                for J, Y in masks:
                    check(ratio, base_ratio, x, i, J, Y)
                    count += 2*i
        print(n+1, 'contact sites,', count, 'cumulative coefficients', flush=True)
