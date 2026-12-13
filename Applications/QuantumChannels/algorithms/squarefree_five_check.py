"""Check the five-terminal reserve inequality by direct squarefree division."""

from itertools import combinations_with_replacement

from squarefree import _subsets, _tables
from squarefree_twins_check import multiply


def subsets(mask):
    yield 0
    yield from _subsets(mask)


def check(rows, n):
    """Use the first n of five terminals as N. Extract every coefficient on B."""
    adj = [sum(1 << (j+5) for j, row in enumerate(rows) if row >> i & 1)
           for i in range(5)] + list(rows)
    _, signs, recip = _tables(tuple(adj))
    neighbors = (1 << n) - 1
    count = len(signs) >> n
    outside = [signs[m << n] for m in range(count)]
    inverse = [recip[m << n] for m in range(count)]

    # Z_B / Z_H and the sign ratios, computed on B by convolution.
    q, r = {}, {}
    for u in subsets(neighbors):
        q[u] = multiply(outside, [recip[(m << n) | u] for m in range(count)])
        r[u] = multiply(inverse, [(-1)**u.bit_count() * signs[(m << n) | u]
                                  for m in range(count)])
    ratio = multiply(recip, [h * (-1)**(m & neighbors).bit_count()
                             for m, h in enumerate(signs)])
    checks = 0
    for s in subsets(neighbors):
        if s.bit_count() < 4:
            continue
        left = [4 * (ratio[(m << n) | s] - q[s][m]) for m in range(count)]
        for u in _subsets(s):
            if u.bit_count() % 2:
                continue
            # Price in quarters. The coefficient with the fifth terminal
            # is enlarged by one quarter when it is outside N.
            price = [1] + [0]*(count-1)
            for i in range(n):
                if u >> i & 1:
                    price = multiply(price, r[1 << i])
            price = [x * (5 if n == 4 and m & 1 else 4) for m, x in enumerate(price)]
            charge = multiply(price, q[s ^ u])
            left = [x-y for x, y in zip(left, charge)]
            # Check the direct lower bound on the active right sites.
            for m in range(count):
                active = [adj[i] for i in range(5, len(adj)) if (m << n) >> i & 1]
                if not all(row & u for row in active):
                    continue
                t = sum(bool(row & 16) for row in active) if n == 4 else 0
                copies = 1 << len(active)
                if n == 4 and m & 1:
                    if t:
                        assert price[m] >= 5 * copies * (1 << t)
                        cost = sum(3**(t - (j & ((1 << t)-1)).bit_count()) + 1
                                   for j in range(copies))
                        if t == 1:
                            cost -= copies
                        assert price[m] >= 4 * cost
                else:
                    assert price[m] >= 4 * copies
        assert min(left) >= 0
        checks += len(left)
    return checks


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    total = 0
    for n in (4, 5):
        for k in range(3):
            for rows in combinations_with_replacement(range(1, 32), k):
                total += check(rows, n)
    print(total, "reserve coefficients checked")
