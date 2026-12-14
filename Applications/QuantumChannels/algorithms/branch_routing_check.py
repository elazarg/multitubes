"""Exact constructive verification of the optimal tilted orbit count on parallel paths."""

from fractions import Fraction
from math import prod

from branch_products_check import tilted
from odd_parity_check import coefficients, graph, insert, sign
from squarefree import _bits, _subsets


def subsets(s):
    return (0, *_subsets(s))


def split(d, b, pair):
    """Weights on odd Q for the column of AP U_b W_d."""
    outside = b & ~d
    size = d.bit_count()
    if size % 2:
        return {d: Fraction(1)}
    if outside:
        return {d | i: Fraction(1, outside.bit_count()) for i in _bits(outside)}
    missing = d & ~b
    assert missing
    weights = {d ^ i: Fraction(1, missing.bit_count()) for i in _bits(missing)}
    if missing.bit_count() == 2 and (missing & pair).bit_count() == 1:
        for i in _bits(missing):
            weights[d ^ i] += Fraction(-1 if i & pair else 1, 2*size)
    return weights


def check(k):
    a, v = 1, 2 << (2*k)
    full = (1 << k)-1
    edges = [(j, i+k) for i in range(1, k+1) for j in (0, i)]
    old = graph(2*k+1, edges)
    n = (2 << k)-1
    g = insert(old, n)
    # Compute only neighbourhood parities and colour signs on the large graph.
    odd, h = [0], [1]
    for s in range(1, 2*v):
        bit = s & -s
        odd.append(odd[s ^ bit] ^ g[bit.bit_length()-1])
        h.append(h[s ^ bit] if odd[s] & bit else -h[s ^ bit])

    def mask(b, w):
        return (b << 1) | (w << (1+k))

    def compatible(x, y):
        return x & odd[y] == y & odd[x]

    z = coefficients(old, n)
    # Pick the two lowest indices in D. Move the other branches into the
    # padding positions, evaluating Bloch products only once per even size.
    products = {}
    pairs = {}
    for d in _subsets(full):
        l = d.bit_count()
        if l % 2:
            continue
        if l not in products:
            products[l] = [(s, t) for s, t in enumerate(tilted(k, l, odd, h)) if t]
        order = list(_bits(d))+list(_bits(full ^ d))
        pairs[d] = order[0] | order[1]

        def move(r):
            return sum(bit for i, bit in enumerate(order) if r >> i & 1)

        for s, t in products[l]:
            label = (s & (a | v)) | mask(move(s >> 1), move(s >> (1+k)))
            z[label] -= 3**(k-l)*t

    columns = 0
    for d in subsets(full):
        for b in subsets(full):
            x = a | v | mask(b, d)
            amount = z[x]
            if not amount:
                continue
            z[x] = 0
            if not d:
                assert amount > 0 and h[x] == -1
                z[0] -= amount
                continue
            weights = split(d, b, pairs.get(d, 0))
            assert sum(weights.values()) == 1 and min(weights.values()) >= 0
            for q, weight in weights.items():
                y = a | mask(q, q ^ d)
                p = x ^ y
                assert compatible(x, y) and h[x]*h[y] == h[p]
                val = weight*amount
                z[y] += h[p]*val
                z[p] += h[p]*abs(val)
                z[0] -= abs(val)
                columns += 1

    # The remaining strings are on W alone or in a P group.
    assert not any(t and (i & a or (not i & v and i & n)) for i, t in enumerate(z))
    budgets = 0
    for w in subsets(full):
        slack = sum(sign(t & w)*z[mask(0, t)] for t in subsets(full))
        for r in subsets(full):
            for j in subsets(r):
                x = v | mask(r, j)
                assert all(compatible(x, mask(0, t)) for t in _bits(full ^ r))
                p = sum(sign(t & w)*z[x | mask(0, t)] for t in subsets(full ^ r))
                assert p >= 0 and h[x] == -1
                original = 3**((r ^ j).bit_count())*prod(
                    9+sign(t & w) for t in _bits(full ^ r))
                assert abs(p-original) <= 8**((full ^ r).bit_count())
                slack -= p
                budgets += 1
        assert slack >= 0 and (w != full or slack == 0)
    return len(z), columns, budgets


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    print(*map(sum, zip(*(check(k) for k in range(1, 7)))),
          'coefficients, paired columns, group budgets')
