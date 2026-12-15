"""Exact quotient and reserve checks for copying a terminal across ordinary pairs."""

from itertools import product
from math import comb

from incidence_split_check import tables, times
from outerplanar_check import add, insert, scale
from squarefree import _tables


def sub(a, b):
    return add(a, scale(-1, b))


def restrict(a, mask):
    return tuple(v if not i & mask else 0 for i, v in enumerate(a))


def path(g, W, S, base, ratio):
    """Read the four multipliers of the computational group from the larger graph."""
    size = 1 << len(g)
    full, large = tables(insert(insert(g, W), size))
    R = large(S | 2*size)
    r, s, c = map(ratio, (W, S, W ^ S))
    r0 = restrict(r, S)
    f0 = restrict(base, S)
    sr = times(s, r)
    delta = sub(sr, c)
    assert min(sub(times(s, r0), c)) >= 0
    assert min(sub(delta, sub(r, r0))) >= 0
    assert R == s+delta+scale(2, s)+scale(4, sr)

    # For the zero-bit block on the merged vertex, the entire diagonal
    # after setting S to zero has no shift when conjugated on S.
    merged, _ = tables(insert(g, W ^ S))
    assert restrict(merged[size:], S) == times(r0, f0)

    # Coefficients on P and PU are indexed by the unselected sites.
    target = [tuple(full[k*size:(k+1)*size]) for k in (3, 1, 2, 0)]
    rf = times(r, base)
    zero = (0,)*size
    rotations = [scale(2, rf), zero, base, base]
    assert target == [add(rotations[j], rf if j < 2 else zero) for j in range(4)]

    # B is a formal coefficient of the computational group with i,w absent.
    # Check its multiplier separately from the four local words.
    assert scale(2, R[3*size:]) == scale(8, sr)
    common = scale(2, times(s, r0))
    extra = scale(2, times(s, sub(scale(2, r), r0)))
    assert min(extra) >= 0 and add(common, extra) == scale(4, sr)
    margin = sub(scale(2, times(s, delta)), sub(r, r0))
    assert min(margin) >= 0
    ss = times(s, s)
    for j, x in enumerate(rotations):
        # Expand the contributions of B_{iw}, B_i and subtract the target.
        first = times(s, x)
        second = zero
        right = sub(times(scale(2, ss), x), x)
        if j < 2:
            first = add(first, times(r0, f0))
            second = times(s, base)
            right = add(right, times(r0, sub(times(scale(2, s), f0), base)),
                        times(margin, base))
        left = sub(scale(2, add(times(R[:size], first), times(R[size:2*size], second))),
                   target[j])
        assert left == right
    return 4*size


def small(g, contacts):
    """Compute 2R-c^2 for up to three contacts by division, including all deletions."""
    size = 1 << len(g)
    ext = g
    for m in contacts:
        ext = insert(ext, m)
    inv, large = tables(ext)
    h = tuple(_tables(g)[1])
    c = times(h+(0,)*(len(inv)-size), inv)
    R = large(len(inv)-size)
    diff = sub(scale(2, R), times(c, c))
    assert min(diff) >= 0
    _, ratio = tables(g)
    a, b, d = contacts
    r, s = ratio(a), ratio(b)
    assert diff[size:2*size] == scale(2, r)
    assert diff[3*size:4*size] == scale(2, add(times(r, s), ratio(a ^ b)))
    union = a ^ b ^ d
    triple = add(ratio(union), *(times(ratio(i), ratio(union ^ i)) for i in contacts))
    assert diff[7*size:] == scale(2, triple)
    return len(diff)


def two_types():
    """Direct division with actual copies. Use one common variable on three background sites."""
    one = (1,)+(0,)*6

    def mul(a, b):
        return tuple(sum(a[i]*b[n-i] for i in range(n+1)) for n in range(len(one)))

    # Exponential generating functions, stored as derivatives.

    def term(a, b, i, j, k, l):
        return scale(comb(i, k)*comb(j, l), mul(a[i-k, j-l], b[k, l]))

    def multiply(a, b):
        return {(i, j): add(*(term(a, b, i, j, k, l)
                             for k in range(i+1) for l in range(j+1))) for i, j in a}

    ratios = [one]
    for _ in range(3):
        ratios.append(mul(ratios[-1], (1,)+(2,)*6))
    tested = 0
    for a, b in product(range(8), repeat=2):
        r, s, t = (ratios[m.bit_count()] for m in (a, b, a ^ b))
        pair = sub(scale(2, mul(r, s)), t)
        c, flipped, cost = {(0, 0): one}, {}, {}
        for i, j in product(range(7), repeat=2):
            flipped[i, j] = ((one, s), (r, t))[i % 2][j % 2]
            if i+j:
                c[i, j] = add(*(scale((-1)**(k+l+1), term(c, flipped, i, j, k, l))
                                for k in range(i+1) for l in range(j+1) if k+l))
            p = ((one, s), (r, pair))[i % 2][j % 2]
            for n, f in ((i, r), (j, s)):
                if n and not n % 2:
                    p = mul(p, tuple((a+b)//2 for a, b in zip(mul(f, f), one)))
            cost[i, j] = p
        diff = multiply(c, {p: sub(scale(2, flipped[p]), cost[p]) for p in c})
        assert all(min(x) >= 0 for x in diff.values())
        tested += len(diff)*len(one)
    return tested


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    cases = 0
    for rows in product(range(8), repeat=2):
        graph = insert(insert((0, 0, 0), rows[0]), rows[1])
        inv, ratios = tables(graph)
        for w, s in product(range(8), repeat=2):
            cases += path(graph, w, s, inv, ratios)
    print(cases, 'path coefficients')
    cases = 0
    for rows in product(range(4), repeat=2):
        graph = insert(insert((0, 0), rows[0]), rows[1])
        for masks in product(range(4), repeat=3):
            cases += small(graph, masks)
    print(cases, 'three-neighbour coefficients')
    print(two_types(), 'two-type coefficients')
