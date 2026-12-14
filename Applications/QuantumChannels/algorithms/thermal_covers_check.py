"""Expand the preparations and check finite tree bounds independently."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import prod

from thermal_covers import cover_interval, cycle_certificate


def verify(levels, edges, result):
    """Test every local commutator and expand every column in stabilizers."""
    n = len(levels)
    weights, corrections = result
    assert min(weights) >= 0
    actual = [Q(0)] * (1 << n)
    adj = [0] * n
    for i, j in edges:
        adj[i] |= 1 << j
        adj[j] |= 1 << i

    def expand(coef, generators):
        column = {0: 1}
        for a, sign in generators:
            for b in column:
                for i in range(n):
                    assert (a >> i & 1) * ((adj[i] & b).bit_count() % 2) == (
                        (b >> i & 1) * ((adj[i] & a).bit_count() % 2))
            column.update({a ^ b: sign * value for b, value in column.items()})
        for b, value in column.items():
            actual[b] += coef * value

    for s, weight in enumerate(weights):
        if not weight:
            continue
        parts = [1 << i for i in range(n) if s >> i & 1]
        for i, j in edges:
            if s >> i & s >> j & 1:
                p = next(x for x in parts if x >> i & 1)
                q = next(x for x in parts if x >> j & 1)
                if p != q:
                    parts.remove(p)
                    parts.remove(q)
                    parts.append(p | q)
        expand(weight, [(p, 1) for p in parts])
    for a, b, amount in corrections:
        assert amount > 0
        expand(amount, [(p, -(-1)**p.bit_count()) for p in (a, b)])
    assert actual == [prod(x for i, x in enumerate(levels) if s >> i & 1)
                      for s in range(1 << n)]


def main():
    edges = list(product(range(3), range(3, 6)))
    rings = [a + b for a in combinations(range(3), 2) for b in combinations(range(3, 6), 2)]
    for t, count in [(Q(1, 10), 0), (Q(1449, 10000), 1), (Q(29, 200), 2)]:
        levels = [t] * 6
        assert (cycle_certificate(levels, edges, rings[:max(0, count-1)]) is None) == (count > 0)
        result = cycle_certificate(levels, edges, rings)
        assert len(result[1]) == count
        verify(levels, edges, result)
    # For C4 and C6 choose coherences above the connected-set bound.
    for n, t in [(4, Q(5401, 25000)), (6, Q(18957, 100000))]:
        ring = [(i, (i + 1) % n) for i in range(n)]
        lo, hi = cover_interval(n, ring, 6)
        assert (3 - lo)**2 >= 8 >= (3 - hi)**2
        levels = [t] * n
        assert cycle_certificate(levels, ring, []) is None
        verify(levels, ring, cycle_certificate(levels, ring, [range(n)]))
    lo, hi = cover_interval(6, edges, 4)
    # L = (5 sqrt(5) - 11)/2 in degree three.
    assert (2 * lo + 11)**2 <= 125 <= (2 * hi + 11)**2
    triangle = [(0, 1), (1, 2), (2, 0)]
    lo, hi = cover_interval(3, triangle, 5)
    assert (3 - lo)**2 >= 8 >= (3 - hi)**2
    verify([lo]*3, triangle, cycle_certificate([lo]*3, triangle, []))
    try:
        cycle_certificate([lo]*3, triangle, [range(3)])
    except ValueError:
        pass
    else:
        raise AssertionError("Odd cycle accepted")
    for bad in [[(0, 0)], [(1, 2), (1, 2)]]:
        try:
            cover_interval(3, bad, 1)
        except ValueError:
            continue
        raise AssertionError("Invalid graph accepted")

    # All 512 labelled subgraphs of K3,3 with nonuniform rational messages.
    for present in product((False, True), repeat=len(edges)):
        e = [pair for pair, on in zip(edges, present) if on]
        x = [Q(1 + i, 20) for i in range(6)]
        levels = []
        for i in range(6):
            incoming = [x[u + v - i] for u, v in e if i in (u, v)]
            r = [(1 + y) / (1 - y) for y in incoming]
            levels.append(min(1, x[i] * min(r, default=1)) / prod(r, start=Q(1)))
        result = cycle_certificate(levels, e, [])
        verify(levels, e, result)
    print("Verified 512 graph preparations, 6 examples and 4 cover intervals.")


if __name__ == "__main__":
    main()
