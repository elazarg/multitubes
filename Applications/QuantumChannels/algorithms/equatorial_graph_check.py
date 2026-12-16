"""Exact checks for the sharp graph-state ball. No numerical state optimization."""

from fractions import Fraction as Q
from itertools import combinations


def parity(mask):
    return mask.bit_count() % 2


def spanning_trees(adj):
    """Count connected edge sets of size n-1 without using determinants."""
    n = len(adj)
    edges = [(1 << i) | (1 << j) for i, j in combinations(range(n), 2)
             if adj[i] & (1 << j)]
    trees = 0
    for subset in combinations(edges, n-1):
        seen = 1
        for _ in range(n):
            for edge in subset:
                if seen & edge:
                    seen |= edge
        trees += seen == (1 << n)-1
    return trees


def check_graph(adj):
    n = len(adj)
    size = 1 << n
    all_bits = size-1
    odd = [0]
    for mask in range(1, size):
        bit = mask & -mask
        odd.append(odd[mask ^ bit] ^ adj[bit.bit_length()-1])
    t = odd[-1]
    # Diagonal stabilizers in the T basis, including the identity.
    diagonal = [s for s in range(size) if odd[s] == s & t]
    assert (len(diagonal) == 2) == bool(spanning_trees(adj) % 2)
    # Full words have X mask all_bits and Z mask w.
    counts = [1, 0, 0]
    for w in range(size):
        # Average over the graph stabilizers commuting with w.
        twirl = [s for s in range(size) if parity(odd[s]) == parity(s & w)]
        survivors = {u for u in range(size) if all(parity((t ^ u) & s) == 0 for s in twirl)}
        assert survivors == {t, w}
        if w == t:
            continue
        # In the local frame with Z' = W, X' = Z, the stabilizer
        # indexed by s has X' mask flip[s] and Z' mask s.
        flip = [odd[s] ^ (s & w) for s in range(size)]
        if len(set(flip)) < size:
            counts[1] += 1
            s = flip.index(0, 1)
            assert 0 < s < all_bits
            # Both parities have forbidden words for either stabilizer sign.
            assert {(parity(b), parity(b & s)) for b in range(size)} == {
                (0, 0), (0, 1), (1, 0), (1, 1)}
            continue

        counts[2] += 1
        graph = [flip.index(1 << i) & ~(1 << i) for i in range(n)]
        # A conditional CZ pair can omit a disagreement unless it is unique.
        edges = [(1 << i) | (1 << j) for i, j in combinations(range(n), 2)
                 if graph[i] & (1 << j)]
        assert edges
        diff = w ^ t
        if diff.bit_count() >= 2:
            assert any(diff & ~edge for edge in edges)
        else:
            # T flips the only disagreement and has Z' on all other sites.
            assert graph[diff.bit_length()-1] == all_bits ^ diff
    return counts


def check_angles():
    # Bloch coordinates in units 1/sqrt(10), after reducing to the CZ pair.
    # Their product is orthogonal iff x1*z2 + z1*x2 + y1*y2 = -10.
    for sign in (-1, 1):
        x, y, z = 1, 0, 3*sign
        u, v, w = -z, -y, -x
        assert x*x+y*y+z*z == u*u+v*v+w*w == 10
        assert 10+x*w+z*u+y*v == 0
        assert abs(Q(z*w, 10)) == Q(3, 10) and abs(Q(x*w, 10)) == Q(1, 10)
    assert Q(3, 10)*Q(1, 8)/(Q(1, 8)+Q(1, 10)) == Q(1, 6)
    # For the path, the only diagonal stabilizer in the YXY frame selects all sites.
    assert [s for s in range(8) if (((s << 1) ^ (s >> 1)) & 7) == s & 5] == [0, 7]


if __name__ == '__main__':
    check_angles()
    total = [0, 0, 0]
    for n in range(3, 6):
        edges = list(combinations(range(n), 2))
        for m in range(1 << len(edges)):
            adj = [0]*n
            for k, (i, j) in enumerate(edges):
                if m >> k & 1:
                    adj[i] |= 1 << j
                    adj[j] |= 1 << i
            seen = 1
            for _ in range(n):
                for i in range(n):
                    if seen >> i & 1:
                        seen |= adj[i]
            if seen == (1 << n)-1:
                total = [x+y for x, y in zip(total, check_graph(adj), strict=True)]
    print('T, missing words, full support:', total, 'total', sum(total))
