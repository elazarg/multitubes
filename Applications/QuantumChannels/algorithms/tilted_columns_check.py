"""Exhaustive checks of the three-axis blocks, moves and costs."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product

from squarefree import _bits, _tables
from squarefree_check import blocks
from tilted_columns import (contribution, mismatch, moves, neighbourhoods,
                            pauli_columns, positive, route, transfer, triple_blocks,
                            weighted_transfer)


def steps(graph, i, counts):
    """Check connectivity and reduction of every nonstar, with no choice of cuts."""
    odd = neighbourhoods(graph)
    full = len(odd)-1
    star = i | graph[i.bit_length()-1]
    pending = {s for s in range(len(odd)) if i & s}
    for _ in range(2):
        start = min(pending)
        stack = [start]
        pending.remove(start)
        for s in stack:
            smaller = False
            for t, cost in moves(odd, i, s):
                assert t & i and not (odd[t] ^ odd[s]) & i
                if len(cost) == 2:
                    d, e = cost
                    assert not (d | e) & i
                    check_triangle(odd, s, t, d, e, i)
                    counts["tilted"] += 1
                else:
                    assert s & odd[t] == t & odd[s]
                    counts["pauli"] += 1
                if not t & ~s:
                    smaller = True
                if t in pending:
                    stack.append(t)
                    pending.remove(t)
            assert smaller or not s & ~star
            counts["flips"] += 1
    assert not pending


def check_triangle(odd, s, t, d, e, i):
    assert s ^ t == d ^ e and i & s and i & t and not i & (d | e)
    a, b = mismatch(s, d, odd), mismatch(s, e, odd)
    assert a & b == i and a.bit_count() == b.bit_count() == 2
    assert mismatch(d, e, odd) == mismatch(s, t, odd) == a ^ b
    assert mismatch(t, d, odd) == b and mismatch(t, e, odd) == a
    free = a | b
    for bit in _bits(free):
        pairs = {((v & bit) != 0, (odd[v] & bit) != 0) for v in (s, t, d, e)}
        assert len(pairs) == 2 and (False, False) not in pairs


def cycles(n):
    """Verify the two explicit paths around a cycle using just bit arithmetic."""
    def ac(x, y):
        def odd(s):
            return (s << 1) ^ (s >> 1) ^ ((s & 1) << (n-1)) ^ (s >> (n-1))
        return x & odd(y) ^ y & odd(x)

    v = 1 << (n-1)
    even = sum(1 << j for j in range(0, n, 2))
    cases = ((1, even, 3 | v, (v >> 1)-2, 4),
             (3, v-5, 1 | v, 4 | (even >> 1), 2))
    for start, s, t, d, last in cases:
        e = s ^ t ^ d
        assert not ac(start, s)
        assert not (d | e) & 1
        assert ac(s, d) == (v >> 1) | 1 and ac(s, e) == last | 1
        assert ac(d, e) == (v >> 1) | last


def check_route(g, counts):
    odd = neighbourhoods(g)
    data = {s: 1 for s in range(1, len(odd), 2)}
    for letter in (0, 1):
        sector = [s for s in data if odd[s] & 1 == letter]
        data[sector[-1]] = -len(sector)
    steps = route(g, 1, data)
    assert steps is not None
    result = Counter()
    for s, t, cost, x, y in steps:
        if s:
            result[s] += x
        result[t] -= y
        if len(cost) == 2:
            check_triangle(odd, s, t, *cost, 1)
            assert positive(*transfer(x, y))
        elif len(cost) == 1:
            assert not mismatch(s, t, odd) and cost[0] == s ^ t and x <= y
        else:
            assert not s and x == 0
    assert result == data
    counts["routed"] += 1


def check_blocks(graph, counts):
    odd = neighbourhoods(graph)
    for free, word, labels in triple_blocks(graph):
        block = free, word, labels
        a, b, c, d = labels
        assert a ^ b == c ^ d
        masks = {s ^ v for s in (0, a, b, c, d, a ^ b, a ^ c, a ^ d) for v in word}
        assert len(masks) == 8*len(word)
        assert all(not (s | odd[s]) & free for s in word)
        assert all(word[x ^ y] == word[x]*word[y] for x, y in product(word, repeat=2))
        for x, y in combinations(labels, 2):
            m = mismatch(x, y, odd)
            assert not m & ~free and m.bit_count() == 2
        for u in word:
            assert all(not mismatch(u, s, odd) for s in masks)
        for j in range(4):
            # Exposed Pauli endpoint with this transverse coefficient -1.
            coeff = tuple(-int(k == j) for k in range(4))
            assert positive(1, coeff, (1, -1, -1, 1)[j])
            terms = contribution(block, 1, coeff)
            assert sum(terms.values()) == 0
        counts["blocks"] += 1
    for col in pauli_columns(odd):
        for s, t in product(col, repeat=2):
            assert not mismatch(s, t, odd) and col[s ^ t] == col[s]*col[t]
        counts["pauli_columns"] += 1


def squarefree_flips(g, counts):
    """Verify both evaluations and the three Pauli moves at a second zero."""
    odd, sign, b = _tables(g)
    full = len(odd)-1
    for v, mask in enumerate(g):
        f = 1 << v
        for i in _bits(mask):
            neighbours = g[i.bit_length()-1] ^ f
            x = [s for s in range(full+1) if i & s and f & s and not i & odd[s]]
            y = [s for s in range(full+1) if i & s and f & s and i & odd[s]]
            sx = sum(sign[s]*b[full ^ s] for s in x)
            sy = sum(sign[s]*b[full ^ s] for s in y)
            assert sy < 0 and sx <= 0
            counts["orientations"] += 1
            branches = {}
            for j in _bits(neighbours):
                left = full ^ f ^ j
                while left:
                    u = left & -left
                    while True:
                        old = u
                        for bit in _bits(old):
                            u |= g[bit.bit_length()-1] & left
                        if old == u:
                            break
                    left ^= u
                    if not i & u and u & mask == u & g[j.bit_length()-1]:
                        assert u & mask and not u & neighbours
                        assert not any(u & a for a in branches.values())
                        branches[j] = u
                        break
            assert (sx == 0) == (len(branches) == neighbours.bit_count())
            if sx:
                continue
            counts["second_zero"] += 1
            for s in x:
                t, r = s, i
                for j in _bits(s & neighbours):
                    u = branches[j]
                    contacts = u & mask
                    if (contacts & s).bit_count() % 2:
                        r |= u & s
                    else:
                        t &= ~u
                        r |= contacts & -contacts
                for a, b1 in ((s, t), (t, r), (r, i)):
                    assert a & b1 & i and not mismatch(a, b1, odd)
                counts["boundary_routes"] += 1


def second_order(scale, coeff, chord):
    """Use the two rotated cones after eliminating their nonnegative variables."""
    if scale < abs(chord):
        return False
    a, b, c, d = coeff
    for x, y in ((a+b-c-d, a-b+c-d), (a+b+c+d, a-b-c+d)):
        total = 0
        for s in (-1, 1):
            denom = scale+s*chord
            if denom:
                total += Fraction((x+s*y)**2, denom)
            elif x+s*y:
                return False
        if total > 2*scale:
            return False
    return True


def weighted(counts):
    for d, e, t in product(range(1, 11), repeat=3):
        # x = 1, u_T = t^2, sqrt(u_S) = t+d+e, so every inequality is tight.
        y = Fraction(t+d+e, t)
        scale, coeff, chord = weighted_transfer(1, y, d, e)
        _, _, p, q = coeff
        assert y*t*t-p*d*d-q*e*e == (t+d+e)**2
        assert sum(coeff) == -scale
        assert positive(scale, coeff, chord) and second_order(scale, coeff, chord)
        for change in (-1, 1):
            row = (scale, coeff, chord+change)
            assert not positive(*row) and not second_order(*row)
        counts["weighted"] += 1


def phases(counts):
    """Exact rational unit vectors and their Gram chord."""
    pairs = [(Fraction(1-j*j, 1+j*j), Fraction(2*j, 1+j*j)) for j in range(-5, 6)]
    for angles in product(pairs, repeat=3):
        (a, x), (b, y), (c, z) = angles
        coeff = (a*b*c, -a*y*z, -x*y*c, -x*b*z)
        assert positive(1, coeff, b*b-y*y)
        assert second_order(1, coeff, b*b-y*y)
        counts["phases"] += 1
    for x in range(1, 20):
        for y in range(x+1, 25):
            scale, coeff, chord = transfer(x, y)
            assert scale == Fraction((x+y)**2, y-x)
            assert positive(scale, coeff, chord)
            assert sum(coeff) == -scale
            for j in range(1, 8):
                # Equal spacing of reciprocals realizes the stated path cost.
                def amount(k):
                    return Fraction(j*x*y, (j-k)*y+k*x)
                total = sum(transfer(amount(k), amount(k+1))[0] for k in range(j))
                assert total == y-x+Fraction(4*j*j*x*y, y-x)
                counts["costs"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    counts = Counter()
    phases(counts)
    weighted(counts)
    path = (2, 5, 2)
    assert route(path, 1, {3: 1, 7: -1}) is None
    assert route(path, 1, {3: 1, 7: -2}) is not None
    assert route(path, 1, {1: 1, 5: -1}) is not None
    for n in range(6, 1002, 2):
        cycles(n)
        counts["cycles"] += 1
    for n in range(4, 9):
        for g in blocks(n):
            for i in _bits((1 << n)-1):
                steps(g, i, counts)
            squarefree_flips(g, counts)
            if n <= 7:
                check_blocks(g, counts)
                check_route(g, counts)
    for n in (9, 10):
        for g in blocks(n):
            squarefree_flips(g, counts)
    print(counts)
