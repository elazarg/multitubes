"""Exact checks for the one-colour withdrawals in colour-reserve.md."""

from itertools import product
from pathlib import Path

from squarefree import _tables


def sign(mask):
    return (-1)**mask.bit_count()


def graph(left, contacts):
    return tuple(sum(1 << (left+j) for j, c in enumerate(contacts) if c >> i & 1)
                 for i in range(left)) + tuple(contacts)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def columns(odd):
    """All distinct twirled Pauli columns, including off-face columns."""
    groups = set()
    for axes in product((1, 2, 3), repeat=6):  # X, Z, Y
        transverse = sum(1 << i for i, a in enumerate(axes) if a & 1)
        y = sum(1 << i for i, a in enumerate(axes) if a == 3)
        groups.add(tuple(s for s in range(64)
                         if not s & ~transverse and odd[s] & transverse == s & y))
    return {tuple(sign(s & z) if s in group else 0 for s in range(64))
            for group in groups for z in range(64)}


# Row T, column S gives the dual coefficient at K_S K_T, shifted up by four.
# Keys list the right words (minus masks) in the upper bound and its value.
BOUNDS = {
    ((0,), 444): '62262662 42244664 42462464 62424262 44262644 64224622 64462222 44444444',
    ((1,), 264): '53353553 33335555 53353454 34335354 53353544 33435534 53353333 34435445',
    ((3,), 116): '53353553 33335555 33553355 53535353 53353553 33335535 33553335 53535353',
    ((1, 3), 376): '62262662 22226666 42462464 44426262 62262644 22226622 42462224 44426444',
    ((1, 6), 372): '62262662 42244664 42462464 22424262 44262644 24224622 64462222 44444444',
    ((1, 2, 3), 636): '71171771 31135775 31571375 34515172 71171744 31115711 31571111 34535345',
    ((5, 6, 4), 488): '80080880 40044884 40480484 40404084 08080808 48004800 48480000 48444404',
}


def costs(shares, h):
    """Equation (3), indexed by the ordinary right minus mask."""
    entries = [(s, a*h[s]) for s, a in enumerate(shares) if s & 7 and a]
    return [-min(sum(a*sign(s & (y | ((7 ^ x) << 3))) for s, a in entries)
                 for y in range(8)) for x in range(8)]


def check_group(column, h):
    # Try unequal signed shares within the same subgroup.
    for shares in (column, [v*((13*s+2) % 17 - 8) for s, v in enumerate(column)]):
        cost = costs(shares, h)
        assert min(cost) >= 0
        for t in range(8):
            if not column[t << 3]:
                assert sum(v*sign(t & x) for x, v in enumerate(cost)) == 0
    for x, v in enumerate(costs(column, h)):
        assert v <= sum(column[t << 3]*sign(t & x) for t in range(8))


def cycle():
    odd, h, b = _tables(graph(3, [3, 5, 6]))
    q = b[::-1]
    basis = columns(odd)
    # Eight times the spectral projections of the right generators.
    words = [[sign(x & (s >> 3)) if not s & 7 else 0 for s in range(64)] for x in range(8)]
    assert dot(q, h) == 0 and all(dot(c, h) >= 0 for c in basis)
    assert [dot(w, h) for w in words] == [0]*7+[8]
    for (xs, bound), digits in BOUNDS.items():
        dual = [int(c)-4 for c in digits if c != ' ']
        assert dot(dual, q) == bound and all(dot(c, dual) >= 0 for c in basis)
        assert [dot(w, dual) for w in words[:7]] == [8*int(i in xs) for i in range(7)]
    for column in basis:
        check_group(column, h)
    certs, spent = {}, {}
    count = 0
    for row in Path(__file__).with_name('colour_reserve.txt').read_text().splitlines():
        if row.startswith('mask '):
            p = int(row[5:])
            assert p not in certs
            certs[p] = [0]*64
            spent[p] = [0]*8
            continue
        plus, minus, weight = row.split()
        a, b, w = int(plus, 16), int(minus, 16), int(weight)
        assert 0 <= a < 2**64 and 0 <= b < 2**64 and not a & b and w > 0
        column = tuple(((a >> s) & 1)-((b >> s) & 1) for s in range(64))
        assert column in basis
        count += 1
        for x, v in enumerate(costs(column, h)):
            spent[p][x] += w*v
        for i, v in enumerate(column):
            certs[p][i] += w*v
    assert sorted(certs) == [0, 1, 3, 7]
    for p, coeff in certs.items():
        limits = [444]+[256+4*(p & (7 ^ i)).bit_count() if i.bit_count() == 1
                        else 116-4*(p & i).bit_count() for i in range(1, 7)]+[0]
        for x, w in enumerate(words):
            assert spent[p][x] <= 2*(dot(w, q)-limits[x])
        for s in range(64):
            assert 4*coeff[s]+dot(limits, [word[s] for word in words]) == 8*q[s]
    print(f'C6: {len(basis)} distinct columns, {len(BOUNDS)} dual bounds, {count} primal terms')


def parity_check():
    """Compare the minimization with its uniform left word on all restrictions."""
    count = 0
    for n, m in product(range(1, 6), repeat=2):
        left = (1 << n)-1
        q = _tables(graph(n, [left]*m))[2][::-1]
        for a in range(n+1):  # Any a retained generators, by symmetry.
            for x in range(1 << m):
                values = []
                for y in range(1 << a):
                    total = 0
                    for t in range(1 << m):
                        row = [q[s+(t << n)] for s in range(1 << a)]
                        if sign(t) == 1:
                            even = sum(v*sign(y & s) for s, v in enumerate(row) if sign(s) == 1)
                            odd = sum(v*sign(y & s) for s, v in enumerate(row) if sign(s) == -1)
                            total += sign(t & x)*even-abs(odd)
                        else:
                            total += sign(t & x)*row[0]-sum(v for s, v in enumerate(row)
                                                           if sign(s) == -1)
                    for s in range(1, 1 << a):
                        if sign(s) == 1:
                            r = sum(sign(t & x)*q[s+(t << n)] for t in range(1 << m)
                                    if sign(t) == -1)
                            assert r*(m-2*x.bit_count()) >= 0
                            total -= abs(r)
                    values.append(total)
                    count += 1
                assert min(values) == values[0] >= 0
    print(f'Complete cores: {count} word comparisons')


def charges():
    count = 0
    for m in range(1, 8):
        odd, _, b = _tables(graph(2, [1]+[3]*m))
        q = b[::-1]
        limits = []
        for x in range(1 << (m+1)):
            if sign(x & 3) == 1:
                continue
            right = sum(sign(x & j)*q[4*j] for j in range(1 << (m+1)))
            f = sign(x & 1)
            reserve = right-(5+f)*4**m
            limits.append(reserve)
            if x == (1 << (m+1))-2:
                cut = x << 2
                label = cut | 3
                ppt = sum(v*sign(s & label)*sign(odd[s] & cut & s) for s, v in enumerate(q))
                assert ppt == reserve == 2*4**m
            count += 1
        assert min(limits) == (4 if m == 1 else 2*4**m)
    print(f'Overlapping squares: {count} charged words')


if __name__ == '__main__':
    assert __debug__
    cycle()
    parity_check()
    charges()
