"""Rational checks for stationary-edges.md and paired-parity.md."""

from fractions import Fraction as Q
from itertools import combinations
from math import prod


def parity(mask):
    return (-1) ** mask.bit_count()


def graph(n, edges):
    adj = [0] * n
    for i, j in edges:
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    return adj


def string(adj, s):
    # Product K_s = sign * tensor of canonical I,X,Z,Y in that order.
    z = edges = 0
    for i, a in enumerate(adj):
        if s >> i & 1:
            z ^= a
            edges += (s & a).bit_count()
    sign = (-1) ** ((edges + (s & z).bit_count()) // 2)
    return z, sign


def walsh(values):
    v = values.copy()
    step = 1
    while step < len(v):
        for i in range(len(v)):
            if not i & step:
                v[i], v[i + step] = v[i] + v[i + step], v[i] - v[i + step]
        step *= 2
    return v


def square():
    # a,b,i,j. Store squared Bloch entries and compute all signs separately.
    adj = graph(4, [(0, 1), (0, 2), (1, 3), (2, 3)])
    colour = 0b1001
    count = 0
    for u in range(1, 32):
        for v in range(1, 32):
            x, y = Q(u, 32), Q(v, 32)
            r = (1 - x - y - x*y) / (1 + x + y - x*y)
            if r <= 0:
                continue
            a, b = (1-x)/(1+x), (1-y)/(1+y)
            rows = [[1, x, a, x*a], [1, y, b, y*b],
                    [1, x*r, x/b, r/b], [1, y*r, y/a, r/a]]
            assert all(sum(row) == 2 for row in rows)
            for s in range(16):
                if parity(s & 12) == -1:
                    continue
                z, sign = string(adj, s)
                assert sign * parity(s & z & colour) * parity(s & z & 10) == 1
                sq = prod(row[(s >> i & 1) + 2*(z >> i & 1)] for i, row in enumerate(rows))
                assert sq == (x**(s & 1) * y**(s >> 1 & 1) * r**(s >> 2 & 1))**2
            count += 1
    assert [s for s in range(16) if parity(s & 12) == 1 and not string(adj, s)[0]] == [0, 15]
    print(count, 'strict square inputs with all moments correct')


edges = [(i, (i + 1) % 6) for i in range(6)] + [(0, 3)]


def leaves():
    old = graph(6, edges)
    supports = {s: s | string(old, s)[0] for s in range(1, 64)}
    assert min(t.bit_count() for t in supports.values()) == 3
    assert {s for s, t in supports.items() if t.bit_count() == 3} == {
        2, 4, 16, 32, 5, 10, 17, 40}
    neighbours = 0
    for i in (1, 2, 4, 5):
        neighbours |= old[i]
        assert [s for s, t in supports.items() if t == old[i] | (1 << i)] == [1 << i]
    assert neighbours == 63

    adj = graph(12, edges + [(i, i+6) for i in range(6)])
    masks = [(s, string(adj, s)[0]) for s in range(4096) if s >> 6 in (0, 63)]
    assert [s for s, z in masks if (s ^ z) >> 6 == 0] == [0, 4095]
    colour = 21 | (42 << 6)
    assert parity(string(adj, 4095)[0] & colour) * parity(63 | 64) == 1
    # t_i = 1/16 on the background. Scale old moments to integers.
    w = [16**(6 - s.bit_count()) for s in range(64)]
    old_spectrum = walsh([p * parity(s & string(old, s)[0] & 21) for s, p in enumerate(w)])
    assert min(old_spectrum) == old_spectrum[63] > 0
    r = Q(old_spectrum[63], old_spectrum[0])
    zeros = []
    for cut in range(2048):  # Complementary cuts have identical spectra.
        coeffs = [[0] * 64 for _ in range(2)]
        for s, z in masks:
            coeffs[s >> 6 != 0][s & 63] = w[s & 63] * parity(s & z & cut)
        base, joint = map(walsh, coeffs)
        for p in (1, -1):
            for label, (a, b) in enumerate(zip(base, joint)):
                ev = a * r.denominator + p * b * r.numerator
                assert ev >= 0
                if not ev:
                    zeros.append((cut, label, p))
    assert zeros == [(4095 ^ colour, 63, -1)]
    print('private leaves: r =', r, '2048 cuts, 32 colour zeros, no other zeros')


def stationary():
    # A synthetic stationary functional checks the algebra, not dual feasibility.
    adj = graph(6, edges)
    t = [Q(i+1, 64) for i in range(6)]

    def table(active):
        return {s: prod(t[i] for i in range(6) if s >> i & 1)
                for s in range(64) if s & active == s}

    def value(v, f):
        return sum(y * f[s] for s, y in v.items())

    h = [parity(s) * parity(s & string(adj, s)[0] & 21) for s in range(64)]
    d = value(table(62), h)
    t[0] *= d / (d - value(table(63), h))
    assert value(table(63), h) == 0
    assert all(value(table(s), h) > 0 for s in range(63))
    f = h.copy()
    for i, j in combinations(range(6), 2):
        b = Q(1, 15)
        f[0] -= b
        f[1 << i] += b / t[i]
        f[1 << j] += b / t[j]
        f[(1 << i) + (1 << j)] -= b / (t[i]*t[j])
    assert f[0] == value(table(63), f) == 0
    for i, j in combinations(range(6), 2):
        pair = (1 << i) | (1 << j)
        base = table(63 ^ pair)
        d = value(base, h)
        assert d - value(base, f) == b
        if not adj[i] >> j & 1:
            continue
        mix = {}
        weights = []
        for m in (1 << i, 1 << j, pair):
            top = {s | m: w * table(63)[m] for s, w in base.items()}
            weight = -value(top, h) / d
            assert weight > 0
            weights.append(weight)
            part = {s: weight*w for s, w in base.items()} | top
            assert value(part, h) == 0
            assert value(part, f) == b * ((-1 if m == pair else 1) - weight)
            for s, w in part.items():
                mix[s] = mix.get(s, 0) + w
        assert mix == table(63)
        x, y, z = weights
        di = value(table(63 ^ (1 << i)), h)
        dj = value(table(63 ^ (1 << j)), h)
        u, v = y*(1-x)/(1+z), x*(1-y)/(1+z)
        assert 1/u == (1 + di/dj)/y > (1 + di/dj)**2
        assert 1/v == (1 + dj/di)/x > (1 + dj/di)**2
        assert 1 - u - v > 0
        assert (1 - u - v)**2 == 4*(1 + z/(x*y))*u*v
    print('stationary identities: 15 pairs, 7 edge decompositions')


if __name__ == '__main__':
    stationary()
    square()
    leaves()
