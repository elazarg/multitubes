"""Exact spectral checks for the first right set of an alternating partition."""

from fractions import Fraction
from functools import cache
from itertools import product
from math import prod

from squarefree import _bits, _subsets, _tables


def subsets(mask):
    return (0, *_subsets(mask))


def sign(mask):
    return (-1) ** mask.bit_count()


def transform(row):
    """Unnormalized binary Fourier transform."""
    out = list(row)
    step = 1
    while step < len(row):
        for i in range(len(row)):
            if not i & step:
                x, y = out[i], out[i + step]
                out[i], out[i + step] = x + y, x - y
        step *= 2
    return out


def transpose(g, row, j):
    fourier = transform(row)
    for s in range(len(row)):
        if s & j:
            fourier[s] *= sign(g[j.bit_length()-1] & s)
    return [Fraction(x, len(row)) for x in transform(fourier)]


def data(g, left):
    """Return the individual spectra, scaled by the dimension."""
    odd, h, inv = _tables(g)
    v = len(h)-1
    layers = {}
    for b in subsets(v ^ left):
        row = [0]*(v+1)
        for a in subsets(left):
            u = v ^ a ^ b
            for s in subsets(u):
                value = h[s]*sign(odd[b] & s)*inv[u ^ s]
                for free in subsets(u):
                    row[free | a | (b & ~odd[a])] += value << (a | b).bit_count()
        layers[b] = row
    assert list(map(sum, zip(*layers.values()))) == transform(
        [h[s]*inv[v ^ s] for s in range(v+1)])
    return layers


def check_stars(g, left, layers):
    odd, h, inv = _tables(g)
    v = len(h)-1

    @cache
    def log_weight(c):
        i = c & -c
        return -sum(h[s]*inv[c ^ s] for s in _subsets(c) if s & i)

    count = 0
    for b, row in layers.items():
        if any((g[i.bit_length()-1] & b).bit_count() > 1 for i in _bits(left)):
            continue
        result = [0]*(v+1)

        def expand(u, uncovered, scale):
            if u:
                i = u & -u
                if i & left:
                    expand(u ^ i, uncovered | i, scale)
                for t in _subsets(u ^ i):
                    c = i | t
                    if sign(odd[b] & c) == -1 and log_weight(c):
                        expand(u ^ c, uncovered, scale*2*log_weight(c))
                return
            forced = uncovered & ~odd[b]
            for x in range(v+1):
                if forced & ~x:
                    continue
                q = scale << (uncovered | b).bit_count()
                for j in _bits(b):
                    w = g[j.bit_length()-1] & uncovered
                    numer = (2**(w & x).bit_count()-1) << w.bit_count()
                    numer += 2*sum(sign((j | t) & x) < 0 for t in subsets(w))
                    q, rem = divmod(q*numer, 2 << w.bit_count())
                    assert not rem
                result[x] += q

        expand(v ^ b, 0, 1)
        assert row == result
        count += 1
    return count


def star_tests(n, isolated):
    d = (2 << n)-2
    c = ((1 << isolated)-1) << (n+1)
    v = d | c | 1
    g = (d,) + (1,)*n + (0,)*isolated
    layers = data(g, 1)
    count = 0
    for b, row in layers.items():
        for j in _bits(d):
            expected = int(b == c | j) - Fraction(int(b == c | d), 2)
            assert transpose(g, row, j)[c | j] == (v+1)*expected
            count += 1
    weights = {b: 1 + int(b == c | d) for b in layers}
    target = [sum(weights[b]*r[x] for b, r in layers.items()) for x in range(v+1)]
    for x in range(v+1):
        y = x & d
        f = sum(weights[c | e] for e in _subsets(y) if sign(e) < 0)
        rem = f - bool(y)
        assert rem >= 0
        value = rem*(v+1) + (4 << isolated)*sum(
            sign(x & (1 | t)) < 0 for t in subsets(d))
        assert target[x] == (value if x & c == c else 0)
    return count


def thermal_test(n):
    d = (2 << n)-2
    g = (d,) + (1,)*n
    odd, h, _ = _tables(g)
    v = d | 1
    t = {j: Fraction(j.bit_length(), j.bit_length()+3) for j in _bits(d)}
    t[1] = prod((1-u)/(1+u) for u in t.values())
    p = prod(1-t[k] for k in _bits(d))
    w = {b: (3*b+1) % 17 for b in subsets(d)}
    mon = [prod((t[k] for k in _bits(s)), start=Fraction(1)) for s in range(v+1)]
    full = [0]*(v+1)
    group = full.copy()
    for b in subsets(d):
        for a in (0, 1):
            u = v ^ a ^ b
            value = 2**(a | b).bit_count()*mon[a | b]*sum(
                sign(odd[b] & s)*h[s]*mon[s] for s in subsets(u))
            for free in subsets(u):
                label = free | a | (b & ~odd[a])
                full[label] += value
                group[label] += value*w[b]
    assert full == transform([h[s]*mon[s] for s in range(v+1)])
    assert full[0] == 0 and min(full) == 0
    for j in _bits(d):
        mean = sum(w[j | s]*prod((2*t[k] if k & s else 1-t[k])/(1+t[k])
                                  for k in _bits(d ^ j)) for s in subsets(d ^ j))
        assert transpose(g, group, j)[j] == 2*p*t[j]/(1+t[j])*(2*w[j]/(1-t[j])-mean)


def adaptive_path():
    """Compare the 31 positive columns with the physical complement."""
    g = (2, 5, 10, 20, 8)
    odd, h, _ = _tables(g)
    t = [Fraction(1, 4)]*5
    t[2] = Fraction(49, 289)
    mon = [prod((t[k.bit_length()-1] for k in _bits(a)), start=Fraction(1))
           for a in range(32)]
    full = transform([h[a]*mon[a] for a in range(32)])
    assert min(full) == full[0] == 0
    pair = [0]*32
    b = 17
    for a in subsets(10):
        u = 31 ^ b ^ a
        val = 2**(a | b).bit_count()*mon[a | b]*sum(
            sign(odd[b] & s)*h[s]*mon[s] for s in subsets(u))
        for free in subsets(u):
            pair[free | a | (b & ~odd[a])] += val
    weights = [4172, 8092, 2023, 7056, 2352, 2352, 588, 8092, 3566, 4384, 916,
               2352, 784, 784, 196, 4172, 588, 3566, 98, 2352, 784, 784,
               196, 2023, 98, 916, 49, 588, 196, 196, 49]
    total = [0]*32
    for s, weight in enumerate(weights, start=1):
        assert weight > 0
        col = {0: 1}
        for part in _subsets(s):
            if s == 17:
                if part == s:
                    col[part] = -1
            elif not has_crossing(part, s ^ part, g):
                col[part] = 1
        assert s in col and sum(h[a]*v for a, v in col.items()) == 0
        for a in col:
            for b in col:
                assert a & odd[b] == b & odd[a] and col[a ^ b] == col[a]*col[b]
            total[a] += col[a]*weight*h[a]
    assert transform(total) == [73984*(x-y) for x, y in zip(full, pair)]


def has_crossing(a, b, g):
    """Does any edge join the disjoint selections?"""
    return any(g[k.bit_length()-1] & b for k in _bits(a))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    graphs = packets = prepared = 0
    for n in range(2, 7):
        for width in range(1, n):
            for rows in product(range(1 << width), repeat=n-width):
                cols = tuple(sum(1 << (width+j) for j, r in enumerate(rows) if r & i)
                             for i in _bits((1 << width)-1))
                graph = cols + rows
                mask = (1 << width)-1
                tables = data(graph, mask)
                prepared += check_stars(graph, mask, tables)
                graphs += 1
                packets += len(tables)
    print(graphs, 'graphs,', packets, 'first sets,', prepared, 'disjoint preparations')
    print(sum(star_tests(n, k) for n in range(1, 7) for k in range(3)), 'transpose tests')
    for n in range(1, 9):
        thermal_test(n)
    print('Thermal star identity through eight leaves')
    adaptive_path()
    print('Adaptive path certificate with 31 columns')
