"""Check the nested simplices, the physical weights and an eight-site repair."""

from fractions import Fraction as F
from math import prod

from attenuated_paths_check import components, subsets, table, verified
from squarefree import _bits, _tables
from squarefree_check import blocks
from squarefree_obstruction_check import example
from weighted_simplex import coordinates, independent


def edges(g):
    return [(i, j) for i, row in enumerate(g) for j in range(i+1, len(g)) if row >> j & 1]


def verify_coordinates(g, w, t):
    n = len(g)
    _, sign, _ = _tables(g)
    full = (1 << n)-1
    v = [prod(x for j, x in enumerate(t) if s >> j & 1) for s in range(full+1)]
    _, (h, b) = table(n, w)
    a = independent(t, w)
    for s, value in enumerate(a):
        complement = full ^ s
        boosted = [x/prod(q for e, q in w.items() if j in e and s >> (e[0] ^ e[1] ^ j) & 1)
                   for j, x in enumerate(t)]
        z = sum(sign[d]*prod(boosted[j] for j in range(n) if d >> j & 1)
                for d in subsets(complement))
        assert value == v[s]*z/abs(h[s])
        for j in subsets(s):
            v[j] -= value*abs(h[j])*b[s ^ j]
    assert not any(v)
    return min(a) >= 0


def nested(g):
    n = len(g)
    w = {e: F((k % 4)+2, 5) for k, e in enumerate(edges(g))}
    q = {e: p*F(2+(k % 2), 3) for k, (e, p) in enumerate(w.items())}
    _, (h, b) = table(n, w)
    _, (hq, bq) = table(n, q)
    count = 0
    for u in range(1 << n):
        v = [abs(hq[s])*bq[u ^ s] if not s & ~u else 0 for s in range(1 << n)]
        a = coordinates(v, w)
        assert min(a) >= 0
        for s in subsets(u):
            for j in subsets(s):
                v[j] -= a[s]*abs(h[j])*b[s ^ j]
            count += 1
        assert not any(v)
    return count


def triangle(g, w):
    """Direct triangular solve on every induced support, using the same cuts."""
    n = len(g)
    _, sign, _ = _tables(g)
    _, (h, b) = table(n, w)
    cols = [{0: 1}]
    for s in range(1, 1 << n):
        col = {0: 1}
        for part in components(g, s):
            if sign[part] < 0:
                factors = [part]
            else:
                t = next(t for t in range(1, part) if not t & ~part and all(
                    not (g[i.bit_length()-1] & (part ^ t if t & i else t)).bit_count() % 2
                    for i in _bits(part)))
                factors = [t, part ^ t]
            for j in factors:
                col.update({i | j: -sign[j]*v for i, v in col.items()})
        verified(col, g)
        cols.append(col)
    result = {}
    for u in range(1, 1 << n):
        out = {s: abs(h[s])*b[u ^ s] for s in subsets(u)}
        for s in sorted(out, reverse=True):
            a = out[s]
            result[u, s] = a
            for j, c in cols[s].items():
                out[j] -= c*a
        assert not any(out.values()) and not result[u, 0]
    return result


def run():
    total = 0
    for n in range(4, 7):
        for g in blocks(n):
            total += nested(g)
            w = {e: F(3+(k % 3), 5) for k, e in enumerate(edges(g))}
            for x in (F(1, 17), F(1, 4), F(1, 2)):
                verify_coordinates(g, w, [x/(1+i % 2) for i in range(n)])
    print('Nested coordinates', total)
    g, left, _ = example(1)
    w = dict.fromkeys(edges(g), 1)
    full = (1 << len(g))-1
    base = triangle(g, w)
    assert [(i, v) for i, v in base.items() if v < 0] == [((full, left), -1)]
    w[1, 7] = F(3, 4)
    result = triangle(g, w)
    assert min(result.values()) == result[full, left] == 0
    assert verify_coordinates(g, w, [F(1, 7)]*8)
    _, sign, _ = _tables(g)
    assert sum(h*F(3, 20)**s.bit_count() for s, h in enumerate(sign)) < 0
    t = [F(1, 7)]*8
    # The best admissible weight on this edge is attained. Decreasing it
    # gives a negative coordinate already on one of the two singleton sets.
    def signed(mask):
        return sum(sign[s]*prod(t[i] for i in range(8) if s >> i & 1) for s in subsets(mask))
    assert min(7**8*signed(u) for u in range(256)) == 78912
    d = signed(full ^ 2 ^ 128)
    p = max(1-signed(full ^ i)/d for i in (2, 128))
    assert p == F(4337, 9191)
    assert verify_coordinates(g, w | {(1, 7): p}, t)
    assert not verify_coordinates(g, w | {(1, 7): p-F(1, 1000)}, t)
    print('Triangle coordinates per weight', len(result), 'sharp weight at 1/7', p)


if __name__ == '__main__':
    run()
