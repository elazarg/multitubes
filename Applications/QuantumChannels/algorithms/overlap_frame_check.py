"""Exact tests of the two-colour construction, independent of the norm estimate."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement, combinations
from math import prod

from overlap_frame import Frame, bits, expand, sign, subsets

counts = Counter()


def check_column(f, a, j, pivots):
    adj = [f.N[1 << i] << f.m for i in range(f.m)] + list(f.d.values())

    def z(mask):
        return sum(1 << i for i, row in enumerate(adj) if sign(row & mask) < 0)

    def h(mask):
        return sign(mask)*sign(z(mask) & mask & f.L)

    blocks = f.column(a, j, pivots)
    for block in blocks:
        assert any(s == -h(k) for k, s in block)
        for (k, _), (l, _) in combinations(block, 2):
            assert k & z(l) == l & z(k)
        for k, _ in block:
            assert not (k | z(k)) & ((f.R ^ f.N[a]) << f.m)
    terms = expand(blocks)
    assert terms.pop(a | j << f.m) == 1
    assert sum(map(abs, terms.values())) + 1 <= 6**a.bit_count()
    for k in terms:
        b = k & f.L
        assert b != a and not b & ~a
        untouched = f.N[b] & ~f.N[a ^ b]
        mask = pivots
        if pivots == -1:
            mask = 0
            for part in f.graph.parts[a]:
                for x in f.bases[part].values():
                    mask |= x
        else:
            assert not (k >> f.m) & ~j & ~pivots
        assert not (j ^ (k >> f.m)) & untouched & ~mask
    counts['columns'] += 1
    counts['transfers'] += len(blocks) > 1


def check_columns(f, t=None):
    for a in range(1, f.L+1):
        for j in subsets(f.N[a]):
            if t is None:
                check_column(f, a, j, -1)
                continue
            choices = f.choices(a, j, dict(zip(f.d, t, strict=True)))
            assert sum(p for p, _ in choices) == 1
            for p, pivots in choices:
                assert p > 0
                check_column(f, a, j, pivots)
            for k, v in zip(f.d, t, strict=True):
                if not k & j:
                    assert sum(p for p, mask in choices if k & mask) <= v


def reconstruct(f, t, coeff, averaged=True):
    # Work with the raw K coefficients and multiply back by the signed
    # denominator. No row normalization, restrictions of words or limits.
    weights = [prod(t[k.bit_length()-1] for k in bits(j)) for j in range(f.R+1)]
    scale = [prod((1-v)/(1+v) for k, v in enumerate(t) if d & (1 << k))
             for d in (f.N[1 << i] for i in range(f.m))]
    factors = [prod(scale[k.bit_length()-1] for k in bits(a)) for a in range(f.L+1)]
    p = [sum(f.h(a, j)*w for j, w in enumerate(weights))*factors[a] for a in range(f.L+1)]
    inv = [1]
    for a in range(1, f.L+1):
        inv.append(-sum(p[b]*inv[a ^ b] for b in subsets(a) if b)/p[0])
    result = Counter()
    for (a, j, x), c in coeff.items():
        ext = f.R ^ f.N[a]
        word = tuple((k << f.m, 1 if k & x else -1) for k in bits(ext))
        mult = c * factors[a] * weights[j] / (1 << ext.bit_count())
        mult *= prod(1+s*t[k.bit_length()-1-f.m] for k, s in word)
        params = dict(zip(f.d, t, strict=True))
        for weight, column in f.mixture(a, j, params, averaged):
            for mask, u in expand([block + word for block in column]).items():
                result[mask] += mult*weight*u
    for a in range(f.L+1):
        for j, w in enumerate(weights):
            assert result[a | j << f.m] == inv[f.L ^ a]*factors[a]*w
            counts['raw entries'] += 1


def check_graph(m, right):
    f = Frame(m, right)
    check_columns(f)
    if len(f.graph.parts[f.L]) != 1:
        return
    limit = f.coefficients([1]*len(right))
    assert limit == f.limit()
    assert limit.pop((0, 0, 0)) == 0 and min(limit.values()) >= 1
    counts['limit entries'] += len(limit)+1
    t = [Q(1, 1000+i) if d.bit_count() == 1 else Q(15+i, 16+i)
         for i, d in enumerate(right)]
    c = f.coefficients(t)
    assert c[0, 0, 0] == 0 and sum(v > 0 for v in c.values()) == len(c)-1
    reconstruct(f, t, c)
    counts['connected'] += 1


if __name__ == '__main__':
    for r in range(1, 4):
        for ds in combinations_with_replacement(range(1, 8), r):
            check_graph(3, ds)
    for ds in [(3, 5, 6, 7), (3, 3, 5, 5, 6), (1, 2, 3, 5, 6, 7)]:
        check_graph(3, ds)
    for ds in [(7, 13, 11, 14), (3, 6, 12), (3, 6, 12, 9, 15)]:
        check_graph(4, ds)
    for ds in combinations(range(1, 16), 4):
        check_columns(Frame(4, ds))
    # Disjoint splitting cannot divide the left sites of the seven-site example.
    f = Frame(3, [3, 5, 6, 7])
    assert f._split(7, 15, 15, f.bases[7]) is None and len(f.column(7, 15)) == 2
    # This choice of columns has a real limitation even on a path.
    f = Frame(4, [3, 6, 12])
    t = [Q(1, 10)]*3
    c = f.coefficients(t, averaged=False)
    assert c[2, 0, 0] == Q(-1090, 1331)
    reconstruct(f, t, c, averaged=False)
    assert f.coefficients(t)[2, 0, 0] == Q(-1090, 1331)
    # Independent inclusion with different probabilities at repeated sites.
    # One plus sign on a very weak shared site tests the small margin.
    f = Frame(3, [3, 3, 3, 5, 5, 6, 7])
    t = [Q(1, 10**9), Q(3, 4), Q(2, 3), Q(1, 4), Q(1, 2), Q(3, 5), Q(4, 5)]
    check_columns(f, t)
    c = f.coefficients(t)
    assert 0 < c[0, 0, 1] < Q(1, 10**6) and min(c.values()) == 0
    reconstruct(f, t, c)
    # Six terminals, the ring plus a common neighbour. Check every restriction.
    for a in range(1, 64):
        right = [d & a for d in [3, 6, 12, 24, 48, 33, 63] if d & a]
        f = Frame(a.bit_count(), [sum(1 << i for i, k in enumerate(bits(a)) if d & k)
                                  for d in right])
        c = f.coefficients([Q(1, 2)]*len(right), averaged=False)
        assert c.pop((0, 0, 0)) == 0 and min(c.values()) > 0
        counts['six-terminal restrictions'] += 1
    print(dict(counts))
