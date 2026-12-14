"""Check the weighted deletion lemma and transformed system by exact enumeration."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod

from colour_overlap import bits
from overlap_frame import Frame, expand, reciprocal, sign, subsets
from overlap_packing import packing_bound

counts = Counter()


def check(size, right):
    f = Frame(size, [mask for mask, _ in right])
    e, total = packing_bound(size, right)
    t = dict(zip(f.d, [v for _, v in right], strict=True))
    q = {k: (1-v)/(1+v) for k, v in t.items()}
    a = {i: prod(q[k] for k in bits(f.N[i])) for i in bits(f.L)}
    w = [prod(q[k]**(2*((b & mask).bit_count()//2)) for k, mask in f.d.items())
         for b in range(f.L+1)]
    inv = reciprocal([sign(s)*v for s, v in enumerate(w)])
    pack = [max(sum(e[i] for i in bits(b)) for b in subsets(s)
                if len(f.graph.parts[b]) == b.bit_count()) for s in range(f.L+1)]
    assert pack[-1] == total <= Q(1, 10)

    def data(s, p):
        return sum(sign(b)*w[b]*prod(p[i] for i in bits(b))*inv[s ^ b] for b in subsets(s))

    for vals in product([0, Q(2, 3), 1], repeat=size):
        p = dict(zip(bits(f.L), vals, strict=True))
        for s in range(1, f.L+1):
            base = data(s, p)
            d = {}
            for i in bits(s):
                after = data(s ^ i, {k: 0 if k & f.graph.adj[i] else p[k] for k in bits(s)})
                derivative = data(s, p | {i: 0}) - data(s, p | {i: 1})
                assert abs(derivative-after) <= e[i]*after/8
                d[i] = e[i]*(1-p[i])*after
            for u in subsets(s):
                assert sum(d[i] for i in bits(u)) <= Q(21, 20)*pack[u]*base
                counts['deletion bounds'] += 1

    # Sum over every superset independently of the implementation of choices.
    # Form the scaled columns in raw K coordinates including the exterior word.
    raw = {}
    for b in range(f.L+1):
        nb = f.N[b]
        for j in subsets(nb):
            col = Counter()
            for extra in subsets(nb ^ j):
                v = j | extra
                weight = prod(t[k] if k & extra else 1-t[k] for k in bits(nb ^ j))
                basis = f._basis(b, v)
                pivots = 0
                for mask in basis.values():
                    pivots |= mask
                for term, coeff in expand(f.column(b, j, pivots)).items():
                    col[term] += weight*coeff
            scale = prod(a[i] for i in bits(b))*prod(t[k] for k in bits(j))
            ext = f.R ^ nb
            for x in subsets(ext):
                norm = scale*prod((1+t[k] if x & k else 1-t[k])/2 for k in bits(ext))
                raw[b, j, x] = {mask | (z << size): val*norm*sign(z & ~x)
                                for z in subsets(ext) for mask, val in col.items()}

    c = f.coefficients(list(t.values()))
    target = {(b | j << size): inv[f.L ^ b]*prod(a[i] for i in bits(b))
              *prod(t[k] for k in bits(j)) for b in range(f.L+1) for j in subsets(f.R)}
    ref = {}
    for b, j, x in raw:
        p = {i: 0 if f.graph.closed[b] & i else prod(q[k] for k in bits(x & f.N[i]))
             for i in bits(f.L)}
        ref[b, j, x] = data(f.L ^ b, p)
    for row in raw:
        b, j, x = row
        nb = f.N[b]
        p = {i: prod(q[k] for k in bits(x & f.N[i])) for i in bits(f.L)}
        scale = prod(a[i] for i in bits(b))*prod(t[k] for k in bits(j))
        # Evaluate the transformed row directly, avoiding any formula for the
        # new matrix entries or estimates used in the proof.
        functional = {}
        for extra in subsets(f.L ^ f.graph.closed[b]):
            ne = f.N[extra]
            rest = f.R ^ (nb | ne)
            factor = Q(prod(p[i] for i in bits(extra)))/scale
            factor /= prod(1-t[k] for k in bits(ne))
            factor /= prod(1+t[k] if k & x else 1-t[k] for k in bits(rest))
            for y in subsets(f.R ^ nb):
                functional[b | extra | (j | y) << size] = (
                    factor*f.h(extra, y & ne)*sign(y & rest & ~x))

        def apply(col):
            return sum(value*functional.get(mask, 0) for mask, value in col.items())

        assert apply(target) == ref[row], (right, row, apply(target), ref[row])
        entries = {idx: apply(col) for idx, col in raw.items() if not b & ~idx[0]}
        assert entries[row] == 1
        assert sum(value*c[idx] for idx, value in entries.items()) == ref[row]
        del entries[row]
        cost = sum(abs(value)*ref[idx] for idx, value in entries.items())
        assert cost <= Q(63, 137)*ref[row]
        assert Q(11, 74)*ref[row] <= c[row] <= Q(137, 74)*ref[row]
        counts['transformed rows'] += 1
    counts['graphs'] += 1


if __name__ == '__main__':
    # Test all labelled overlap graphs on four vertices, including isolates.
    masks = [sum(p) for p in combinations([1, 2, 4, 8], 2)]
    for m in range(64):
        check(4, [(d, Q(1599, 1601)) for k, d in enumerate(masks) if (m >> k) & 1])
    check(3, [(7, Q(99, 101)), (3, Q(1, 10**9)), (5, Q(1, 7)), (6, Q(1, 5))])
    check(3, [(3, Q(9, 11)), (3, Q(9, 11)), (7, Q(99, 101)), (1, Q(1, 10**8))])
    check(4, [(d, Q(1599, 1601)) for d in (7, 11, 13, 14)])
    check(4, [(d, Q(399, 401)) for d in (3, 6, 12)])
    # Seven shared neighbours work at any size. A single common site
    # with q=1/100 also works, even with additional weak shared sites.
    assert packing_bound(120, [((1 << 120)-1, Q(1, 3))]*7)[1] < Q(1, 10)
    assert packing_bound(4, [(3, Q(99, 101)), (12, Q(99, 101))])[1] == Q(1, 5)
    assert packing_bound(30, [((1 << 30)-1, Q(99, 101)), (7, Q(1, 500))])[1] == Q(1, 10)
    # Seven sites for each of two groups falls short when disjoint.
    assert packing_bound(4, [(3, Q(1, 3)), (12, Q(1, 3))]*7)[1] > Q(1, 10)
    # Asymmetric groups with a combined weight exactly at the threshold.
    assert packing_bound(4, [(3, Q(2499, 2501)), (12, Q(621, 629))])[1] == Q(1, 10)
    print(dict(counts))
