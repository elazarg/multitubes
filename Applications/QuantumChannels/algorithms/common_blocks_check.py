"""Certify the simultaneous shifted bound at all roots of small bipartite blocks."""

from collections import Counter
from functools import cache
from multiprocessing import Pool

from mixed_incidence import both, parity
from reconnecting_paths_check import components
from replica_check import refined_tables, search
from squarefree import _basis, _bits, _tables
from squarefree_check import blocks


def check(g):
    u = (1 << len(g))-1
    left = 1
    for _ in g:
        for x in _bits(left):
            for y in _bits(g[x.bit_length()-1]):
                left |= g[y.bit_length()-1]
    assert all(not row & (left if (1 << i) & left else u ^ left) for i, row in enumerate(g))
    odd, h, inv = _tables(g)
    basis = _basis(g, odd, h)

    original = basis.copy()
    # In a connected positive even selection take its two whole colours.
    # Products over disconnected selections must use the same choice.
    for s in range(1, u+1):
        if s & odd[s]:
            continue
        parts = tuple(components(g, s))
        if len(parts) > 1:
            a = parts[0]
            basis[s] = {i | j: c*d for i, c in basis[a].items()
                        for j, d in basis[s ^ a].items()}
        elif h[s] == 1:
            a, b = s & left, s & ~left
            basis[s] = {0: 1, a: -parity(a), b: -parity(b), s: 1}

    @cache
    def ratio(v, t):
        """Direct division of Z_t by Z, at variables z/2."""
        num = sum(parity(x & t)*h[x]*inv[v ^ x] for x in both(v))
        value, rem = divmod(num, 1 << v.bit_count())
        assert not rem and value >= 0
        return value

    @cache
    def pair(v, t, d):
        return sum(ratio(w, w & t)*ratio(v ^ w, (v ^ w) & d) for w in both(v))

    @cache
    def validate(items):
        span = {0: 1}
        for s, sign in items:
            assert type(sign) is int and abs(sign) == 1
            if s not in span:
                assert all(s & odd[t] == t & odd[s] for t in span)
                span.update({s ^ t: w*sign for t, w in span.items()})
        assert span == dict(items)

    def prove(target):
        terms = search(target, basis, odd)
        got = dict.fromkeys(target, 0)
        for w, col in terms:
            assert type(w) is int and w > 0
            validate(tuple(col.items()))
            for z, value in col.items():
                got[z] += w*value
        assert got == target
        return terms

    @cache
    def inverse(v, m):
        if not v:
            return 1
        return -sum(h[s]*inverse(v ^ s, m & ~s) for s in both(v)
                    if s and not s & (odd[s] ^ m))

    @cache
    def target(v, m, t, d):
        return sum(pair(w, w & t, w & d)*inverse(v ^ w, m & ~w) for w in both(v))

    unmarked = basis
    patterns = comparisons = 0
    for m, op in refined_tables(g, odd, h):
        basis = original if m else unmarked
        assert op == {z: inverse(u ^ z, m & ~z) for z in both(u) if not z & (odd[z] ^ m)}
        terms = prove(op)
        patterns += 1
        for x in _bits(u):
            l = u ^ x
            n = g[x.bit_length()-1]
            cost = Counter()
            for w, col in terms:
                if any(y & x for y in col):
                    for y, value in col.items():
                        if not x & y:
                            cost[y] += value*w
            assert all(parity(z & n) == 1 for z in cost)
            masks = set(both(l & left)) | set(both(l & ~left))
            for t in masks:
                comparisons += 1
                if t ^ n in masks and t ^ n < t:
                    continue
                slack = {}
                for z in op:
                    if not z & x:
                        v = l ^ z
                        slack[z] = target(v, m & v, t & v, (t ^ n) & v)-parity(z & t)*cost[z]
                prove(slack)
    assert patterns == 1 << (len(g)-1)
    return patterns, comparisons


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    with Pool(4) as pool:
        for n in range(4, 9):
            cases = pool.map(check, blocks(n), chunksize=1)
            print(n, len(cases), sum(p for p, c in cases), sum(c for p, c in cases), flush=True)
