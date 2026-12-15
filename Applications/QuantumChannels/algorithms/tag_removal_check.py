"""Direct squarefree checks for the two tag reductions and the forbidden-set example."""

from functools import cache

from chain_contacts_check import neighbours
from common_cycles import decompose, prepare
from common_cycles_check import charges
from mixed_incidence import both, parity
from reconnecting_paths_check import components
from squarefree import _bits, _subsets, _tables
from squarefree_check import blocks
from twin_filter_check import data


def check(g, example=False):
    u = (1 << len(g))-1
    left = 1
    for _ in g:
        for row in g:
            if row & left:
                left |= row
    odd, h, inv = _tables(g)
    marked = data(g, 0)
    _, den, rec, _ = marked
    if any(den[s] == -1 and s.bit_count() > 1 and len(tuple(components(g, s))) == 1
           for s in _subsets(u)):
        assert not example
        return None

    @cache
    def pieces(t):
        return tuple(components(g, t))

    @cache
    def payments(a, b, v):
        # Collect contributions by the exterior sites in components touching A.
        weights = {}
        for t in both(v):
            if not den[t | a | b]:
                continue
            active = sum(c for c in pieces(t | a | b) if c & a)
            if not active & b:
                key = active & v
                weights[key] = weights.get(key, 0)+h[t]*rec[v ^ t]
        return tuple(weights.items())

    def tags(a, b, v, d=0):
        return sum(w for sites, w in payments(a, b, v) if not sites & d)

    @cache
    def ratio(v, p):
        raw = sum(parity(t & p)*h[t]*inv[v ^ t] for t in both(v))
        q, r = divmod(raw, 1 << v.bit_count())
        assert r == 0
        return q

    if example:
        a, v, d = 448, 63, 48
        assert neighbours(g, a) == 15
        assert tags(a, 0, v) == 0
        assert tags(a, 0, v, d) == -1
        return

    choices = decompose(g, left, 0, den)
    terms = prepare(g, den, rec, choices)
    charges(g, left, 0, terms, marked, choices)
    stats = [1, 0, 0, 0]
    for s in _subsets(u):
        if not (s & left and s & ~left) or neighbours(g, s) & s:
            continue
        for a in (s & left, s & ~left):
            b = s ^ a
            v = u ^ s
            p = neighbours(g, a)
            q = neighbours(g, b)
            value = tags(a, b, v)
            assert value == terms[tuple(sorted(_subsets(s)))]
            total = 0
            for x in both(v ^ p):
                d = (x | neighbours(g, x) | q) & v
                total += tags(b, 0, x)*tags(a, 0, v ^ x, d)
            assert total == value
            stats[1] += 1

            signs = {parity(neighbours(g, l) & a) for l in _subsets(p) if not odd[l] & a}
            if len(signs) <= 1:
                for d in both(v):
                    assert tags(a, 0, v, d) >= 0
                    stats[2] += 1
            else:
                assert p.bit_count() >= 4

            for i in _bits(a):
                if any(den[t | s] and not any(c & a and c & b for c in pieces(t | s))
                       and any(c & i and (c & a).bit_count() >= 3 and parity(c & a) < 0
                               for c in pieces(t | s)) for t in both(v)):
                    continue
                n = neighbours(g, i)
                lower = sum(ratio(v ^ t, n)*tags(a ^ i, b, t) for t in both(v ^ n))
                assert value >= lower >= 0
                stats[3] += 1
    return stats


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    check((240, 240, 320, 384, 3, 3, 7, 11, 12), example=True)
    for n in range(4, 11):
        counts = [result for g in blocks(n) if (result := check(g))]
        print(n, tuple(map(sum, zip(*counts))), flush=True)
