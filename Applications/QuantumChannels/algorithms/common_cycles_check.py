"""Check the common construction and its shifted scalar bounds by direct division."""

from collections import Counter
from functools import cache

from common_cycles import decompose, prepare
from mixed_incidence import both, parity
from parity_cost_check import expand, ratios
from reconnecting_paths_check import components
from squarefree import _bits, _subsets
from squarefree_check import blocks
from twin_filter_check import data


def scalar_test(g, left, m, zero, marked, choices):
    """Verify coefficientwise the scalar payments for each root and shift."""
    u = (1 << len(g))-1
    pair = ratios(g)
    _, h, inv, _ = zero
    _, hm, im, _ = marked

    @cache
    def quotient(s, b, marks):
        num, rec = (hm, im) if marks else (h, inv)
        return sum(num[v]*rec[s ^ v] for v in both(s & b))

    count = 0
    for x in _bits(u):
        l = u ^ x
        n = g[x.bit_length()-1]
        d = l ^ n
        cycles = {}
        for c in _subsets(u):
            if not c & x or h[c] != 1 or len(tuple(components(g, c))) != 1:
                continue
            b = u ^ c
            for i in _bits(c):
                b &= ~g[i.bit_length()-1]
            cycles[c ^ x] = b
        for s in both(l):
            q = sum(quotient(s ^ p, b, True) for p, b in cycles.items()
                    if p & s == p and (p | x) in choices)
            assert quotient(s, d, True) >= q
        for t in set(both(l & left)) | set(both(l & ~left)):
            for s in both(l):
                base = sum(pair(s ^ v, 0, n)*pair(v, t, t) for v in both(s & d))
                extra = 0
                for p, b in cycles.items():
                    if p & s != p:
                        continue
                    sign = parity(p & t)
                    for v in both((s ^ p) & d):
                        z = s ^ p ^ v
                        diff = pair(v, t, t)*(1 if v & ~b else 1-sign)
                        w = quotient(z, b, False)
                        if (p | x) in choices:
                            assert w >= quotient(z, b, True) >= 0
                        extra += w*diff
                assert base+extra == pair(s, t, t ^ n), (g, x, s, t)
                count += 1
    return count


def charges(g, left, m, terms, marked, choices):
    """Compare the projected column cost with the component formula at every root."""
    u = (1 << len(g))-1
    odd, den, inv, _ = marked
    got = expand(terms, odd, m)
    for z in both(u):
        assert got[z] == (inv[u ^ z] if den[z] else 0)
    for x in _bits(u):
        cost = Counter()
        for p, w in terms.items():
            if any(abs(y) & x for y in p):
                cost[0] += w
                for y in p:
                    if not abs(y) & x:
                        cost[abs(y)] += w if y > 0 else -w
        expected = Counter()
        for c in choices:
            if not c & x:
                continue
            b = u ^ c
            for i in _bits(c):
                b &= ~g[i.bit_length()-1]
            for z in both(b):
                if den[z]:
                    w = inv[u ^ c ^ z]
                    expected[z] += w
                    if den[c] > 0:
                        for a in ((c ^ x) & left, (c ^ x) & ~left):
                            expected[z | a] -= parity(a)*w
        assert cost == expected, (g, m, x, cost, expected)


def check(g, shifts):
    u = (1 << len(g))-1
    left = (1 << min(i for i, row in enumerate(g) if row & 1))-1
    assert all(not (row & (left if left >> i & 1 else u ^ left)) for i, row in enumerate(g))
    zero = data(g, 0)
    count = tested = 0
    for m in both(u) if shifts else (0,):
        if parity(m) < 0:
            continue
        marked = data(g, m)
        _, den, inv, _ = marked
        choices = decompose(g, left, m, den)
        if choices is None:
            continue
        terms = prepare(g, den, inv, choices)
        charges(g, left, m, terms, marked, choices)
        count += 1
        if shifts:
            tested += scalar_test(g, left, m, zero, marked, choices)
    return count, tested


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    for n in range(4, 11):
        cases = [check(g, n <= 6) for g in blocks(n) if max(d.bit_count() for d in g) <= 3]
        print(n, len(cases), sum(x for x, y in cases), sum(y for x, y in cases), flush=True)
