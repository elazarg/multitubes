"""Exact checks of the contact estimate and the common columns on chain graphs."""

from functools import cache

from common_cycles import decompose, prepare
from common_cycles_check import charges
from mixed_incidence import both, parity
from parity_cost_check import expand
from squarefree import _bits, _subsets, _tables
from twin_filter_check import data


def graphs(n):
    """All binary orders starting on the left and ending on the right."""
    u = (1 << n)-1
    for part in both((u >> 1) ^ 1):
        left = part | 1
        g = tuple((u ^ left) & ~(2*x-1) if left & x else left & (x-1) for x in _bits(u))
        yield g, left


def neighbours(g, s):
    out = 0
    for i in _bits(s):
        out |= g[i.bit_length()-1]
    return out


def check(g, left):
    """Work in y=z/2 for the contact estimates, in z for the replica."""
    odd, h, inv = _tables(g)
    u = len(h)-1
    marked = data(g, 0)
    _, den, rec, _ = marked
    choices = decompose(g, left, 0, den)
    assert all(den[s] == 1 or s.bit_count() == 1 for s in choices)
    terms = prepare(g, den, rec, choices)
    charges(g, left, 0, terms, marked, choices)
    assert expand(terms, odd, 0)[0] == rec[u]

    @cache
    def square(v):
        return sum(inv[t]*inv[v ^ t] for t in both(v))

    @cache
    def b(v, p):
        return sum(h[t]*inv[v ^ t] for t in both(v & ~p))

    @cache
    def r(v, p):
        return sum(parity(t & p)*h[t]*inv[v ^ t] for t in both(v))

    @cache
    def deficit(v, p):
        sq = sum(b(t, p)*b(v ^ t, p) for t in both(v))
        assert 0 <= sq-r(v, p) <= sq-2*b(v, p)+int(v == 0)
        return sq-r(v, p)

    @cache
    def single(v, tags):
        return sum(h[t]*(1 << t.bit_count())*square(v ^ t)
                   for t in both(v) if den[t | tags])

    pairs = tests = 0
    for s in _subsets(u):
        a, c = s & left, s & ~left
        if not a or not c or neighbours(g, s) & s:
            continue
        p, q = neighbours(g, a), neighbours(g, c)
        assert all(g[i.bit_length()-1] & q == q for i in _bits(p))
        pairs += 1
        for v in both(u ^ s):
            tests += 1
            assert single(v & ~q, a) >= r(v & ~q, p)
            assert single(v & ~p, c) >= r(v & ~p, q)
            # Compute the completion sum independently of the column expansion.
            actual = sum(h[t]*(1 << t.bit_count())*square(v ^ t)
                         for t in both(v) if den[t | s] and not (t & p and t & q))
            # Forbid simultaneous contacts in the signed polynomial.
            exc = sum(h[t]*inv[v ^ t] for t in both(v) if not (t & p and t & q))
            assert exc >= 0
            if v == u ^ s:
                key = tuple(sorted(_subsets(s)))
                assert actual == terms[key] << v.bit_count()
            assert actual >= 0
            deficit(v & ~q, p)
            deficit(v & ~p, q)
    return pairs, tests


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    for n in range(2, 10):
        cases = [check(g, left) for g, left in graphs(n)]
        print(n, len(cases), sum(a for a, b in cases), sum(b for a, b in cases), flush=True)
