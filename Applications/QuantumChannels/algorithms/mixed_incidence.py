"""Construct zero-replica columns and simultaneous split certificates.

Graphs use a tuple of neighbour masks, with the left colour passed separately.
Columns are pairs of groups, one per colour. Each nonzero word is stored as
its positive or negative mask in the W coordinates of mixed-incidence.md.
"""

from collections import Counter
from fractions import Fraction
from functools import cache

from squarefree import _bits, _subsets

ONE = ((), ())


def parity(x):
    return -1 if x.bit_count() % 2 else 1


def both(s):
    return (0, *_subsets(s))


def add(out, terms, weight=1):
    for key, value in terms.items():
        out[key] += weight*value


def extend(group, word):
    extra = [(1 if x*word > 0 else -1)*(abs(word) ^ abs(x)) for x in group]
    return tuple(sorted((*group, word, *extra)))


def attach(terms, side, word):
    out = Counter()
    for column, w in terms.items():
        pair = list(column)
        pair[side] = extend(pair[side], word)
        out[tuple(pair)] += w
    return out


def shift(terms, mask):
    out = Counter()
    for (p, q), w in terms.items():
        out[p, tuple(sorted(y*parity(abs(y) & mask) for y in q))] += w
    return out


def uncharged(terms, f):
    return {(p, q): w for (p, q), w in terms.items()
            if q and not any(abs(x) & f for x in p)}


def lift(terms, f, a, i, r):
    out = Counter()
    for (p, q), w in terms.items():
        if any(abs(x) & f for x in p):
            left = tuple(sorted(x + (a if x > 0 else -a) if abs(x) & f else x for x in p))
            right = tuple(sorted(y + (i if y > 0 else -i) if parity(abs(y) & r) < 0 else y
                                 for y in q))
            out[left, right] += w
        elif q:
            add(out, attach({(p, q): w}, 1, i), Fraction(1, 2))
        else:
            out[p, q] += w
    return out


def adjacent(g, b):
    return g[b.bit_length()-1]


def cut(g, sites):
    return tuple(n & sites if (1 << j) & sites else 0 for j, n in enumerate(g))


def merge(g, a, f, i):
    h = list(g)
    h[f.bit_length()-1] ^= adjacent(g, a)
    h[a.bit_length()-1] = h[i.bit_length()-1] = 0
    for j, n in enumerate(g):
        if n & a and 1 << j != i:
            h[j] = n ^ a ^ f
    return tuple(h)


class Construction:
    """One instance, with caches shared between the different requested splits."""

    def __init__(self, left):
        self.left = left
        for method in ("odd", "z", "ratio", "scalar", "prepare", "recip", "slack"):
            setattr(self, method, cache(getattr(self, method)))

    def odd(self, g, s):
        value = 0
        for b in _bits(s):
            value ^= adjacent(g, b)
        return value

    def z(self, g, s):
        if not s:
            return 1
        b = s & -s
        return -parity(adjacent(g, b) & s)*self.z(g, s ^ b)

    def ratio(self, g, s, t):
        """Coefficient of R_t scaled up by 2^|s|."""
        return (parity(s & t)*self.z(g, s)
                - sum(self.z(g, a)*self.ratio(g, s ^ a, t) for a in _subsets(s)))

    def scalar(self, g, s, masks):
        if not masks:
            return int(not s)
        if len(masks) == 1:
            return self.ratio(g, s, masks[0])
        return sum(self.ratio(g, a, masks[0])*self.scalar(g, s ^ a, masks[1:])
                   for a in both(s))

    def product(self, g, u, factors):
        """Sum of products of ratios times F, with an optional variable sign reversal."""
        out = Counter()
        for v in both(u):
            s = u ^ v
            w = sum(c*parity(v & x)*self.scalar(g, s, masks) for c, masks, x in factors)
            assert w >= 0
            if w:
                add(out, self.prepare(cut(g, v), v), Fraction(w, 1 << s.bit_count()))
        return out

    def shape(self, g, u, f):
        """Find a marked left vertex incident to a right leaf or pair."""
        for v in _bits(u & ~self.left):
            n = adjacent(g, v)
            if n and n.bit_count() <= 2 and (not f or n & f):
                return f or (n & -n), v
        return 0, 0

    def prepare(self, g, u, f=0):
        """Return the signed columns. Use f=0 for no mark, or a single left bit."""
        if not u:
            return Counter({ONE: 1})
        if f and not adjacent(g, f):
            return attach(self.prepare(g, u ^ f), 0, -f)
        b, i = self.shape(g, u, f)
        if not b and f:
            return self.prepare(g, u)
        if i:
            a = adjacent(g, i) ^ b
            h = cut(g, u ^ i)
            if not a:
                out = self.prepare(h, u ^ i, b).copy()
                z = u ^ i ^ b
                extra = self.product(cut(g, z), z, [(1, (adjacent(h, b),), 0)])
                add(out, attach(extra, 1, -i))
                return out
            out = Counter()
            add(out, self.prepare(h, u ^ i, b), 2)
            m, y, r = merge(g, a, b, i), u ^ a ^ i, adjacent(h, a)
            add(out, lift(self.prepare(m, y, b), b, a, i, r))
            add(out, attach(self.slack(m, y, b, r), 1, -i), Fraction(1, 2))
            return out
        for j in _bits(u):
            n = adjacent(g, j)
            if not n:
                return attach(self.prepare(g, u ^ j), int(not j & self.left), -j)
            if n.bit_count() == 1:
                h = cut(g, u ^ j)
                out = self.prepare(h, u ^ j).copy()
                z = u ^ j ^ n
                extra = self.product(cut(g, z), z, [(1, (adjacent(h, n),), 0)])
                add(out, attach(extra, 0, -j))
                return out
        # With at most two right sites of degree above two this is complete bipartite.
        p, q = u & self.left, u & ~self.left
        assert q.bit_count() == 2 and all(adjacent(g, b) == q for b in _bits(p))
        out = Counter()
        for s in _subsets(p):
            if parity(s) > 0:
                out[(-s,), (-q,)] += 1
        for side, mask in enumerate((p, q)):
            for s in _subsets(mask):
                value = sum(parity(t)*self.recip(g, u ^ s ^ t) for t in both(u ^ s)
                            if not (s | t) & self.odd(g, s | t))
                assert value >= 0
                if value:
                    term = Counter({ONE: value})
                    for bit in _bits(s):
                        term = attach(term, side, -bit)
                    add(out, term)
        return out

    def recip(self, g, s):
        if not s:
            return 1
        return -sum(parity(t)*self.recip(g, s ^ t) for t in _subsets(s)
                    if not t & self.odd(g, t))

    def slack(self, g, u, f, t):
        """Decompose 3 R_t R_d F minus the shifted cost at f."""
        n, l = adjacent(g, f), u ^ f
        d = t ^ n
        _, i = self.shape(g, u, f)
        if not i:
            if (t & n).bit_count() > (d & n).bit_count():
                t, d = d, t
            out = self.product(cut(g, l), l, [(3, (t, d), 0), (-1, (n, t, t), t)])
            rest = uncharged(self.prepare(g, u, f), f)
            add(out, shift(rest, t))
            return out
        if not i & t:
            t, d = d, t
        j, a = t ^ i, adjacent(g, i) ^ f
        h = cut(g, u ^ i)
        out = Counter()
        add(out, self.slack(h, u ^ i, f, j), 2 if a else 1)
        if not a:
            x = l ^ i
            v = self.product(cut(g, x), x, [(3, (j, d), 0)])
            add(out, attach(v, 1, -i))
            return out
        r = adjacent(h, a)
        m, y = merge(g, a, f, i), u ^ a ^ i
        add(out, attach(self.slack(m, y, f, j ^ r), 1, i), Fraction(1, 2))
        add(out, attach(self.slack(m, y, f, j), 1, -i), Fraction(1, 2))
        x = l ^ i ^ a
        extra = self.product(cut(g, x), x, [(6, (j, d, r), 0), (-3, (j, d ^ r), 0)])
        add(out, attach(extra, 1, -i))
        return out
