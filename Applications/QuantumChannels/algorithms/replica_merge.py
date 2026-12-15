"""Prepare individual replica operators and certify simultaneous shifted costs.

A column is a tuple of signed nonzero masks in K coordinates. Its identity
coefficient is one. Graphs retain the same bit positions through deletions.
"""

from collections import Counter
from fractions import Fraction
from functools import cache

from mixed_incidence import Construction, add, adjacent, both, cut, extend, merge, parity
from squarefree import _bits, _subsets


def append(terms, word):
    return Counter({extend(group, word): w for group, w in terms.items()})


def transform(terms, mapping):
    out = Counter()
    for group, weight in terms.items():
        out[tuple(sorted(mapping(abs(x))*(1 if x > 0 else -1) for x in group))] += weight
    return out


def leaf(terms, i, b):
    return transform(terms, lambda x: x | i if x & b else x)


def passive(terms, f):
    return Counter({p: w for p, w in terms.items() if not any(abs(x) & f for x in p)})


class Replicas(Construction):
    def __init__(self, left):
        super().__init__(left)
        for name in ('den', 'reciprocal', 'signed'):
            setattr(self, name, cache(getattr(self, name)))

    def den(self, g, v, m):
        return 0 if v & (self.odd(g, v) ^ m) else self.z(g, v)

    def reciprocal(self, g, v, m):
        return -sum(self.den(g, w, m)*self.reciprocal(g, v ^ w, m)
                    for w in _subsets(v)) if v else 1

    def signed(self, g, v, m, t):
        return sum(parity(w & t)*self.den(g, w, m)*self.reciprocal(g, v ^ w, m)
                   for w in both(v))

    def ratios(self, g, u, *masks):
        return Fraction(self.scalar(g, u, masks), 1 << u.bit_count())

    def product(self, g, u, m, scalar, fixed=0, f=0, shift=None):
        """Convolve the scalar with smaller preparations, retaining fixed sites."""
        out = Counter()
        for x in both(u ^ fixed):
            v = u ^ x
            if parity(v & m) < 0:
                continue
            w = scalar(x)
            assert w >= 0
            if not w:
                continue
            h = cut(g, v)
            if shift is None:
                terms = self.prepare(h, v, m & v, f)
            else:
                terms = self.slack(h, v, m & v, f, shift & v)
            add(out, terms, w)
        return out

    def prepare(self, g, u, m, f=0):
        if parity(m) < 0:
            return Counter()
        if not f:
            left = u & self.left
            if not left:
                out = Counter({(): 1}) if not m else Counter()
                for i in _bits(u):
                    out = append(out, i)
                return out
            f = left & -left
        l = u ^ f
        n = adjacent(g, f)
        if not n:
            return Counter() if m & f else append(self.prepare(g, l, m), f)
        if n.bit_count() == 1:
            if m & f:
                return leaf(self.prepare(cut(g, l), l, (m ^ f) ^ n), f, n)
            x = l ^ n
            r = adjacent(g, n) & x
            out = self.prepare(cut(g, l), l, m).copy()
            add(out, append(self.product(g, x, m, lambda v: self.ratios(g, v, r)), f))
            return out
        _, i = self.shape(g, u, f)
        assert i
        a = adjacent(g, i) ^ f
        h = cut(g, u ^ i)
        s = n ^ i
        x = l ^ i ^ a
        if not a:
            if m & i:
                return leaf(self.prepare(h, u ^ i, m ^ i ^ f, f), i, f)
            out = self.prepare(h, u ^ i, m, f).copy()
            add(out, append(self.product(g, x, m, lambda v: self.ratios(g, v, s)), i))
            return out
        r = adjacent(h, a)
        if m & i:
            out = Counter()
            for b, mask in ((f, r), (a, s)):
                for change in (0, b):
                    part = self.product(g, x | b, (m ^ change) & (x | b),
                                        lambda v: self.ratios(g, v, mask), b, b)
                    add(out, leaf(part, i, b) if change else part)
            return out
        out = Counter()
        add(out, self.prepare(h, u ^ i, m, f), 2)
        q, y = merge(g, a, f, i), x | f
        marks = (m & y) ^ (f if m & a else 0)
        terms = self.prepare(q, y, marks, f)
        rest = passive(terms, f)

        def split(z):
            b = bool(z & f)
            bit = (parity(z & r) < 0) ^ (b and bool(m & a))
            return (z | (a if b else 0) | (i if bit else 0)) * (-1 if b ^ bit else 1)

        add(out, transform(terms-rest, split))
        add(out, append(rest, -i), Fraction(1, 2))
        extra = self.slack(q, y, marks, f, r).copy()

        def payment(v):
            return 2*sum(self.ratios(g, z, r)*self.ratios(g, v ^ z, s)
                         for z in both(v) if parity((z | a) & m) == 1)

        add(extra, self.product(g, x, m, payment))
        add(out, append(extra, i), Fraction(1, 2))
        return out

    def slack(self, g, u, m, f, t):
        """Columns of the full-degree right side minus the shifted charge."""
        assert parity(m) > 0 and not t & self.left
        n, l = adjacent(g, f), u ^ f
        if n.bit_count() <= 1:
            t &= ~n
            x = l ^ n
            h = cut(g, x)
            out = Counter()
            if n:
                add(out, self.product(g, l, m, lambda v: self.ratios(g, v, t, t), n))
                if m & f:
                    rest = passive(self.prepare(cut(g, l), l, (m ^ f) ^ n), n)
                    add(out, transform(rest, lambda z: parity(z & t)*z))
            if not n and m & f:
                return self.product(g, l, m, lambda v: self.ratios(g, v, t, t))
            r = adjacent(g, n) & x if n else 0

            def payment(v):
                return sum(self.ratios(g, v ^ z, r) *
                           (self.ratios(g, z, t, t)-parity((x ^ v) & t)*self.signed(h, z, m, t))
                           for z in both(v))

            add(out, self.product(g, x, m, payment))
            return out

        _, i = self.shape(g, u, f)
        if not t & i:
            t ^= n
        j, d, a = t ^ i, t ^ n, adjacent(g, i) ^ f
        h = cut(g, u ^ i)
        x = l ^ i ^ a
        if not a:
            if m & i:
                return self.slack(h, u ^ i, m ^ i ^ f, f, j)
            out = self.slack(h, u ^ i, m, f, j).copy()
            add(out, append(self.product(g, x, m, lambda v: self.ratios(g, v, j, d)), i))
            return out
        r = adjacent(h, a)
        out = Counter()
        if m & i:
            for change in (0, f):
                part = self.product(g, x | f, (m ^ change) & (x | f),
                                    lambda v: self.ratios(g, v, r), f, f, j)
                add(out, part)
            add(out, self.product(g, l, m, lambda v: self.ratios(g, v, j, d), i | a))
            add(out, self.product(g, x | a, m, lambda v: self.ratios(g, v, j, d), a))
            add(out, self.product(g, x, m, lambda v: self.ratios(g, v, j, d, r)
                                  - self.ratios(g, v, j, d ^ r)))
            return out
        add(out, self.slack(h, u ^ i, m, f, j), 2)
        q, y = merge(g, a, f, i), x | f
        marks = (m & y) ^ (f if m & a else 0)
        add(out, append(self.slack(q, y, marks, f, j ^ r), -i), Fraction(1, 2))
        add(out, append(self.slack(q, y, marks, f, j), i), Fraction(1, 2))

        def payment(v):
            return (self.ratios(g, v, j, d, r) - self.ratios(g, v, j, d ^ r)
                    + sum(self.ratios(g, z, r)*self.ratios(g, v ^ z, j, d)
                          for z in both(v) if parity((z | a) & m) == 1))

        extra = self.product(g, x, m, payment)
        add(out, append(extra, i))
        return out
