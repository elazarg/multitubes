"""Construct signed subgroups for the square of a sign ratio at any mark pattern."""

from collections import Counter
from functools import cache
from fractions import Fraction

from mixed_incidence import add, both, cut, parity
from replica_merge import Replicas, append, passive, transform
from squarefree import _subsets


class MarkedJoint(Replicas):
    """Use the replica merge for all the required smaller comparisons."""

    def merged(self, g, u, m, s, j=0):
        f = s & -s
        b = u ^ s
        n = self.odd(g, s)
        q = tuple(n if 1 << j == f else row ^ f if n & (1 << j) else row
                  for j, row in enumerate(cut(g, b)))
        marks = (m & b) | (f if parity(s & m) < 0 else 0)
        terms = self.prepare(q, b | f, marks, f)
        out = Counter()
        for group, w in (terms-passive(terms, f)).items():
            kept = []
            for word in group:
                z = abs(word)
                if (self.odd(g, z & b) ^ (m if z & f else 0)) & s:
                    continue
                zsign = parity(z & j)
                if z & f:
                    z = -parity(s)*(z ^ f ^ s)
                kept.append(zsign*(z if word > 0 else -z))
            out[tuple(sorted(kept))] += w
        for d in both(s):
            add(out, self.slack(q, b | f, marks, f, j ^ self.odd(g, d)), Fraction(1, 1 << s.bit_count()))
        return out

    def sharp(self, g, u, m, a):
        assert a and not a & ~self.left
        if parity(m) < 0:
            return self.product(g, u, m, lambda v: self.ratios(g, v, a, a))
        i = a & -a
        j, b = a ^ i, u ^ i
        h = cut(g, b)
        e = parity(j)
        out = Counter()
        for d in _subsets(j):
            add(out, self.merged(g, u, m, i | d), 2 << d.bit_count())

        def first(v):
            return (self.ratios(g, v, j, j) - e*parity(j & v)*self.signed(h, v, m, j)
                    - (1-e)*int(not v))

        def second(v):
            result = 0
            for z in _subsets(v):
                if parity(z & j) > 0:
                    continue
                w = v ^ z
                weight = self.ratios(g, w, j, j)
                if parity(m & (z | i)) > 0:
                    weight += e*parity(j & w)*self.signed(h, w, m, j)
                result += 2*weight*self.ratios(g, z, self.odd(g, i))
            return result

        add(out, self.product(g, u, m, first, i))
        add(out, self.product(h, b, m, second))
        return out


class TwinCost(MarkedJoint):
    """Columns outside the two copies of the deleted replica at marked twins."""

    def __init__(self, g, left, contacts, marks):
        super().__init__(left)
        self.g = g
        self.a = 1 << len(g)
        self.b = self.a << 1
        self.i = self.b << 1
        self.u = self.a-1
        self.m = marks
        self.r = contacts
        self.cost = cache(self.cost)
        self.k = cache(self.k)
        self.twist = cache(self.twist)

    def ell(self, v):
        return self.ratios(self.g, v, self.r, self.r)*Fraction(1, 2) if v else 0

    def k(self, v):
        return self.ell(v) + sum(self.ratios(self.g, z, self.r)*self.ratios(self.g, v ^ z, self.r)
                                 for z in both(v) if parity(self.m & z) < 0
                                 and parity(self.m & (v ^ z)) < 0)

    def twist(self, v):
        """Prepare ell F - K_ab O, retaining the prescribed axes at both twins."""
        if not v & self.r:
            return Counter()
        g, m, r = cut(self.g, v), self.m & v, self.r & v
        out = Counter()
        add(out, self.sharp(g, v, m, r), Fraction(1, 2))
        terms = self.prepare(g, v, m)
        if parity(r) > 0:
            add(out, terms)
        add(out, transform(terms, lambda z: -(z | self.a | self.b) if parity(z & r) < 0 else z))
        return out

    def cost(self, v):
        out = self.twist(v).copy()
        add(out, self.product(self.g, v, self.m, lambda z: self.k(z)+int(not z)-self.ell(z)))
        return out

    def lift(self):
        """All columns carrying the root flip."""
        terms = self.prepare(self.g, self.u, self.m)
        out = append(transform(terms, lambda z: -(z | self.i) if parity(z & self.r) < 0 else z),
                     self.i | self.a | self.b)

        def pay(z):
            sign = parity((self.u ^ z) & self.r)
            return self.k(z) + Fraction(int(not z)-sign*self.signed(self.g, z, self.m, self.r), 2)

        add(out, append(self.product(self.g, self.u, self.m, pay), self.i))
        return out

    def excess(self, j, eps):
        """Shifted slack with the two smaller graph terms removed."""
        out = Counter()
        for z in both(self.u):
            v = self.u ^ z
            d = self.ratios(self.g, z, j, j)
            h = self.signed(self.g, z, self.m, j)
            assert 0 <= h <= d
            if d > h:
                add(out, self.cost(v), d-h)
                add(out, self.product(self.g, v, self.m,
                                      lambda w: (1-eps*parity(j & w))*self.ell(w)), d-h)
            if h:
                s = eps*parity(j & v)
                if s < 0:
                    add(out, self.twist(v), 2*h)

                def pay(w):
                    return (self.k(w)+int(not w)+s*self.ell(w))*(1-parity(j & (v ^ w)))

                add(out, self.product(self.g, v, self.m, pay), h)
        return out
