"""Exact product columns for signed joint parts and the sharp even-set inequality."""

from collections import Counter
from fractions import Fraction

from mixed_incidence import (Construction, ONE, add, adjacent, attach, both, cut, lift,
                             merge, parity)
from squarefree import _bits, _subsets


def split(terms, f):
    charged, rest = Counter(), Counter()
    for (p, q), w in terms.items():
        target = charged if any(abs(x) & f for x in p) else rest
        target[p, q] = w
    return charged, rest


class Joint(Construction):
    """The right colour may contain one site of degree above two."""

    def prepare(self, g, u, f=0):
        if not u:
            return Counter({ONE: 1})
        if not f:
            left = u & self.left
            if not left:
                out = Counter({ONE: 1})
                for i in _bits(u):
                    out = attach(out, 1, -i)
                return out
            f = left & -left
        l = u ^ f
        n = adjacent(g, f)
        if not n:
            return attach(self.prepare(cut(g, l), l), 0, -f)
        if n.bit_count() == 1:
            x = l ^ n
            r = adjacent(g, n) & x
            out = self.prepare(cut(g, l), l).copy()
            add(out, attach(self.product(cut(g, x), x, [(1, (r,), 0)]), 0, -f))
            return out
        _, i = self.shape(g, u, f)
        assert i
        a = adjacent(g, i) ^ f
        h = cut(g, u ^ i)
        out = Counter()
        add(out, self.prepare(h, u ^ i, f), 2 if a else 1)
        if not a:
            x = l ^ i
            add(out, attach(self.product(cut(g, x), x, [(1, (n ^ i,), 0)]), 1, -i))
            return out
        m, y, r = merge(g, a, f, i), u ^ a ^ i, adjacent(h, a)
        charged, rest = split(self.prepare(m, y, f), f)
        add(out, lift(charged, f, a, i, r))
        add(out, attach(rest, 1, i), Fraction(1, 2))
        extra = self.slack(m, y, f, r).copy()
        x = y ^ f
        add(extra, self.product(cut(g, x), x, [(2, (r, n ^ i), 0)]))
        add(out, attach(extra, 1, -i), Fraction(1, 2))
        return out

    def slack(self, g, u, f, t):
        """Columns of the shifted comparison with factor one."""
        n, l = adjacent(g, f), u ^ f
        assert not t & self.left
        if not n:
            return self.product(cut(g, l), l, [(1, (t, t), 0), (-1, (t, t), t)])
        if n.bit_count() == 1:
            t &= ~n
            x = l ^ n
            r = adjacent(g, n) & x
            out = Counter()
            for v in both(x):
                w = self.scalar(g, v, (t, t))
                if w:
                    add(out, self.prepare(cut(g, l ^ v), l ^ v), Fraction(w, 1 << v.bit_count()))
            add(out, self.product(cut(g, x), x, [(1, (r, t, t), 0), (-1, (r, t, t), t)]))
            return out
        _, i = self.shape(g, u, f)
        if not t & i:
            t ^= n
        j, d, a = t ^ i, t ^ n, adjacent(g, i) ^ f
        h = cut(g, u ^ i)
        out = Counter()
        add(out, self.slack(h, u ^ i, f, j), 2 if a else 1)
        if not a:
            x = l ^ i
            add(out, attach(self.product(cut(g, x), x, [(1, (j, d), 0)]), 1, -i))
            return out
        r = adjacent(h, a)
        m, y = merge(g, a, f, i), u ^ a ^ i
        add(out, attach(self.slack(m, y, f, j ^ r), 1, i), Fraction(1, 2))
        add(out, attach(self.slack(m, y, f, j), 1, -i), Fraction(1, 2))
        x = y ^ f
        extra = self.product(cut(g, x), x, [(2, (j, d, r), 0), (-1, (j, d ^ r), 0)])
        add(out, attach(extra, 1, -i))
        return out

    def joint(self, g, u, s):
        """Multiply the contribution with s together by -(-1)^|s|."""
        assert s and not s & ~self.left
        f = s & -s
        v = (u ^ s) | f
        n = self.odd(g, s)
        m = tuple(n if 1 << j == f else row ^ f if n & (1 << j) else row
                  for j, row in enumerate(cut(g, u ^ s)))
        out = Counter()
        charged, _ = split(self.prepare(m, v, f), f)
        for (p, q), w in charged.items():
            def replace(x):
                if not abs(x) & f:
                    return x
                return (1 if x > 0 else -1)*(abs(x) ^ f ^ s)

            right = tuple(y for y in q if not self.odd(g, abs(y)) & s)
            out[tuple(sorted(map(replace, p))), right] += w
        for d in both(s):
            add(out, self.slack(m, v, f, self.odd(g, d)), Fraction(1, 1 << s.bit_count()))
        return out

    def sharp(self, g, u, a):
        """Columns of [u](sinh(2l_a)-2)F, for a nonempty even left set."""
        assert a and not a & ~self.left and parity(a) == 1
        i = a & -a
        j, b = a ^ i, u ^ i
        out = Counter()
        for d in _subsets(j):
            add(out, self.joint(g, u, i | d), 1 << d.bit_count())
        n = adjacent(g, i)
        for v in _subsets(b):
            if parity(v & j) == 1:
                w = self.scalar(g, v, (j, j))
                if w:
                    add(out, self.prepare(cut(g, u ^ v), u ^ v), Fraction(w, 1 << v.bit_count()))
                continue
            z = self.scalar(g, v, (j, j))
            for k in _subsets(b ^ v):
                if parity(k & j) == -1:
                    w = 2*z*self.ratio(g, k, n)
                    if w:
                        add(out, self.prepare(cut(g, b ^ v ^ k), b ^ v ^ k),
                            Fraction(w, 1 << (v | k).bit_count()))
        return out
