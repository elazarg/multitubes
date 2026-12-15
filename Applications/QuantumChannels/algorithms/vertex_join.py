"""Pauli comparisons under vertex identification, including projected columns."""

from collections import Counter
from functools import cache

from common_roots import component, correction, cycle_blocks, group_signed, tensor
from mixed_incidence import add, adjacent, both, cut, parity
from parity_cost import group, shift
from replica_merge import Replicas, passive
from squarefree import _bits, _subsets


def project(terms, d):
    out = Counter()
    for p, w in terms.items():
        out[tuple(z for z in p if not abs(z) & d)] += w
    return out


def join(a, b, v):
    out = Counter()
    for p, wp in a.items():
        for q, wq in b.items():
            words = []
            for x in (0,)+p:
                for y in (0,)+q:
                    if (abs(x) ^ abs(y)) & v or not x and not y:
                        continue
                    z = abs(x) | abs(y)
                    words.append(-z if (x < 0) ^ (y < 0) else z)
            out[tuple(sorted(words))] += wp*wq
    return out


def side_marks(m, side, v):
    part = m & (side ^ v)
    return part | (v if parity(part) < 0 else 0)


def ring(g, u, m, left):
    out = Counter()
    for blocks in cycle_blocks(g, u, m):
        for bits in range(1, (1 << len(blocks))-1):
            sinks = [s for i, s in enumerate(blocks)
                     if bits >> ((i-1) % len(blocks)) & 1 and not bits >> i & 1]
            out[group(sinks)] += 1
    if not m:
        masks = [left & u, u & ~left]
        out[group_signed([-parity(a)*a for a in masks])] += 1
        for a in masks:
            for s in _subsets(a):
                out[group(_bits(s))] += parity(s)
        assert min(out.values()) >= 0
    return +out


def one_edge(u, m):
    if not u:
        return Counter({(): 1})
    if m or not u & (u-1):
        return Counter({(u,): 1})
    return Counter({(x,): 1 for x in _bits(u)})


class Joins(Replicas):
    """With common=False rebuild each unused diagonal for the specified root."""

    def __init__(self, g, left, common):
        super().__init__(left)
        self.g = g
        self.common = common
        for name in ('build', 'split', 'weight', 'pay', 'excess', 'compare', 'scalar_pay'):
            setattr(self, name, cache(getattr(self, name)))

    def split(self, u):
        if not u or not u & (u-1):
            return None
        a = component(cut(self.g, u), u)
        if a != u:
            return a, u ^ a, 0
        for v in _bits(u):
            a = component(cut(self.g, u ^ v), u ^ v)
            if a != u ^ v:
                return a | v, u ^ a, v
        return None

    def build(self, u, m, x=0):
        """x=0 asks for a preparation alone."""
        if parity(m) < 0:
            return Counter()
        parts = self.split(u)
        if not parts:
            if u.bit_count() <= 2:
                return one_edge(u, m)
            g = cut(self.g, u)
            assert all(adjacent(g, v).bit_count() == 2 for v in _bits(u))
            return ring(g, u, m, self.left)
        a, b, v = parts
        if not v:
            return tensor(self.build(a, m & a, x & a), self.build(b, m & b, x & b))
        if x and not x & a:
            a, b = b, a
        ma, mb = side_marks(m, a, v), side_marks(m, b, v)
        first = self.build(a, ma, x)
        second = self.build(b, mb, v if x else 0)
        if self.common or not x or x == v:
            return join(first, second, v)
        rest = passive(second, v)
        out = join(first, second-rest, v)
        diag = Counter()
        for z in both(a ^ v):
            y = a ^ v ^ z
            w = self.ratios(self.g, z, adjacent(self.g, v))
            if w and parity(y & ma) > 0:
                add(diag, self.build(y, ma & y, x & y), w)
        add(out, tensor(diag, rest))
        return out

    def weight(self, z, m, d):
        """Coefficient of H_(G-D)/H_G at z."""
        return sum(self.den(self.g, y, m)*self.reciprocal(self.g, z ^ y, m)
                   for y in both(z & ~d))

    def scalar_pay(self, z, m, d, masks, fixed, mode):
        """Convolve the scalar masks outside D and fixed, with the indicated diagonal."""
        n = adjacent(self.g, fixed) if fixed else 0
        if mode == 'delta':
            return self.weight(z | fixed, m, d)
        if mode == 'complement':
            return sum(self.weight(z ^ y, m, d)*self.ratios(self.g, y, n)
                       for y in both(z & ~d) if parity((y | fixed) & m) < 0)
        if mode == 'derivative':
            return sum(self.weight(z ^ y, m, d)*self.ratios(self.g, y | fixed, *masks)
                       for y in both(z & ~d))
        return self.weight(z, m, d)

    def pay(self, u, m, d, masks, fixed=0, mode='full'):
        """Return the projected replica with scalar multiplier and optional endpoint held out."""
        out = Counter()
        for z in both(u & ~fixed):
            val = self.ratios(self.g, z, *masks)
            if not val or z & d or (mode == 'derivative' and z):
                continue
            for y in both(u & ~(z | (0 if mode == 'full' else fixed))):
                if d & ~y:
                    continue
                w = val*self.scalar_pay(y, m, d, masks, fixed, mode)
                assert w >= 0
                if not w:
                    continue
                b = u ^ z ^ y
                if mode in ('derivative', 'delta', 'complement'):
                    b ^= fixed
                add(out, self.build(b, m & b), w)
        return out

    def compare(self, u, m, d, t):
        """Sign bound on a projected replica."""
        out = Counter()
        for a in both(u):
            if d & ~a:
                continue
            w = self.weight(a, m, d)
            if not w:
                continue
            b = u ^ a
            for z in both(b):
                k = (self.ratios(self.g, z, t, t)
                     - parity(t & (b ^ z))*self.signed(self.g, z, m, t))
                if k:
                    add(out, self.build(b ^ z, (b ^ z) & m), k*w)
        return out

    def ring_slack(self, u, m, x, t, d):
        l = u ^ x
        n = adjacent(self.g, x) & l
        costs, out = Counter(), Counter()
        g = cut(self.g, u)
        for blocks in cycle_blocks(g, u, m):
            a = next(s for s in blocks if s & x)
            if a & d:
                continue
            v = u ^ a
            avoid = d | sum(y for y in _bits(v) if adjacent(g, y) & a)
            add(out, self.compare(v, m, avoid, t))
            for w in both(v):
                if avoid & ~w:
                    continue
                for y in both(v ^ w):
                    costs[(a ^ x) | w | y] += self.weight(w, m, avoid)*self.ratios(g, y, t, t)

        rest = Counter()
        for z in both(l):
            if d & ~z:
                continue
            price = sum(self.weight(z ^ w, m, d)*self.ratios(g, w, t, t ^ n)
                        for w in both(z & ~d))
            if not d and not m and z == l:
                price += parity(t)
            price -= costs[z]
            assert price >= 0, (g, m, x, t, d, z, price)
            if price:
                add(rest, self.build(l ^ z, (l ^ z) & m), price)
        if not m:
            p = l & (self.left if self.left & x else ~self.left)
            q = l ^ p
            if not d:
                replace_sinks(rest, p, parity(p & t))
                replace_sinks(rest, q, parity(q & t))
            elif not d & p:
                assert d.bit_count() == 1 and not t & p
                replace_sinks(rest, p, 1)
        add(out, rest)
        return out

    def excess(self, u, m, x, t, d=0):
        """Slack after projecting out d before charging x."""
        assert not d & (x | t) and not t & x and parity(m) > 0
        assert self.common or not d
        parts = self.split(u)
        l = u ^ x
        n = adjacent(self.g, x) & l
        if not parts:
            if u.bit_count() > 2:
                return self.ring_slack(u, m, x, t, d)
            out = self.pay(l, m, d, (t, t ^ n)).copy()
            for p, w in self.build(u, m).items():
                if any(abs(z) & x and not abs(z) & d for z in p):
                    out[()] -= w
            assert min(out.values(), default=0) >= 0
            return +out
        a, b, v = parts
        if not x & a:
            a, b = b, a
        da, db = d & a, d & b
        ta, tb = t & a, t & (b ^ v)
        if not v and parity(a & m) < 0:
            return self.pay(l, m, d, (t, t ^ n))
        ma, mb = side_marks(m, a, v), side_marks(m, b, v)
        first = self.excess(a, ma, x, ta, da)
        second = shift(project(self.build(b, mb, v), db), tb)
        aa, bb = a ^ x, b ^ v
        ra = (ta, ta ^ (n & a))
        rb = (tb, tb)
        if not v:
            out = tensor(first, second)
            add(out, tensor(self.pay(aa, ma, da, ra), self.compare(b, mb, db, tb)))
            return out
        if v == x:
            left = self.pay(aa, ma, da, ra)
            cost = project(second-passive(second, v), v)
            out = tensor(first, cost)
            add(out, tensor(left, self.excess(b, mb, v, tb, db)))
            return out
        if v & d:
            out = tensor(first, second)
            add(out, tensor(self.pay(aa, ma, da, ra), self.compare(b, mb, db, tb)))
            add(out, tensor(self.pay(aa, ma ^ v, da, ra), self.pay(b, mb ^ v, db, rb)))
            return out

        inactive = passive(second, v)
        out = join(first, second-inactive, v)
        if self.common:
            small = self.excess(a, ma, x, ta & ~v, da | v)
        else:
            small = Counter()
            for z in both(aa ^ v):
                w = self.ratios(self.g, z, adjacent(self.g, v))
                y = (a ^ v) ^ z
                if w and parity(y & ma) > 0:
                    add(small, self.excess(y, y & ma, x, t & y), w)
        add(out, tensor(small, inactive))
        extra = self.pay(aa, ma, da, ra, v, 'derivative')
        add(out, tensor(extra, self.excess(b, mb, v, tb, db)))
        bare = self.pay(aa, ma, da, ra, v, 'bare')
        add(out, join(bare, self.compare(b, mb, db, tb), v))
        delta = self.pay(aa, ma, da, ra, v, 'delta')
        add(out, tensor(delta, self.compare(b, mb, db | v, tb)))
        comp = self.pay(aa, ma, da, ra, v, 'complement')
        add(out, tensor(comp, self.pay(b, mb, db, rb, v, 'derivative')))
        add(out, join(self.pay(aa, ma ^ v, da, ra, v), self.pay(b, mb ^ v, db, rb, v), v))
        return out


def replace_sinks(terms, mask, sign):
    for x in _bits(mask):
        terms[(x,)] -= 1
        assert terms[(x,)] >= 0
        if not terms[(x,)]:
            del terms[(x,)]
    add(terms, correction(mask))
    if sign < 0:
        terms[(-parity(mask)*mask,)] += 2
