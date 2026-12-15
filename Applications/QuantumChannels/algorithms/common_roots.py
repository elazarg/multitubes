"""A common replica preparation on graphs with vertex-disjoint cycles, with every shifted root slack."""

from collections import Counter
from fractions import Fraction
from functools import cache

from mixed_incidence import add, adjacent, both, cut, parity
from parity_cost import group, shift
from replica_merge import Replicas, passive
from squarefree import _bits


def component(g, u):
    seen = todo = u & -u
    while todo:
        v = todo & -todo
        fresh = adjacent(g, v) & u & ~seen
        todo = (todo ^ v) | fresh
        seen |= fresh
    return seen


def tensor(a, b):
    out = Counter()
    for p, wp in a.items():
        for q, wq in b.items():
            rest = (*p, *q)
            joint = [((abs(x) | abs(y)) if x*y > 0 else -(abs(x) | abs(y))) for x in p for y in q]
            out[tuple(sorted((*rest, *joint)))] += wp*wq
    return out


def cycle_blocks(g, u, m):
    """The two possible cyclic edge patterns, excluding improper components."""
    start = u & -u
    prev = adjacent(g, start) & -adjacent(g, start)
    path = [start]
    while True:
        nxt = adjacent(g, path[-1]) ^ prev
        if nxt == start:
            break
        prev = path[-1]
        path.append(nxt)
    for state in (0, 1):
        gaps = []
        for i, bit in enumerate(path):
            state ^= int(bool(bit & m))
            if not state:
                gaps.append(i)
        if len(gaps) >= 2:
            yield tuple(sum((path+path)[a+1:b+1])
                        for a, b in zip(gaps, gaps[1:]+[gaps[0]+len(path)]))


def diagonal(mask, value):
    """Character expansion of a nonnegative function of the W signs."""
    out = Counter()
    for z in both(mask):
        w = Fraction(value(z), 1 << mask.bit_count())
        assert w >= 0
        if w:
            p = tuple(sorted(parity(x)*parity(z & x)*x for x in both(mask) if x))
            out[p] += w
    return out


def correction(mask):
    return diagonal(mask, lambda z: 2*z.bit_count()-1+parity(z))


def cycle(g, u, m, left):
    out = Counter()
    for blocks in cycle_blocks(g, u, m):
        for bits in range(1, (1 << len(blocks))-1):
            sinks = [s for i, s in enumerate(blocks)
                     if bits >> ((i-1) % len(blocks)) & 1 and not bits >> i & 1]
            out[group(sinks)] += 1
    if not m:
        for i in _bits(u):
            out[(i,)] -= 1
            if not out[(i,)]:
                del out[(i,)]
        masks = [left & u, u & ~left]
        out[group_signed([-parity(a)*a for a in masks])] += 1
        for a in masks:
            add(out, correction(a))
    return out


def group_signed(pair):
    a, b = pair
    return tuple(sorted((a, b, (abs(a) | abs(b))*(1 if a*b > 0 else -1))))


def bridge(g, u):
    for x in _bits(u):
        for y in _bits(adjacent(g, x)):
            if x > y:
                continue
            h = tuple(row ^ (y if i == x else x if i == y else 0)
                      for i, row in ((1 << j, row) for j, row in enumerate(g)))
            a = component(h, u)
            if a != u:
                return (a, x, y) if x & a else (a, y, x)
    return None


def synced(a, b, uv):
    out = Counter()
    for p, w in tensor(a, b).items():
        out[tuple(x for x in p if parity(abs(x) & uv) > 0)] += w
    return out


class Common(Replicas):
    """The choice of root affects only the proof of the bound."""

    def __init__(self, left):
        super().__init__(left)
        self.ring_slack = cache(self.ring_slack)

    def prepare(self, g, u, m, f=0):
        assert not m & ~u
        if parity(m) < 0:
            return Counter()
        if not u:
            return Counter({(): 1})
        a = component(g, u)
        if a != u:
            b = a ^ u
            return tensor(self.prepare(cut(g, a), a, m & a), self.prepare(cut(g, b), b, m & b))
        if not u & (u-1):
            return Counter({(u,): 1})
        data = bridge(g, u)
        if data is None:
            assert all(adjacent(g, x).bit_count() == 2 for x in _bits(u))
            return cycle(g, u, m, self.left)
        a, i, v = data
        b = u ^ a
        ga, gb = cut(g, a), cut(g, b)
        if parity(a & m) < 0:
            return synced(self.prepare(ga, a, (m & a) ^ i),
                          self.prepare(gb, b, (m & b) ^ v), i | v)

        def diag(h, mask, site):
            return self.product(h, mask ^ site, m, lambda z: self.ratios(h, z, adjacent(h, site)))

        out = tensor(self.prepare(ga, a, m & a), diag(gb, b, v))
        add(out, tensor(diag(ga, a, i), self.prepare(gb, b, m & b)))
        return out

    def signs(self, g, u, m, j):
        return self.product(g, u, m, lambda z: self.ratios(g, z, j, j)
                            - parity(j & (u ^ z))*self.signed(g, z, m, j))

    def ring_slack(self, g, u, m, f, j):
        l = u ^ f
        n = adjacent(g, f)
        costs = Counter()
        out = Counter()
        for blocks in cycle_blocks(g, u, m):
            a = next(s for s in blocks if s & f)
            v = u ^ a
            d = sum(y for y in _bits(v) if not adjacent(g, y) & a)
            for z in both(d):
                x = v ^ z
                w = sum(self.den(g, t, m)*self.reciprocal(g, x ^ t, m) for t in both(x & d))
                if not w:
                    continue
                add(out, self.signs(g, z, m, j), w)
                for y in both(z):
                    costs[l ^ z ^ y] += w*self.ratios(g, y, j, j)

        def pay(z):
            value = self.ratios(g, z, j, j ^ n)-costs[z]
            if z == l and not m:
                value += parity(j)
            return value

        rest = self.product(g, l, m, pay)
        if not m:
            for x in _bits(l):
                rest[(x,)] -= 1
                assert rest[(x,)] >= 0
                if not rest[(x,)]:
                    del rest[(x,)]
            right = (u & ~self.left) if f & self.left else (u & self.left)
            add(rest, correction(right))
            if parity(j) < 0:
                rest[(-parity(right)*right,)] += 2
        add(out, rest)
        return out

    def slack(self, g, u, m, f, t):
        assert parity(m) > 0 and not m & ~u and not t & f
        l = u ^ f
        n = adjacent(g, f)
        if not n:
            return self.signs(g, l, m, t)
        a = component(g, u)
        if a != u:
            if not a & f:
                a ^= u
            b = u ^ a
            ga, gb = cut(g, a), cut(g, b)
            if parity(a & m) < 0:
                return self.product(g, l, m, lambda z: self.ratios(g, z, t, t ^ n))
            rhs = self.product(g, a ^ f, m, lambda z: self.ratios(g, z, t, t ^ n))
            out = tensor(rhs, self.signs(gb, b, b & m, b & t))
            add(out, tensor(self.slack(ga, a, a & m, f, a & t),
                            shift(self.prepare(gb, b, b & m), t)))
            return out
        data = bridge(g, u)
        if data is None:
            return self.ring_slack(g, u, m, f, t)
        a, i, v = data
        if not a & f:
            a, i, v = u ^ a, v, i
        b = u ^ a
        ga, gb = cut(g, a), cut(g, b)
        aa, bb = a & ~(i | f), b ^ v
        ma, mb, ja, jb = m & a, m & b, t & a, t & b
        off = parity(ma) < 0
        olda, oldb = ma ^ (i if off else 0), mb ^ (v if off else 0)
        r, s = adjacent(ga, i), adjacent(gb, v)

        def x(z):
            return self.ratios(ga, z, ja, ja ^ (n & a))

        def y(z):
            return self.ratios(gb, z, jb, jb)

        def pay(h, mask, marked, site, ratio, side):
            def scalar(z):
                return sum(ratio(z ^ w)*self.ratios(h, w, adjacent(h, site))
                           for w in both(z) if parity(marked & (w | site)) == side)
            return self.product(h, mask, marked, scalar)

        def diagdiff():
            out = Counter()
            for z in both(bb):
                if parity(oldb & (z | v)) > 0 and self.ratios(gb, z, s):
                    add(out, self.signs(gb, bb ^ z, mb, jb), self.ratios(gb, z, s))
            return out

        first = self.slack(ga, a, olda, f, ja)
        second = shift(self.prepare(gb, b, oldb), jb)
        bar = self.product(gb, bb, mb, lambda z: self.ratios(gb, z, s))
        bar = shift(bar, jb)
        ub = self.product(gb, b, mb, y, v)
        if off:
            full = self.prepare(ga, a, olda)
            active = full-passive(full, f)
            lost = passive(synced(shift(active, t), second, i | v), f)
        if i == f:
            rhs = self.product(ga, aa, ma, x)
            out = tensor(first, bar)
            if off:
                add(out, lost)
            add(out, tensor(rhs, diagdiff()))
            add(out, tensor(rhs, pay(gb, bb, oldb, v, y, -1)))
            add(out, tensor(rhs, ub))
            return out

        ua = self.product(ga, aa | i, ma, x, i)
        up = self.product(ga, aa | i, ma ^ i, x, i)
        vp = self.product(gb, b, mb ^ v, y, v)
        p = pay(ga, aa, ma, i, x, 1)
        q = pay(gb, bb, mb, v, y, 1)
        pp = pay(ga, aa, ma, i, x, -1)
        qp = pay(gb, bb, mb, v, y, -1)
        wa = self.product(ga, aa, ma, lambda z: x(z | i))
        wb = self.product(gb, bb, mb, lambda z: y(z | v))
        if off:
            out = synced(first, second, i | v)
            add(out, lost)
            add(out, synced(up, self.signs(gb, b, oldb, jb), i | v))
            add(out, tensor(wa, diagdiff()))
            add(out, tensor(ua, q+wb))
            add(out, tensor(p+wa, ub))
            add(out, tensor(wa, q))
            add(out, tensor(p, wb))
        else:
            out = tensor(first, bar)
            add(out, tensor(ua+wa, diagdiff()))
            other = self.product(ga, a ^ i, ma, lambda z: self.ratios(ga, z, r), f, f, ja)
            add(out, tensor(other, second))
            add(out, tensor(p, self.signs(gb, b, oldb, jb)))
            add(out, synced(up, vp, i | v))
            add(out, tensor(ua, wb))
            add(out, tensor(wa, ub))
            add(out, tensor(wa, qp))
            add(out, tensor(pp, wb))
        return out

    def parity_slack(self, g, u, m, r, j, merged):
        """Transfer the singleton comparisons using independent merged preparations."""
        out = Counter()
        for x in _bits(r):
            add(out, self.slack(g, u, m, x, j))
        for p, w in shift(self.prepare(g, u, m), j).items():
            active = sum(any(abs(z) & x for z in p) for x in _bits(r))
            active -= int(any(parity(abs(z) & r) < 0 for z in p))
            if active:
                out[p] += w*active
        for s in both(r):
            if s.bit_count() >= 2:
                add(out, merged.merged(g, u, m, s, j), 1 << (s.bit_count()-1))
        return out
