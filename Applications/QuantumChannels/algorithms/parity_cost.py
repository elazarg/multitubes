"""Parity charges on forests and the unmarked twin reduction."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations

from mixed_incidence import add, adjacent, both, cut, extend, parity
from replica_merge import Replicas, append, transform
from squarefree import _bits, _subsets


def trees(g, u, m):
    """Recover the unique internal edges from the mark boundary."""
    edges = [(x, y) for x in _bits(u) for y in _bits(adjacent(g, x) & u) if x < y]
    parts = {x: x for x in _bits(u)}
    seen = u
    while seen:
        v = next(x for x in _bits(seen) if (adjacent(g, x) & seen).bit_count() <= 1)
        seen ^= v
        if v & m:
            y = adjacent(g, v) & seen
            if not y:
                return (), ()
            m ^= y
            for x in _bits(parts[v] | parts[y]):
                parts[x] = parts[v] | parts[y]
    links = [(parts[x], parts[y]) for x, y in edges if parts[x] != parts[y]]
    return tuple(sorted(set(parts.values()))), tuple(links)


def orientations(parts, links):
    for mask in range(1 << len(links)):
        sinks = set(parts)
        for i, pair in enumerate(links):
            sinks.discard(pair[(mask >> i) & 1])
        yield tuple(sorted(sinks))


def group(basis):
    p = ()
    for v in basis:
        p = extend(p, v)
    return p


def even(terms, r):
    out = Counter()
    for p, w in terms.items():
        out[tuple(x for x in p if parity(abs(x) & r) > 0)] += w
    return out


def shift(terms, j):
    return transform(terms, lambda x: parity(x & j)*x)


def subsets(seq):
    for k in range(1, len(seq)+1):
        yield from combinations(seq, k)


class Forest(Replicas):
    """One forest preparation at every contact set and every shift."""

    def __init__(self, g, left, m):
        super().__init__(left)
        self.g, self.m = g, m
        self.u = (1 << len(g))-1
        self.parts, self.links = trees(g, self.u, m)
        self.n = cache(self.n)

    def n(self, a):
        return sum(v for v in _bits(self.u ^ a) if adjacent(self.g, v) & a)

    def prepare(self, g, u, m, f=0):
        parts, links = trees(g, u, m)
        if u and not parts:
            return Counter()
        return Counter(group(sinks) for sinks in orientations(parts, links))

    def pay(self, d, j, v):
        return sum(self.ratios(self.g, v, j ^ self.odd(self.g, e),
                               j ^ self.odd(self.g, d ^ e)) for e in both(d))/(1 << d.bit_count())

    def allowance(self, d, j, used):
        """Subtract the scalar paying for all requested sinks."""
        residual = self.u ^ used
        boundary = self.n(used)
        h = cut(self.g, residual)

        @cache
        def weight(v):
            return sum(self.den(h, w, self.m)*self.reciprocal(h, v ^ w, self.m)
                       for w in both(v & ~boundary))

        def extra(v):
            total = self.pay(d, j, v)
            if (used ^ d | boundary) & ~v:
                return total
            y = v & residual
            return total-sum(weight(y ^ z)*self.ratios(h, z, j, j)
                             for z in both(y & ~boundary))

        out = self.product(self.g, self.u ^ d, self.m, extra)
        for v in both(residual & ~boundary):
            w = weight(v | boundary)
            if not w:
                continue
            x = residual ^ v ^ boundary

            def signs(z):
                return self.ratios(h, z, j, j)-parity((x ^ z) & j)*self.signed(h, z, self.m, j)

            add(out, self.product(h, x, self.m, signs), w)
        return out

    def excess(self, r, j):
        """Construct (r_{J+R}^2-r_J^2) F/2 minus the shifted active diagonal."""
        chosen = {s: (s & r) & -(s & r) for s in self.parts if parity(s & r) < 0}
        use = {sum(chosen[s] for s in p): sum(p) for p in subsets(tuple(chosen))
               if all(not self.n(s) & sum(p) for s in p)}
        out = Counter()
        for d in _subsets(r):
            if d in use:
                terms = self.allowance(d, j, use[d])
            else:
                terms = self.product(self.g, self.u ^ d, self.m, lambda z: self.pay(d, j, z))
            add(out, terms, 1 << (d.bit_count()-1))
        saved, out = out, Counter()
        for sinks in orientations(self.parts, self.links):
            odd = tuple(s for s in sinks if s in chosen)
            for p in subsets(odd):
                rest = group(s for s in sinks if s not in p)
                if p != odd:
                    out[rest] += 1 << (len(p)-1)
                    continue
                # Nontrivial characters of the even subspace on the odd sinks.
                for mask in range(1, 1 << (len(p)-1)):
                    q = rest
                    for k, s in enumerate(p[1:]):
                        q = extend(q, -(s | p[0]) if mask >> k & 1 else s | p[0])
                    out[q] += 1
        add(saved, shift(out, j))
        return saved


class Unmarked(Forest):
    """The part of the twin construction outside two copies of the deletion."""

    def __init__(self, g, left, m, r):
        super().__init__(g, left, m)
        self.r = r
        self.w = 3 << len(g)
        self.i = 4 << len(g)
        self.d = cache(self.d)

    def ell(self, v):
        return self.ratios(self.g, v, self.r, self.r)/2 if v else 0

    def square(self, z):
        r = self.r
        return sum(self.ratios(self.g, y, r)*self.ratios(self.g, z ^ y, r)
                   for y in both(z) if parity(y & self.m) > 0 and parity((z ^ y) & self.m) > 0)

    def d(self, v, full=True):
        """D = k F + O on the indicated support."""
        r = self.r

        def scalar(z):
            value = self.square(z) if full else 0
            return value+(self.ratios(self.g, z, r, r)
                          - parity((v ^ z) & r)*self.signed(self.g, z, self.m, r))/2

        return self.product(self.g, v, self.m, scalar)

    def lift(self):
        terms = self.prepare(self.g, self.u, self.m)
        out = append(transform(terms, lambda x: -(x | self.i) if parity(x & self.r) < 0 else x),
                     -self.w)
        add(out, append(self.d(self.u), self.i))
        return out

    def difference(self, j, eps):
        r, u, g, m = self.r, self.u, self.g, self.m
        terms = self.prepare(g, u, m)
        passive = Counter({p: w for p, w in terms.items() if all(parity(x & r) > 0 for x in p)})
        out, extra = Counter(), Counter()
        for z in both(u):
            v = u ^ z
            x = self.ratios(g, z, j, j)
            delta = x-parity(v & j)*self.signed(g, z, m, j)
            assert delta >= 0
            if delta:
                add(out, self.d(v, False), delta)
            weight = x if eps < 0 else delta
            if weight:
                add(extra, even(self.prepare(cut(g, v), v, v & m), r), weight)

            def scalar(y):
                fee = self.square(y)+(1-parity(j & y))*self.ell(y)
                return fee*(x-parity((v ^ y) & j)*self.signed(g, z, m, j))

            add(out, self.product(g, v, m, scalar))
        if eps > 0:
            add(extra, shift(passive, j))
        else:
            add(extra, shift(even(terms-passive, r), j))
            add(out, self.excess(r, j), 2)
        add(out, append(extra, -self.w))
        return out
