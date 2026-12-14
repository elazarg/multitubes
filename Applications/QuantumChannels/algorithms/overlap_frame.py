"""Product columns for the left squarefree quotient at fixed right coherences.

Right masks in the interface start at bit zero, just like left masks.
Internally a stabilizer index has its right bits above all its left bits.
Each column is a sum of products of (I + sign * K_mask). The implementation
is exhaustive on the left, including the choice of split, for small examples.
"""

from fractions import Fraction
from math import prod

from colour_overlap import Overlap, bits


def subsets(mask):
    part = mask
    while True:
        yield part
        if not part:
            return
        part = (part - 1) & mask


def sign(mask):
    return (-1) ** mask.bit_count()


def expand(column):
    """Multiply out stabilizer indices, merging the terms of a sum."""
    out = {}
    for block in column:
        terms = {0: 1}
        for mask, s in block:
            assert mask and s in (-1, 1) and mask not in terms
            terms.update({a ^ mask: s*v for a, v in terms.items()})
        for mask, v in terms.items():
            out[mask] = out.get(mask, 0) + v
    return {mask: v for mask, v in out.items() if v}


def reciprocal(poly):
    out = [1]
    for a in range(1, len(poly)):
        out.append(-sum(poly[b]*out[a ^ b] for b in subsets(a) if b))
    return out


class Frame:
    def __init__(self, size, right):
        self.m = size
        self.L = (1 << size) - 1
        self.R = (1 << len(right)) - 1
        self.d = {1 << j: d for j, d in enumerate(right)}
        self.graph = Overlap(size, [(d, 0) for d in right])
        self.N = [sum(j for j, d in self.d.items() if d & a) for a in range(self.L+1)]
        self.odd = [sum(j for j, d in self.d.items() if sign(d & a) < 0)
                    for a in range(self.L+1)]
        self.M = [0]
        for d in right:
            self.M.extend([v ^ d for v in self.M])
        self.bases = [self._basis(a) for a in range(self.L+1)]

    def h(self, a, j):
        return sign(a)*sign(j & ~self.odd[a])

    def _basis(self, a, allowed=-1):
        # Every syndrome has a representative on the same fixed pivot columns.
        reps = {0: 0}
        for j in bits((self.N[a] ^ self.odd[a]) & allowed):
            d = self.d[j] & a
            if d not in reps:
                reps.update({k ^ d: v | j for k, v in reps.items()})
        return reps

    def _split(self, a, j, target, basis):
        odd = target & self.odd[a]
        even = self.N[a] ^ self.odd[a]
        for b in subsets(a):
            if not b or a == b or self.odd[b] & target & even:
                continue
            # Off the pivots copy j on sites touching only the first side.
            x = (odd & self.odd[b]) | (j & even & ~self.N[a ^ b])
            x |= (target ^ j) & even & ~self.N[b]
            rhs = (b & self.M[target]) ^ (a & self.M[x])
            if rhs in basis:
                x ^= basis[rhs]
                return ((b | x << self.m, -self.h(b, x)),
                        ((a ^ b) | (x ^ target) << self.m, -self.h(a ^ b, x ^ target)))

    def _connected(self, a, j, allowed=-1):
        s = a | j << self.m
        if self.h(a, j) < 0:
            return [((s, 1),)]
        basis = self.bases[a] if allowed == -1 else self._basis(a, allowed)
        direct = self._split(a, j, j, basis)
        if direct:
            return [direct]
        # A shortest representative among a basis and single exchanges suffices.
        even = self.N[a] ^ self.odd[a]
        r = basis[self.M[j & even] & a]
        for k in bits(even & (allowed | j)):
            alt = k ^ basis[self.M[(j & even) ^ k] & a]
            if alt.bit_count() < r.bit_count():
                r = alt
        target = (j & self.odd[a]) | r
        pair = self._split(a, j, target, basis)
        assert pair and target != j
        diff = j ^ target
        return [((s, 1), (diff << self.m, -sign(diff))), pair]

    def column(self, a, j, allowed=-1):
        assert j & ~self.N[a] == 0
        blocks = [()]
        for c in self.graph.parts[a]:
            factor = self._connected(c, j & self.N[c], allowed)
            blocks = [p + q for p in blocks for q in factor]
        return blocks

    def choices(self, a, j, t):
        """Yield (probability, pivot mask) for the averaged columns.

        Group by incidence restricted to a. Each group meets just one
        component of a. Choose a basis of the available even types first.
        """
        groups = {}
        for k in bits(self.N[a] ^ self.odd[a]):
            d = self.d[k] & a
            groups[d] = groups.get(d, 0) | k
        span = {0}
        states = [(Fraction(1), 0)]
        for d, g in groups.items():
            if d in span:
                continue
            w = sum(t[k] for k in bits(g))
            n = (j & g).bit_count()
            if not n and w < 1:
                continue
            span |= {v ^ d for v in span}
            # When the representative is selected it still has to be
            # the pivot. Record the pivots separately from the allowed set.
            if n >= w:
                picks = [(Fraction(1, n), k) for k in bits(g & j)]
            else:
                picks = [(t[k]/w, k) for k in bits(g)]
            states = [(p*v, mask | k) for p, mask in states for v, k in picks]
        return states

    def mixture(self, a, j, t, averaged):
        if not averaged:
            yield Fraction(1), self.column(a, j)
            return
        for weight, pivots in self.choices(a, j, t):
            yield weight, self.column(a, j, pivots)

    def coefficients(self, right, *, averaged=True):
        """Normalized coordinates of C_L. Keys are (left, inside, exterior plus mask).

        Use q=0 limits for unit coherences. A negative entry means only that
        this particular choice of columns fails. See overlap-frame.md for
        conversion from normalized coordinates to actual multipliers.
        """
        if len(right) != len(self.d) or not all(0 < t <= 1 for t in right):
            raise ValueError("Expected one coherence in (0,1] per right site")
        t = {k: Fraction(v) for k, v in zip(self.d, right, strict=True)}
        q = {k: (1-v)/(1+v) for k, v in t.items()}
        p = [sign(a)*prod(q[k]**(2*((a & d).bit_count()//2))
                          for k, d in self.d.items()) for a in range(self.L+1)]
        inv = reciprocal(p)
        c = {(a, j, x): inv[self.L ^ a] for a in range(self.L+1)
             for j in subsets(self.N[a]) for x in subsets(self.R ^ self.N[a])}
        for a in range(self.L, 0, -1):
            for j in subsets(self.N[a]):
                terms = {}
                for weight, column in self.mixture(a, j, t, averaged):
                    for mask, value in expand(column).items():
                        terms[mask] = terms.get(mask, 0) + weight*value
                assert terms.pop(a | j << self.m) == 1
                for mask, u in terms.items():
                    b, d = mask & self.L, mask >> self.m
                    assert b != a and not b & ~a and not d & ~self.N[a]
                    inside = self.N[b]
                    lost = self.N[a] ^ inside
                    h = d & inside
                    f = u * prod(t[k] for k in bits(j)) / prod(
                        (t[k] for k in bits(h)), start=Fraction(1))
                    for k in bits(self.N[a]):
                        power = ((a ^ b) & self.d[k]).bit_count()
                        if k & lost:
                            power -= 1
                            f /= 1+t[k]
                        f *= q[k]**power
                    for y in subsets(lost):
                        g = f*sign(d & (lost ^ y))*prod(q[k] for k in bits(y))
                        if g:
                            for x in subsets(self.R ^ self.N[a]):
                                c[b, h, x | y] -= g*c[a, j, x]
        return c

    def limit(self):
        """Independent-set inversion with all right parameters q equal to zero."""
        inv = reciprocal(self.graph.hard)
        out = {}
        for a in range(self.L+1):
            for x in subsets(self.R ^ self.N[a]):
                w = sum(i for i in bits(self.L ^ self.graph.closed[a]) if not self.N[i] & x)
                val = sum(self.graph.hard[d]*inv[self.L ^ a ^ d] for d in subsets(w))
                for j in subsets(self.N[a]):
                    out[a, j, x] = val
        return out
