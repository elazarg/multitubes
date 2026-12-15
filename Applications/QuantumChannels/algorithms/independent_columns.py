"""Drop ordinary sites before resolving a chosen independent set.

A column is a sum of products of factors I + s K_X, encoded by (X, s).
Vertex sets are bit masks. Marked sites must be independent.
"""

from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import product
from math import prod

from squarefree import _bits, _subsets


def subsets(mask):
    yield 0
    yield from _subsets(mask)


def expand(blocks):
    """Return the stabilizer coefficients of a sum of product columns."""
    result = defaultdict(int)
    for block in blocks:
        poly = {0: 1}
        for x, sign in block:
            poly.update({s ^ x: sign*v for s, v in poly.items()})
        for x, v in poly.items():
            result[x] += v
    return {x: v for x, v in result.items() if v}


class IndependentColumns:
    """Construct the basis and its inverse in exponential space for small graphs."""

    def __init__(self, graph, marked):
        self.graph = tuple(graph)
        self.full = (1 << len(graph))-1
        self.marked = marked
        self.ordinary = self.full ^ marked
        self.odd = [0]
        self.sign = [1]
        self.neighbours = [0]
        for s in range(1, self.full+1):
            i = s & -s
            v = graph[i.bit_length()-1]
            self.odd.append(self.odd[s ^ i] ^ v)
            self.sign.append(self.sign[s ^ i] if self.odd[s ^ i] & i else -self.sign[s ^ i])
            self.neighbours.append(self.neighbours[s ^ i] | v)
        assert not self.neighbours[marked] & marked
        self.column = cache(self._column)
        self.inverse = cache(self._inverse)

    def _column(self, s):
        """Lift a monomial. Isolated marked sites remain monomials."""
        if not s:
            return ((),)
        bit = s & -s
        if bit == s:
            if bit & self.marked:
                raise ValueError("Exterior monomials are supplied separately.")
            return (((bit, 1),),)
        component = bit
        while True:
            larger = component | (self.neighbours[component] & s)
            if larger == component:
                break
            component = larger
        if component != s:
            return tuple(x+y for x, y in product(self.column(component), self.column(s ^ component)))
        if self.sign[s] < 0:
            return (((s, 1),),)
        a = s & self.ordinary
        j = s & self.marked
        even = j & ~self.odd[a]
        # Search direct splits first, then change the mark selection.
        for c in subsets(even):
            if self.odd[c] & a:
                continue
            for b in _subsets(a):
                if b == a:
                    continue
                for h in subsets(j):
                    x = b | h
                    y = s ^ c ^ x
                    if x & self.odd[y] != y & self.odd[x]:
                        continue
                    pair = ((x, -self.sign[x]), (y, -self.sign[y]))
                    if c:
                        return (((s, 1), (c, -self.sign[c])), pair)
                    return (pair,)
        raise AssertionError((self.graph, self.marked, s))

    def lift(self, s):
        """In monomial coordinates the diagonal block is the identity."""
        free = s & self.marked & ~self.neighbours[s]
        return {k | free: v for k, v in expand(self.column(s ^ free)).items()}

    def _inverse(self, s):
        coeff = defaultdict(int, {s: 1})
        for t, v in self.lift(s).items():
            if t == s:
                continue
            assert not (t & ~s) and (s ^ t) & self.ordinary
            for k, w in self.inverse(t).items():
                coeff[k] -= v*w
        return {k: v for k, v in coeff.items() if v}

    def coordinates(self, data):
        """Return weights at (ordinary support, touching marks, exterior plus signs).

        For signed or unnormalized input a negative weight makes the test
        inconclusive. Exterior sign projectors include the factor 1/2 per site.
        """
        words = defaultdict(int)
        for s, v in data.items():
            for t, w in self.inverse(s).items():
                a = t & self.ordinary
                e = self.marked & ~self.neighbours[a]
                j = t & self.marked & ~e
                for plus in subsets(e):
                    words[a, j, plus] += v*w*(-1)**((e ^ plus) & t).bit_count()
        return dict(words)

    def reconstruct(self, words):
        """Re-expand the weighted product preparation in stabilizers."""
        data = defaultdict(int)
        for (a, j, plus), v in words.items():
            e = self.marked & ~self.neighbours[a]
            extra = tuple((i, 1 if i & plus else -1) for i in _bits(e))
            blocks = [b + extra for b in self.column(a | j)]
            for t, w in expand(blocks).items():
                data[t] += Fraction(v*w, 1 << e.bit_count())
        return {k: v for k, v in data.items() if v}

    def thermal(self, levels):
        """Exact product coordinates of the independent graph-state numerator."""
        return self.coordinates({s: prod(levels[i.bit_length()-1] for i in _bits(s))
                                 for s in range(self.full+1)})
