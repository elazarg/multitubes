"""Exact overlap polynomials for independently dephased bipartite graph states.

The left vertices are numbered from zero. Each entry of right is a pair
(neighbour mask, coherence). Use exact rational numbers, with right coherences
strictly less than one. The tables are indexed by left subsets.
"""

from fractions import Fraction
from math import prod


def bits(mask):
    while mask:
        yield mask & -mask
        mask &= mask - 1


def subset_sums(values):
    """Sum a table over all subsets of each mask."""
    out = list(values)
    for i in range(len(out).bit_length() - 1):
        bit = 1 << i
        for m in range(len(out)):
            if m & bit:
                out[m] += out[m ^ bit]
    return out


class Overlap:
    """A PPT test, a sufficient separability test and a product mixture."""

    def __init__(self, size, right):
        self.full = (1 << size) - 1
        ratios = {}
        for d, t in right:
            if d < 0 or d > self.full or not 0 <= t < 1:
                raise ValueError("Expected a left neighbour mask and 0 <= t < 1")
            ratios[d] = ratios.get(d, 1) * (1 - Fraction(t)) / (1 + Fraction(t))
        self.loss = []
        self.scale = []
        self.adj = {}
        for i in range(size):
            b = 1 << i
            self.loss.append(max((q for d, q in ratios.items() if d & b and d != b),
                                 default=Fraction(0)))
            self.scale.append(prod((1/q for d, q in ratios.items() if d & b),
                                   start=Fraction(1)))
            self.adj[b] = b
            for d in ratios:
                if d & b:
                    self.adj[b] |= d
        self.closed = []
        self.parts = []
        self.ppt = []
        self.hard = []
        self.prep = []
        for s in range(self.full + 1):
            closed = 0
            for b in bits(s):
                closed |= self.adj[b]
            self.closed.append(closed)
            pending, parts = s, []
            while pending:
                c = pending & -pending
                todo = c
                while todo:
                    b = todo & -todo
                    fresh = self.adj[b] & pending & ~c
                    c |= fresh
                    todo = (todo ^ b) | fresh
                parts.append(c)
                pending ^= c
            self.parts.append(parts)
            p = (-1) ** s.bit_count()
            self.hard.append(p if len(parts) == s.bit_count() else 0)
            w = (-1) ** len(parts)
            for d, q in ratios.items():
                k = (s & d).bit_count()
                if k >= 2:
                    p *= q ** (k - k % 2)
                    w *= q ** (k - 1)
            self.ppt.append(p)
            self.prep.append(w)

    def values(self, polynomial, activities):
        """Evaluate the restriction to every left subset."""
        if len(activities) != len(self.loss):
            raise ValueError("Expected one activity per left vertex")
        weights = [Fraction(1)]
        for x in activities:
            weights.extend([v * x for v in weights])
        return subset_sums([a * b for a, b in zip(polynomial, weights, strict=True)])

    def prepare(self, left, *, attenuate=False):
        """Return probabilities of the selected left sets, or None if inconclusive.

        The conditional product preparation on each component is given in
        colour-overlap.md. With attenuate=True a PPT input always succeeds,
        and the output prepares left coherences multiplied by 1 - loss[i].
        """
        if any(not 0 <= x <= 1 for x in left):
            raise ValueError("Invalid coherence")
        lam = [x * r for x, r in zip(left, self.scale, strict=True)]
        if attenuate:
            lam = [x * (1 - q) for x, q in zip(lam, self.loss, strict=True)]
        m = self.values(self.prep, lam)
        if min(m) < 0:
            return None
        mass = [abs(w) * prod(lam[i.bit_length()-1] for i in bits(s))
                * m[self.full ^ self.closed[s]] for s, w in enumerate(self.prep)]
        assert sum(mass) == 1
        return mass
