"""Rational upper bounds for the weighted independence test in overlap-frame.md."""

from fractions import Fraction
from math import isqrt

from colour_overlap import bits


def packing_bound(size, right, precision=10**12):
    """Return vertex weights rounded up and their maximum independent sum.

    Each right site is (left neighbour mask, coherence). A sum <= 1/10
    certifies equivalence of colour PPT and full separability. Larger sums
    are inconclusive. The integer denominator precision controls rounding.
    """
    if size < 0 or not isinstance(precision, int) or precision < 1:
        raise ValueError("Expected a nonnegative size and positive integer precision")
    full = (1 << size) - 1
    adjacent = {i: 0 for i in bits(full)}
    pairs = {}
    for mask, coherence in right:
        t = Fraction(coherence)
        if not 0 <= mask <= full or not 0 <= t <= 1:
            raise ValueError("Expected a left neighbour mask and coherence in [0,1]")
        for i in bits(mask):
            adjacent[i] |= mask ^ i
            for k in bits(mask & (i-1)):
                pairs[i, k] = pairs.get((i, k), 1) * (1-t)/(1+t)
    square = dict.fromkeys(adjacent, Fraction(0))
    for (i, k), q in pairs.items():
        square[i] = max(square[i], q)
        square[k] = max(square[k], q)

    def upper(q):
        a, b = isqrt(q.numerator), isqrt(q.denominator)
        if a*a == q.numerator and b*b == q.denominator:
            return Fraction(a, b)
        return Fraction(1 + isqrt(int(precision**2*q)), precision)

    weights = {i: upper(q) for i, q in square.items()}
    # Branch on one vertex. Memoize only reachable subproblems.
    best = {0: Fraction(0)}
    start = sum(i for i, w in weights.items() if w)
    stack = [start]
    while stack:
        s = stack.pop()
        if s in best:
            continue
        i = s & -s
        omit, take = s ^ i, s & ~(adjacent[i] | i)
        if omit in best and take in best:
            best[s] = max(best[omit], weights[i] + best[take])
        else:
            stack.extend((s, omit, take))
    return weights, best[start]
