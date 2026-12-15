"""Exact changes of coordinates between weighted squarefree simplices.

Use positive rational edge weights indexed by ordered pairs i < j.
The array index of a vertex set is its bit mask.
"""

from fractions import Fraction
from math import prod

from squarefree import _subsets


def internal(n, weights):
    """Return the product of the edge weights inside each selection."""
    assert all(0 <= i < j < n and 0 < w <= 1 for (i, j), w in weights.items())
    return [prod(w for (i, j), w in weights.items() if (s >> i) & (s >> j) & 1)
            for s in range(1 << n)]


def coordinates(values, weights):
    """Express stabilizer coefficients in the ambient weighted simplex basis."""
    n = len(values).bit_length()-1
    assert len(values) == 1 << n
    p = internal(n, weights)
    h = [(-1)**(s.bit_count()+sum((s >> i) & (s >> j) & 1 for i, j in weights))
         for s in range(1 << n)]
    scaled = [Fraction(a, b) for a, b in zip(values, p)]
    return [a+sum(h[t]*p[t]*scaled[s | t] for t in _subsets((len(p)-1) ^ s))
            for s, a in enumerate(scaled)]


def independent(t, weights):
    """Return the simplex coordinates of the unnormalized physical state."""
    return coordinates([prod(x for j, x in enumerate(t) if s >> j & 1)
                        for s in range(1 << len(t))], weights)
