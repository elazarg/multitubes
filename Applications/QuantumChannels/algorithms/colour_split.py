"""Triangular expansion with one colour kept whole and the other split successively."""

from common_cycles import prepare
from mixed_incidence import parity
from reconnecting_paths_check import components
from squarefree import _bits, _subsets


def generator(a):
    """Signed K-word giving D(a) when added to identity."""
    return -parity(a)*a


def splits(y):
    """Peel the least bit first, so it lies directly below the root."""
    while y & (y-1):
        i = y & -y
        y ^= i
        yield i, y


def choices(g, left, marks, den):
    """Represent the inverse change of basis, expanding each positive column in place."""
    out = {}
    for c in _subsets((1 << len(g))-1):
        if not den[c] or len(tuple(components(g, c))) != 1:
            continue
        if den[c] < 0:
            out[c] = [(1, [c]), (-1, [])]
            continue
        if c & marks:
            raise ValueError('Positive component with marks')
        x, y = c & left, c & ~left
        terms = [(1, [generator(x), generator(y)]), (1, [])]
        terms.extend((1, [generator(a), generator(b)]) for a, b in splits(y))
        terms.extend((parity(s), list(_bits(s))) for s in _subsets(x))
        terms.extend((-1, [i]) for i in _bits(y))
        out[c] = terms
    return out


def columns(g, left, marks, marked):
    """Use on graphs satisfying the sign condition, with only unmarked positives."""
    _, den, rec, _ = marked
    return prepare(g, den, rec, choices(g, left, marks, den))
