"""Common Pauli preparations for subcubic graphs with only bare positive cycles."""

from collections import Counter
from itertools import product

from mixed_incidence import both, extend, parity
from reconnecting_paths_check import components
from squarefree import _bits, _subsets


def decompose(g, left, m, den):
    """Each local option gives its coefficient and its signed generators."""
    choices = {}
    for s in _subsets((1 << len(g))-1):
        if not den[s] or len(tuple(components(g, s))) != 1:
            continue
        if den[s] < 0:
            choices[s] = [(1, [s]), (-1, [])]
        else:
            if s & m:
                return None
            sides = (s & left, s & ~left)
            choices[s] = [(1, [-parity(a)*a for a in sides]), (1, [])]
            for a in sides:
                choices[s].extend((parity(v), list(_bits(v))) for v in _subsets(a))
    return choices


def prepare(g, den, inv, choices):
    u = (1 << len(g))-1
    out = Counter()
    for s in both(u):
        if not den[s] or not inv[u ^ s]:
            continue
        for parts in product(*(choices[c] for c in components(g, s))):
            w = inv[u ^ s]
            words = []
            for sign, generators in parts:
                w *= sign
                words.extend(generators)
            group = ()
            for word in words:
                group = extend(group, word)
            out[group] += w
    assert min(out.values(), default=0) >= 0
    return +out
