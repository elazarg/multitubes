"""Optimal shortcut in the five-table Pauli rule for a weighted odd path.

Vertices follow path order, starting at bit zero. Columns list coefficients
of stabilizer products. The generator yields the terms of the local proof.
"""

from fractions import Fraction
from math import prod

from attenuated_paths import column


def runs(s):
    """Maximal consecutive sets of one bits, as masks."""
    while s:
        low = s & -s
        run = s & ~(s + low)
        yield run
        s ^= run


def gap(edges, ends):
    """Two end deletions on an interval split its edges at most once."""
    factors = [1+w for w in edges]
    total = prod(factors)
    if ends == 2:
        total += sum(prod(factors[:i]+factors[i+1:]) for i in range(len(edges)))
    return total


def weight(edges, s):
    """Coefficient of the component column on s in the full path operator."""
    n = len(edges)+1
    full = (1 << n)-1
    assert 0 < s <= full
    value = prod(w for j, w in enumerate(edges) if s >> j & 3 == 3)
    for u in runs(full ^ s):
        i = (u & -u).bit_length()-1
        value *= gap(edges[i:u.bit_length()-1], 1 if u & (1 | (1 << (n-1))) else 2)
    return value


def shortcut(edges):
    """Optimal weight of a shortcut in the five-table rule."""
    if len(edges) < 3 or len(edges) % 2 == 0 or not all(0 <= w <= 1 for w in edges):
        raise ValueError("Need an odd number of at least three weights in [0, 1]")
    t = min(weight(edges, 1 << j) for j in range(1, len(edges)))
    return Fraction(prod(edges), t)


def terms(edges):
    """Yield (kind, multiplicity, column, other column) for a weighted path.

    The paired columns are taken in order from the left and from the right.
    Only the shortcut column needs the extra edge.
    """
    edges = tuple(Fraction(w) for w in edges)
    shortcut(edges)
    n = len(edges)+1
    m = n-2
    t = min(weight(edges, 1 << j) for j in range(1, n-1))
    full = (1 << n)-1
    x = full//3
    y = full ^ x
    sign = (-1)**(m//2)
    yield 'shortcut', t, column(sign*x, sign*y), None
    for side in (x, y):
        s = side
        for bit in range(1, n-1):
            u = 1 << bit
            if s & u:
                # (I + W_s)(I - W_{s-u}); independent selections.
                a = (-1)**s.bit_count()
                yield 'plain', t, column(a*s, a*(s-u)), None
                s -= u

    def prefixes(right):
        for k in range(1, n):
            mask = ((1 << k)-1) << (n-k if right else 0)
            w = weight(edges, mask) - (t if k == 1 else 0)
            if w:
                yield [w, column(mask)]

    left, right = list(prefixes(False)), list(prefixes(True))
    while left and right:
        w = min(left[-1][0], right[-1][0])
        yield 'pair', w, left[-1][1], right[-1][1]
        for stack in left, right:
            stack[-1][0] -= w
            if not stack[-1][0]:
                stack.pop()
    assert not left and not right
    for s in range(1, full):
        parts = tuple(runs(s))
        if len(parts) == 1 and s & (1 | (1 << (n-1))):
            continue  # prefix or suffix
        w = weight(edges, s) - (t if s.bit_count() == 1 else 0)
        if w:
            yield 'plain', w, column(*parts), None
