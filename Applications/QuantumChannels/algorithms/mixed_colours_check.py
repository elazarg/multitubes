"""Construct saturated mixed columns, then verify every coefficient with integers."""

from fractions import Fraction
from itertools import product
from math import lcm

from scipy.optimize import linprog
from scipy.sparse import csc_matrix

from squarefree import _bits, _subsets
from squarefree_check import blocks


def tables(graph):
    """Neighbour parity, signs, even masks, and reciprocal of the even polynomial."""
    odd, h, c = [0], [1], [1]
    for t in range(1, 1 << len(graph)):
        bit = t & -t
        odd.append(odd[t ^ bit] ^ graph[bit.bit_length()-1])
        h.append(0 if t & odd[t] else (-1) ** t.bit_count())
        c.append(-sum(h[u]*c[t ^ u] for u in _subsets(t)))
    return odd, h, c


def chars(group):
    """All nontrivial characters on a binary subspace given without zero."""
    basis = []
    span = {0: 0}
    for t in group:
        if t not in span:
            bit = 1 << len(basis)
            basis.append(t)
            span.update({x ^ t: y ^ bit for x, y in span.items()})
    assert len(span) == len(group)+1
    for label in range(1, len(span)):
        yield tuple((-1) ** (span[t] & label).bit_count() for t in group)


def check(graph):
    full = (1 << len(graph))-1
    left = (graph[0] & -graph[0])-1
    right = full ^ left
    odd, h, c = tables(graph)
    assert all(not (odd[s] & s) for s in (left, right))
    mixed = [s for s in _subsets(full) if s & left and s & right and h[s]]
    rows = {s: i for i, s in enumerate(mixed)}
    # W coordinates, including the identity.
    target = [h[t]*c[full ^ t] for t in range(full+1)]
    row, col, entries, terms = [], [], [], []
    for mask in mixed:
        a = [x for x in _subsets(mask & left) if not odd[x] & mask]
        b = [y for y in _subsets(mask & right) if not odd[y] & mask]
        positions = [rows[x | y] for x, y in product(a, b)]
        for alpha, beta in product(chars(a), chars(b)):
            row.extend(positions)
            col.extend([len(terms)] * len(positions))
            entries.extend(x*y for x, y in product(alpha, beta))
            terms.append((a, b, alpha, beta))
    weights = []
    if all(target[s] >= 0 for s in mixed):
        weights = [(Fraction(target[s]), ([s & left], [s & right], [-1], [-1]))
                   for s in mixed if target[s]]
    elif terms:
        matrix = csc_matrix((entries, (row, col)), shape=(len(mixed), len(terms)))
        result = linprog([0]*len(terms), A_eq=matrix, b_eq=[target[t] for t in mixed])
        assert result.success
        weights = [(Fraction(float(w)).limit_denominator(1000000), terms[j])
                   for j, w in enumerate(result.x) if w > 1e-8]

    den = lcm(*(w.denominator for w, _ in weights))
    total = [0]*(full+1)
    for w, (a, b, alpha, beta) in weights:
        assert w > 0
        value = (den*w).numerator
        span = {0: 1}
        for group, character in ((a, alpha), (b, beta)):
            assert sum(character) == -1
            for t, sign in zip(group, character, strict=True):
                if t not in span:
                    assert all(t & odd[u] == u & odd[t] for u in span)
                    span.update({u ^ t: v*sign for u, v in span.items()})
                assert span[t] == sign
        assert len(span) == (len(a)+1)*(len(b)+1)
        for t, sign in span.items():
            total[t] += value*sign

    # Signed upper sums give the independent-set weights.
    sums = target.copy()
    for bit in _bits(full):
        for t in range(full+1):
            if not t & bit:
                sums[t] += sums[t | bit]
    assert all(h[s]*sums[s] >= 0 for s in range(full+1) if h[s])
    for side in (left, right):
        for s in _subsets(side):
            value = den*h[s]*sums[s]
            for t in (0, *_subsets(s)):
                total[t] += h[t]*value
    assert total == [den*v for v in target], graph
    return len(weights)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for n in range(4, 11):
        counts = [check(g) for g in blocks(n)]
        print(n, len(counts), sum(counts), flush=True)
