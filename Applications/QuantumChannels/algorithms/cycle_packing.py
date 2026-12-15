"""Construct Pauli product certificates by packing even cuts.

Vertices are numbered from zero. Use undirected edges (i,j) with i<j
and rational weights between zero and one. Failure of the sufficient
packing test at one partition is inconclusive.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from math import prod

from feedback_paths import even_sets
from reconnecting_paths_check import components, series
from squarefree import _bits, _subsets
from squarefree_check import connected


def cycle_mass(weights):
    """The sum of edge products over nonempty even sets."""
    return sum(prod(weights[e] for e in f) for f in even_sets(weights))


def subsets(mask):
    yield 0
    yield from _subsets(mask)


def multiply(a, b):
    """Multiply columns on disjoint generator supports."""
    return {s | t: x*y for s, x in a.items() for t, y in b.items()}


def certificate(n, weights, stats=None):
    """Yield (weight, column) pairs. ValueError means the packing test failed."""
    if stats is None:
        stats = Counter()
    g = [0]*n
    for (i, j), w in weights.items():
        assert 0 <= i < j < n and 0 <= w <= 1
        g[i] |= 1 << j
        g[j] |= 1 << i
    full = (1 << n)-1
    odd, sign, near = [0], [1], [0]
    for s in range(1, full+1):
        i = s & -s
        t = s ^ i
        row = g[i.bit_length()-1]
        odd.append(odd[t] ^ row)
        near.append(near[t] | row)
        sign.append(sign[t] if odd[t] & i else -sign[t])

    @cache
    def decompose(s):
        """Negative connected leaves and the two-child columns at all splits."""
        if sign[s] == -1 and connected(g, s):
            return (s,), ()
        for a in _subsets(s):
            b = s ^ a
            if b and not (odd[a] & b or odd[b] & a):
                x, left = decompose(a)
                y, right = decompose(b)
                col = multiply({0: 1, a: -sign[a]}, {0: 1, b: -sign[b]})
                return tuple(sorted(x + y)), left + right + (col,)
        raise AssertionError("No even cut")

    prices = {}
    for s in _subsets(full):
        if connected(g, s) and sign[s] == 1:
            leaves, splits = decompose(s)
            price = prod(w for (i, j), w in weights.items()
                         if s >> i & s >> j & 1 and
                         not any(a >> i & a >> j & 1 for a in leaves))
            prices[leaves] = price, splits

    def partitions(mask):
        if not mask:
            yield ()
            return
        for s in _subsets(mask):
            if s & (mask & -mask) and sign[s] == -1 and connected(g, s):
                for rest in partitions(mask ^ s):
                    yield (s,) + rest

    for parts in partitions(full):
        mass = prod(w for (i, j), w in weights.items()
                    if any(a >> i & a >> j & 1 for a in parts))
        if mass:
            stats['partitions'] += 1
            for w, col in _pack(parts, near, prices, stats):
                yield mass*w, col


def _pack(parts, near, prices, stats):
    vertices = (1 << len(parts))-1
    atoms = dict(zip(_bits(vertices), parts))
    adj = tuple(sum(b for b, y in atoms.items() if x != y and near[x] & y) for x in parts)
    independent = {}
    for s in subsets(vertices):
        if not any(row & s for i, row in enumerate(adj) if s >> i & 1):
            independent[s] = (-1)**s.bit_count()

    # The reciprocal counts acyclic orientations. Recover exact sink sets
    # by inversion of the counts with a prescribed subset of sinks.
    count, _ = series({s: independent.get(s, 0) for s in subsets(vertices)})

    @cache
    def sinks(mask):
        if not mask:
            return {0: 1}
        values = {}
        for s in _subsets(mask):
            if s in independent:
                values[s] = count[mask ^ s] - sum(v for a, v in values.items() if a & s == s)
                assert values[s] >= 0
        return values

    capacity, splits, prob = {}, {}, {}
    for leaves, (price, cols) in prices.items():
        if price and all(a in parts for a in leaves):
            s = sum(i for i, a in atoms.items() if a in leaves)
            u, = {sinks(s)[i] for i in _bits(s)}
            assert u > 0
            capacity[s], splits[s] = u, cols
            prob[s] = Fraction(price, u)
    stats['proposals'] += len(prob)

    @cache
    def free(mask):
        return tuple(b for b in prob if not b & ~mask)

    @cache
    def avoid(mask):
        """Alternating sum over disjoint subfamilies contained in mask."""
        if not mask:
            return 1
        i = mask & -mask
        return avoid(mask ^ i) - sum(prob[b]*avoid(mask ^ b) for b in free(mask) if b & i)

    def packings(mask):
        if not mask:
            yield (), 0, 1
            return
        i = mask & -mask
        yield from packings(mask ^ i)
        for b in free(mask):
            if b & i:
                for pack, used, w in packings(mask ^ b):
                    yield (b,) + pack, used | b, w*prob[b]

    def prepare(pack):
        # Each chosen set has its full capacity. All other connected
        # components are single atoms.
        h = {}
        for s in subsets(vertices):
            value = 1
            for c in components(adj, s):
                if c.bit_count() == 1:
                    value *= -1
                elif c in pack:
                    value *= capacity[c]
                else:
                    value = 0
                    break
            h[s] = value
        _, log = series(h)
        assert min(log.values()) >= 0

        def expand(mask):
            active = [b for b in pack if not b & ~mask]
            if not active or mask in pack:
                for s, w in sinks(mask).items():
                    if mask in pack and s.bit_count() == 1:
                        w -= capacity[mask]
                    if w:
                        col = {0: 1}
                        for i in _bits(s):
                            col = multiply(col, {0: 1, atoms[i]: 1})
                        yield w, col
                if mask in pack:
                    for col in splits[mask]:
                        yield capacity[mask], col
                return
            b = active[0]
            for i in _bits(b):
                contact = adj[i.bit_length()-1] & (mask ^ b)
                if contact:
                    j = contact & -contact
                    for left, right in ((i, j), (j, i)):
                        for t in subsets(mask ^ (i | j)):
                            w = log[left | t]
                            if w:
                                for q, col in expand(mask ^ left ^ t):
                                    yield w*q, col
                    return
            for q, a in expand(b):
                for r, c in expand(mask ^ b):
                    yield q*r, multiply(a, c)

        yield from expand(vertices)

    total = 0
    for pack, used, p in packings(vertices):
        w = p*avoid(vertices ^ used)
        if w < 0:
            raise ValueError("Negative packing weight", parts, pack, w)
        if w:
            stats['active', len(pack)] += 1
            total += w
            for q, col in prepare(pack):
                yield w*q, col
    assert total == 1
