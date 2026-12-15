"""Verify the four-terminal mixed construction directly in stabilizer coordinates."""

from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, permutations
from math import prod

from mixed_colours_check import tables
from squarefree import _bits, _subsets
from squarefree_check import connected


def graphs(size):
    """Enumerate with the four terminals distinguished as a colour."""
    types = [x for x in range(16) if x.bit_count() >= 2]
    actions = [[sum(1 << p[i] for i in range(4) if x >> i & 1)
                for x in range(16)] for p in permutations(range(4))]
    seen = set()
    for cols in combinations_with_replacement(types, size):
        if cols in seen:
            continue
        seen.update(tuple(sorted(p[c] for c in cols)) for p in actions)
        graph = tuple(sum(16 << j for j, v in enumerate(cols) if v >> i & 1)
                      for i in range(4)) + cols
        full = (1 << len(graph))-1
        if all(connected(graph, full ^ b) for b in _bits(full)):
            yield graph


def parity(y):
    return (-1)**y.bit_count()


def products(terms, signs):
    return prod(terms[i] for i in _bits(signs))


def check(g):
    _, h, c = tables(g)
    full = len(h)-1
    right = full ^ 15
    n = Counter(g[4:])
    scale = prod(d.bit_count() for d in g[4:])
    types = {16 << j: d for j, d in enumerate(g[4:])}
    masks = {x: sum(i for i, d in types.items() if d == x) for x in range(16)}
    kernels = {x: [y for y in _subsets(right) if h[x | y]] for x in range(1, 16)}
    residual = {(x, y): h[x | y]*c[full ^ x ^ y] for x in kernels for y in kernels[x]}
    initial = residual.copy()
    count = 0

    def characters(words):
        seen = set()
        for label in _subsets(right):
            neg = frozenset(y for y in words if (y & label).bit_count() % 2)
            if neg and neg not in seen:
                seen.add(neg)
                yield label, neg
        assert len(seen) == len(words)

    def transfer(x, u, words, neg, amount):
        """Subtract a rectangle at the parent and the two children."""
        nonlocal count
        v = x ^ u
        assert amount >= 0 and neg and 2*len(neg) == len(words)+1
        assert u and v and not u & v
        assert set(words) == set(kernels[u]) & set(kernels[v])
        if not amount:
            return
        count += 1
        for y in words:
            w = Fraction(2*amount, len(words)+1)*(-1 if y in neg else 1)
            residual[x, y] -= w
            residual[u, y] += w
            residual[v, y] += w

    def finish(x):
        nonlocal count
        words = kernels[x]
        weights = []
        for _, neg in characters(words):
            value = sum(residual[x, y] for y in neg)
            assert value >= 0, (g, x, neg, value)
            if value:
                weights.append((neg, Fraction(2*value, len(words)+1)))
        for neg, w in weights:
            count += 1
            for y in words:
                residual[x, y] += -w if y in neg else w
        assert all(residual[x, y] == 0 for y in words)

    # An odd circuit on the four terminals is a triangle or a complementary pair
    # and the full type. Prefer a triangle if there is one.
    matching = ()
    if any(parity(y) < 0 for y in kernels[15]):
        for u in [1, 2, 4, 8, 3, 5, 9]:
            words = sorted(set(kernels[u]) & set(kernels[15 ^ u]))
            neg = {y for y in words if parity(y) < 0}
            if neg:
                if u.bit_count() == 2:
                    matching = (u, 15 ^ u)
                transfer(15, u, words, neg, (1+len(kernels[15]))//2)
                break
        else:
            raise AssertionError(g)
    finish(15)

    for x in (7, 11, 13, 14):
        groups = {p: masks[p] | masks[p | (15 ^ x)] for p in _subsets(x)
                  if p.bit_count() == 2}
        ratios = {i: Fraction(types[i].bit_count()-2, types[i].bit_count())
                  for i in _bits(right)}
        for p, mask in groups.items():
            words = [y for y in _subsets(mask) if parity(y) == 1]
            other = sum(products(ratios, group) for s, group in groups.items() if s != p)
            for label, neg in characters(words):
                loss = (1-products(ratios, mask & label))*(1-products(ratios, mask & ~label))
                amount = Fraction(scale, 8*2**n[15]*3**n[x])*other*loss
                transfer(x, p, words, neg, amount)
        finish(x)

    for x in (3, 5, 6, 9, 10, 12):
        free = masks[15 ^ x]
        words = list(_subsets(free))
        for label, neg in characters(words):
            amount = -sum(initial[x, y] for y in kernels[x]
                          if (y & label & free).bit_count() % 2)
            if x in matching and all(parity(y) < 0 for y in neg):
                amount += (1+len(kernels[15]))//2
            transfer(x, x & -x, words, neg, amount)
        finish(x)
    for x in (1, 2, 4, 8):
        finish(x)
    assert not any(residual.values())
    return count


def five():
    """Verify the obstruction and repair by an overlapping split."""
    g = (224, 352, 640, 768, 768, 3, 3, 5, 26, 28)
    _, h, c = tables(g)
    assert all(connected(g, 1023 ^ i) for i in _bits(1023))
    kernels = {x: {y for y in _subsets(31) if h[x | (y << 5)]} for x in _subsets(31)}
    rows = {x: {y: h[x | (y << 5)]*c[1023 ^ (x | (y << 5))] for y in words}
            for x, words in kernels.items()}
    assert all(kernels[x] == {3} for x in (7, 11, 19))
    assert kernels[3] == {3, 16, 19} and kernels[1] & kernels[2] == {16}
    assert [rows[x][3] for x in (7, 11, 19)] == [-13, -16, -16]
    assert rows[3][3]+rows[3][19] == 44
    for x in (7, 11, 19):
        assert [u for u in _subsets(x) if u < x ^ u and 3 in kernels[u] & kernels[x ^ u]] == [3]

    def budget(x, label):
        return sum(v for y, v in rows[x].items() if parity(y & label) < 0)

    def split(x, u, mask, label, amount):
        v = x ^ u
        assert u and v and x and amount > 0
        words = {y for y in kernels[u] & kernels[v] if not y & ~mask}
        assert words <= kernels[x] and any(parity(y & label) < 0 for y in words)
        for y in words:
            value = Fraction(2*amount*parity(y & label), len(words)+1)
            rows[x][y] -= value
            rows[u][y] += value
            rows[v][y] += value

    split(7, 27, 3, 1, 1)
    for x, u, mask, label, amount in ((31, 4, 3, 1, 1), (25, 1, 24, 8, 8),
                                      (19, 3, 3, 1, 16), (11, 3, 3, 1, 16), (7, 3, 3, 1, 12)):
        split(x, u, mask, label, amount)
    for x in _subsets(31):
        if x.bit_count() == 2:
            u = x & -x
            common = kernels[u] & kernels[x ^ u]
            for t in common:
                need = max(-budget(x, s) for s in _subsets(31)
                           if all(parity(s & y) == parity(t & y) for y in common))
                if need > 0:
                    split(x, u, 31, t, need)
    assert min(budget(x, s) for x in rows for s in _subsets(31)) >= 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    five()
    for size in range(2, 8):
        totals = [check(g) for g in graphs(size)]
        print(size, len(totals), sum(totals), flush=True)
