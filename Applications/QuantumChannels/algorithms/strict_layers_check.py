"""Test simultaneous strict comparisons by independently counting contracted blocks."""

from collections import Counter
from functools import cache
from itertools import combinations, product
from random import Random

from price_replacement_check import graph, layers, subsets
from squarefree import _bits, _subsets, _tables


@cache
def partitions(mask):
    if not mask:
        return ((),)
    low = mask & -mask
    return tuple((low | s, *rest) for s in subsets(mask ^ low)
                 for rest in partitions(mask ^ low ^ s))


def acyclic(blocks, arrows):
    left = sum(blocks)
    while left:
        incoming = 0
        for u, v in arrows:
            if u & left:
                incoming |= v
        sources = sum(a for a in blocks if a & left and not a & incoming)
        if not sources:
            return False
        left ^= sources
    return True


def expansion(g, prices, arrows, counts):
    odd, h, b = _tables(g)
    f, i, x, y = prices
    full = len(h)-1
    free = full
    for u, v in arrows:
        free &= ~v

    @cache
    def weight(a):
        # Differentiate -log Z at a site, or use the appropriate sign ratio.
        marked = (a & (f | i)) or (a & -a)
        rest = a ^ marked
        result = sum(h[t]*(-1)**((t & odd[marked]).bit_count())*b[rest ^ t]
                     for t in subsets(rest))
        assert result >= 0
        return result

    terms = Counter()
    for inside in subsets(free):
        outside = full ^ inside
        for blocks in partitions(outside):
            if any(not a & ~free for a in blocks) or not acyclic(blocks, arrows):
                continue
            w = 1
            for a in blocks:
                w *= weight(a)
            if not w:
                continue
            if (inside & (f | i)) in (0, f | i):
                if not inside & (f | i) and not any(a & f and a & i for a in blocks):
                    w *= (x*acyclic(blocks, (*arrows, (f, i)))
                          + y*acyclic(blocks, (*arrows, (i, f))))
                terms[inside] += w
                continue
            a, d, early, late = (f, i, x, y) if inside & f else (i, f, y, x)
            terms[inside] += w*early
            for extra in subsets(inside ^ a):
                block = a | extra
                if acyclic((*blocks, block), (*arrows, (d, a))):
                    terms[inside ^ block] += w*late*weight(block)
    actual = layers(h, full, prices, before=arrows)
    predicted = Counter()
    for t, w in terms.items():
        if w:
            assert w > 0 and not t & ~free
            counts["summands"] += 1
            for s, c in layers(h, t, prices).items():
                predicted[s] += w*c
    assert all(predicted[s] == val for s, val in actual.items())
    counts["comparisons"] += len(arrows)
    counts["tables"] += 1


def main():
    counts = Counter()
    rng = Random(73)
    edges = list(product((0, 1), (2, 3)))
    choices = list(combinations((1, 2, 4, 8), 2))
    for mask in range(1, 16, 2):
        g = graph(4, [edges[j.bit_length()-1] for j in _bits(mask)])
        for signs in product(range(3), repeat=len(choices)):
            arrows = tuple(e if d == 1 else e[::-1]
                           for d, e in zip(signs, choices, strict=True) if d)
            for x, y in ((0, 0), (1, 0), (0, 1)):
                expansion(g, (1, 4, x, y), arrows, counts)
    for n in (5, 6, 7, 8):
        k = n//2
        for _ in range(250):
            g = graph(n, [(a, d) for a in range(k) for d in range(k, n)
                          if (a, d) == (0, k) or rng.randrange(2)])
            order = rng.sample(list(_bits((1 << n)-1)), n)
            arrows = tuple(e for e in combinations(order, 2) if rng.randrange(5) == 0)
            expansion(g, (1, 1 << k, 2, 3), arrows, counts)
    print(counts)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    main()
