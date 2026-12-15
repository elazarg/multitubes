"""Check squarefree integer preparations on bicliques minus matchings."""

from math import prod

from squarefree import _bits, _subsets, _tables
from squarefree_check import verify
from squarefree_families_check import product_column


def crown(left, right, removed):
    """The first removed pairs are the missing edges."""
    assert 0 <= removed <= min(left, right)
    lmask = (1 << left) - 1
    rmask = ((1 << right) - 1) << left
    return (tuple(rmask ^ (1 << (i + left) if i < removed else 0) for i in range(left))
            + tuple(lmask ^ (1 << i if i < removed else 0) for i in range(right)))


def prepare(left, right, removed):
    graph = crown(left, right, removed)
    _, sign, b = _tables(graph)
    lmask = (1 << left) - 1
    paired = (1 << removed) - 1

    def column(s):
        a, b = s & lmask, s & ~lmask
        if not a or not b:
            return product_column((i, 1) for i in _bits(s))
        if sign[s] < 0:
            return {0: 1, s: 1}
        d = paired & a & (b >> left)
        dr = d << left
        l, r = a ^ d, b ^ dr
        if l and l.bit_count() % 2 == 0 and b.bit_count() % 2 == 0:
            x = l
        elif r and r.bit_count() % 2 == 0 and a.bit_count() % 2 == 0:
            x = r
        elif d.bit_count() % 2 == 0:
            assert d and not l and not r
            i = d & -d
            x = i | ((d ^ i) << left)
        elif b.bit_count() % 2 == 0:
            x = dr
        elif a.bit_count() % 2 == 0:
            x = d
        else:
            x = d | r
        y = s ^ x
        assert x and y and sign[x] == sign[y]
        return product_column([(x, -sign[x]), (y, -sign[y])])

    targets = b[::-1]
    terms = []
    for s in range(len(targets) - 1, 0, -1):
        weight = targets[s]
        assert weight >= 0, (left, right, removed, s, weight)
        if weight:
            group = column(s)
            terms.append((weight, group))
            for a, factor in group.items():
                targets[a] -= weight * factor
    assert not any(targets)
    verify(graph, terms)


def physical(a, b, m):
    from fractions import Fraction as Q
    from itertools import product
    from crown import (_INITIAL, _advance, _finish, _parts, _product, _sites, _weights,
                       sample_product, separable)

    graph = crown(a, b, m)
    sites = _sites(range(a), range(b), m)
    n = a + b
    odd, signs, _ = _tables(graph)
    levels = [Q(1, 3 * n + i) for i in range(n)]
    total = [0] * (1 << n)

    def visit(k, vector, prefix):
        if k < len(sites):
            weights = tuple(_weights(levels, sites[k]))
            for j, v in enumerate(_advance(vector, weights)):
                if v:
                    visit(k + 1, v, prefix + [j])
            return
        w = sum(value * _finish(state) for state, value in vector.items())
        assert w >= 0, (a, b, m, prefix, w)
        parts, split = _parts(sites, prefix)
        masks = [sum(1 << i for i in p) for p in parts]
        column = product_column((s, -signs[s] if split else 1) for s in masks)
        for s, value in column.items():
            total[s] += value * w
        # Exhaust all random sign words for the smaller columns.
        if n > 6:
            return
        outcomes = set()
        for word in product((False, True), repeat=n):
            coin = iter(word)
            axes, values = _product(a, b, m, parts, split, lambda _: next(coin))
            outcomes.add(values)
            for s, value in column.items():
                phase = 1
                for i, axis in enumerate(axes):
                    x, z = (s >> i) & 1, (odd[s] >> i) & 1
                    if x or z:
                        assert axis == "IXZY"[x + 2 * z]
                        phase *= values[i]
                edges = sum((graph[i] & s).bit_count() for i in range(n) if s >> i & 1) // 2
                assert value == phase * (-1) ** (edges + (odd[s] & s).bit_count() // 2)
        assert len(outcomes) * len(column) == 1 << n

    visit(0, _INITIAL, [])
    for s, v in enumerate(total):
        assert v == prod(t for i, t in enumerate(levels) if (s >> i) & 1), (a, b, m, s, v)
    sample_product(levels[:a], levels[a:], m, flip=lambda p: p >= Q(1, 2))

    def test(ts):
        # Sign averaging and the first zero test are equivalent to checking all labels.
        v = [h * prod(t for i, t in enumerate(ts) if s >> i & 1) for s, h in enumerate(signs)]
        for i in range(n):
            for s in range(1 << n):
                if not s >> i & 1:
                    t = s | (1 << i)
                    v[s], v[t] = v[s] + v[t], v[s] - v[t]
        assert separable(ts[:a], ts[a:], m) == (min(v) >= 0), (graph, ts)
    if n <= 5:
        for ts in product((0, Q(1, 5), Q(2, 3), 1), repeat=n):
            test(ts)
    else:
        for t in (0, Q(1, 3), Q(1, 10), 1):
            test([t] * n)


if __name__ == "__main__":
    count = 0
    for n in range(2, 10):
        for a in range(1, n):
            for m in range(min(a, n - a) + 1):
                physical(a, n - a, m)
                count += 1
    print("Physical cases", count, flush=True)
    count = 0
    for n in range(2, 14):
        for a in range(1, n // 2 + 1):
            for m in range(a + 1):
                prepare(a, n - a, m)
                count += 1
        print(n, count, flush=True)
