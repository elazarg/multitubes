"""Exact tests of rooted absolute sums, cycle bounds and triangular inversion."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import prod

from attenuated_paths_check import components, core, subsets, table, verified
from feedback_paths import chords, cycle_bound, even_sets, forest_bound, loss, selection_bound
from squarefree import _bits, _tables
from squarefree_check import blocks


def check(g, w, rooted):
    n = len(g)
    target, (h, b) = table(n, w)
    full = (1 << n)-1
    masks = {(i, j): (1 << i) | (1 << j) for i, j in w}
    _, sign, _ = _tables(g)
    stats = Counter(tables=1)
    even = list(even_sets(w))
    assert len(set(even)) == (1 << (len(w)-n+1))-1
    for cycle in even:
        assert all(not sum(v in edge for edge in cycle) % 2 for v in range(n))
    cycles = [(sum(1 << i for i in range(n) if any(i in e for e in a)),
               prod(w[e] for e in a), a) for a in even]

    @cache
    def ratio(y, retained):
        return sum(h[a]*b[y ^ a] for a in subsets(retained))

    @cache
    def boundary(s):
        out = 0
        for i in _bits(s):
            out |= g[i.bit_length()-1]
        return out & ~s

    @cache
    def cross(s, t):
        return prod(value for e, value in w.items() if masks[e] & s and masks[e] & t)

    @cache
    def roots(p, y):
        if not p:
            return int(not y)
        i = p & -p
        return sum(roots(p ^ i, y ^ t)
                   * sum(h[j]*b[t ^ j]*(-1)**((boundary(i) & j).bit_count())*cross(i, j)
                         for j in subsets(t))
                   for t in subsets(y))

    if rooted:
        # Test the rooted estimate on every remaining monomial. The quotient
        # after inclusion is computed directly, without a search order.
        for p in range(1, full+1):
            for y in subsets(full ^ p):
                lhs = 0
                for j in subsets(y):
                    if all(part & boundary(p) for part in components(g, j)):
                        remote = y & ~(j | boundary(p | j))
                        lhs += cross(p, j)*abs(h[j])*ratio(y ^ j, remote)
                tail = {e: v for e, v in w.items() if not masks[e] & ~(y | p) and masks[e] & y}
                baseline = roots(p, y)
                assert 0 <= lhs <= loss(tail)*baseline, (p, y, lhs, baseline)
                stats['rooted'] += 1
                stats['loss needed'] += lhs > baseline

    # Obtain the coordinates independently by solving the triangular system.
    out = target.copy()
    best = 0
    for s in range(full, 0, -1):
        col = {0: 1}
        for part in components(g, s):
            if sign[part] < 0:
                factors = [part]
            else:
                t = next(t for t in range(1, part) if not t & ~part and all(
                    not (g[i.bit_length()-1] & (part ^ t if t & i else t)).bit_count() % 2
                    for i in _bits(part)))
                factors = [t, part ^ t]
            for j in factors:
                col.update({i | j: -sign[j]*v for i, v in col.items()})
        verified(col, g)
        assert col[s] == 1
        u = full ^ s
        lead = abs(h[s])*ratio(u, u & ~boundary(s))
        allowed = [(value, a) for m, value, a in cycles if m & s and
                   all(masks[e] & ~s for e in a)]
        error = sum(value * loss({e: v for e, v in w.items() if e not in a and not masks[e] & s})
                    for value, a in allowed)
        assert abs(out[s]-lead) <= error*lead
        best = max(best, error)
        stats['coordinates'] += 1
        val = out[s]
        for i, c in col.items():
            out[i] -= c*val
    assert not any(out)
    assert best == selection_bound(w)[0] <= cycle_bound(w) <= forest_bound(w)
    return stats


def run():
    stats = Counter()
    for n in range(4, 9):
        for g in blocks(n):
            edges = [(i, j) for i, row in enumerate(g) for j in range(i+1, n) if row >> j & 1]
            tree = dict.fromkeys(edges, F(1))
            extra = list(chords(tree))
            small = tree | dict.fromkeys(extra, F(2, 5*len(extra)))
            assert forest_bound(small) < 1
            mixed = {e: F((i*3 + n) % 5, 4) for i, e in enumerate(edges)}
            for w in (tree, mixed, small):
                stats.update(check(g, w, n <= 7))
        print(n, dict(stats), flush=True)
    data = {(i, 7+(i+j) % 7): F(1, 2) for i in range(7) for j in (0, 1, 3)}
    g = tuple(sum(1 << (i ^ j ^ v) for i, j in data if v in (i, j)) for v in range(14))
    assert cycle_bound(data) == F(601, 512)
    value, sites = selection_bound(data)
    assert value == F(337, 512)
    core(g, 2, value)
    print('Heawood graph at weight 1/2', value, sorted(sites), flush=True)


if __name__ == '__main__':
    run()
