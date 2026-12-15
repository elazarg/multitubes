"""Reconstruct split columns, their charges and projections at the protected roots."""

from collections import Counter

from colour_split import choices, columns
from common_cycles_check import scalar_test
from mixed_incidence import both, parity
from parity_cost_check import expand
from reconnecting_paths_check import components
from squarefree import _bits, _subsets
from squarefree_check import blocks
from twin_filter_check import data


def check(g, left, m, marked, connected):
    u = (1 << len(g))-1
    odd, den, inv, _ = marked
    terms = columns(g, left, m, marked)
    got = expand(terms, odd, m)
    for z in both(u):
        assert got[z] == (inv[u ^ z] if den[z] else 0)
    count = 0
    for x in _bits(u):
        side = left if left & x else u ^ left
        protected = x & left or all(not (c & side & (x-1)) for c in connected
                                    if c & x and den[c] > 0)
        for e in both(side ^ x) if protected else (0,):
            count += 1
            cost = Counter()
            for p, w in terms.items():
                if any(abs(y) & x and not abs(y) & e for y in p):
                    cost[0] += w
                    for y in p:
                        if not abs(y) & (x | e):
                            cost[abs(y)] += w if y > 0 else -w
            expected = Counter()
            for c in connected:
                if not den[c] or not c & x or c & e:
                    continue
                b = u ^ c
                for i in _bits(c):
                    b &= ~g[i.bit_length()-1]
                groups = []
                if den[c] > 0:
                    rest = c & side ^ x
                    groups = [c & ~side, rest]
                    if not protected:
                        # Ancestors of x contribute the earlier singletons, then the suffix.
                        groups = [c & ~side, *_bits(rest & (x-1))]
                        if rest & -x:
                            groups.append(rest & -x)
                for z in both(b & ~e):
                    if den[z]:
                        w = inv[u ^ c ^ z]
                        expected[z] += max(1, len(groups)-1)*w
                        for a in groups:
                            expected[z | a] -= parity(a)*w
            assert cost == expected, (g, left, m, x, e, cost, expected)
    return count


def run(g):
    u = (1 << len(g))-1
    left = (1 << min(i for i, row in enumerate(g) if row & 1))-1
    connected = [s for s in _subsets(u) if len(tuple(components(g, s))) == 1]
    zero = data(g, 0)
    if any(zero[1][s] < 0 and s & (s-1) for s in connected):
        return None
    cases = charges = scalars = 0
    for m in both(u) if len(g) <= 7 else (0,):
        if parity(m) < 0:
            continue
        marked = data(g, m) if m else zero
        if any(s & m and marked[1][s] > 0 for s in connected):
            continue
        cases += 1
        for side in (left, u ^ left):
            charges += check(g, side, m, marked, connected)
        if len(g) <= 6:
            scalar = choices(g, left, m, marked[1])
            scalars += scalar_test(g, left, m, zero, marked, scalar)
    return cases, charges, scalars


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    for n in range(4, 11):
        counts = [s for g in blocks(n) if (s := run(g))]
        print(n, len(counts), *map(sum, zip(*counts)), flush=True)
