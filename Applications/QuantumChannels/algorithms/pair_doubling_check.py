"""Integer checks for one representative per pair and five-terminal orbit totals."""

from incidence_split_check import subsets, tables, times
from independent_split_check import graph
from squarefree import _tables
from squarefree_layer_counts import counts


def check(edges):
    # Neighbours a,b are the first two sites on the four-site side.
    h = graph(4, edges)
    inv, ratio = tables(h)
    r = ratio(3)
    single = times(r, inv)
    double = [2*x-y for x, y in zip(times(r, single), inv)]
    new = tuple(m | (192 if i < 2 else 0) for i, m in enumerate(h)) + (3, 3)
    _, _, direct = _tables(new)
    odd = entries = 0
    for support in range(64):
        for selected in subsets(support):
            rest = selected ^ support
            if (selected & 3).bit_count() == 1:
                assert single[rest] == (1 if rest & 3 == 0 else 3)*inv[rest]
                odd += 1
            # Fix the selected generators among the two new sites.
            for copies, predicted in enumerate((double, single, single, inv)):
                assert direct[rest | ((3 ^ copies) << 6)] == predicted[rest]
                entries += 1
    return odd, entries


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    odd, entries = map(sum, zip(*(check(i) for i in range(256))))
    assert sum(counts().values()) == 21_284_415_873
    assert sum(counts(pair_cap=1).values()) == 373_479_904
    print(odd, 'odd coefficients,', entries, 'two-copy entries, both orbit totals OK')
