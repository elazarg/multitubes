"""Check the sharp diagonal comparison and one retained contact at each mark."""

from itertools import product

from incidence_split_check import subsets, tables, times
from mark_choice_check import certify, relabel
from odd_parity_check import insert
from shared_branches_check import transpose_spectrum
from squarefree import _tables
from squarefree_check import blocks


def prices(width):
    """Compare each slice with the entire allowance, for arbitrary overlap."""
    count = 0
    for rows in product(range(1 << width), repeat=2):
        graph = tuple(sum(1 << (width+i) for i, row in enumerate(rows) if row >> j & 1)
                      for j in range(width)) + rows
        _, ratio = tables(graph)
        for a, d in product(range(1 << width), repeat=2):
            private = a & ~d
            target = times(ratio(a), ratio(d))
            for j in subsets(private):
                part = tuple(x if s & private == j else 0 for s, x in enumerate(ratio(a)))
                value = times(ratio(a ^ d), part)
                assert all(0 <= x <= y for x, y in zip(value, target, strict=True))
                count += len(target)
    return count


def scaled_target(g, contacts):
    """Multiply by k to clear the denominator in the singleton weights."""
    k = contacts.bit_count()//2
    v = 1 << len(g)
    full = v-1
    inv, ratio = tables(g)
    r = ratio(contacts)
    w = [k if not m & contacts else int((m & contacts).bit_count() == 1)
         for m in range(v)]
    diagonal = [sum(r[full ^ s ^ t]*inv[t]*w[s | t] for t in subsets(full ^ s))
                for s in range(v)]
    return diagonal+[k*x for x in reversed(inv)]


def check(n):
    count = entries = 0
    for graph in blocks(n):
        for i in range(n):
            g, contacts = relabel(graph, i)
            marked = insert(g, contacts)
            odd, h, _ = _tables(marked)
            values = scaled_target(g, contacts)
            colour = contacts
            for _ in graph:
                other = sum(1 << j for j, mask in enumerate(marked) if mask & colour)
                colour = sum(1 << j for j, mask in enumerate(marked) if mask & other)
            for cut in range(1 << (n-1)):
                row = transpose_spectrum(values, odd, cut)
                assert min(row) >= 0
                assert [j for j, x in enumerate(row) if not x] == (
                    [(1 << n)-1] if cut == colour else [])
                entries += len(row)
            certify(odd, h, values, transverse=False)
            count += 1
    print(n, count, entries, flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    for order in range(4, 9):
        check(order)
    print(prices(4), 'integer comparisons')
