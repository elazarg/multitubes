"""Check signed projections of the inverse and the exterior sign expansion."""

from collections import Counter
from itertools import product

from independent_columns import IndependentColumns, subsets
from squarefree import _bits
from squarefree_obstruction_check import example


def bound(j):
    return (1, 1, 1, 3, 5)[j] if j <= 4 else 2**(j-2)-1


def check(graph, left, marks, counts):
    f = IndependentColumns(graph, marks)
    assert not marks & ~left
    counts["instances"] += 1
    for s in range(f.full+1):
        projections = Counter()
        signs = Counter()
        for b, coeff in f.inverse(s).items():
            r = b & f.ordinary
            e = marks & ~f.neighbours[r]
            contact = b & marks & ~e
            for q in subsets(e & b):
                projections[r, contact, q] += coeff*f.sign[b]*f.sign[s]
            for plus in subsets(e):
                signs[r, contact, plus] += coeff*(-1)**((e ^ plus) & b).bit_count()
        rebuilt = Counter()
        for (r, contact, q), g in projections.items():
            counts["projections"] += 1
            assert not (r | contact | q) & ~s
            discarded = s ^ r ^ contact ^ q
            assert not f.odd[discarded] & r
            right = discarded & ~left
            touched = f.neighbours[right] & q
            if touched:
                counts["touched"] += 1
            if any((right & graph[i.bit_length()-1]).bit_count() == 1 for i in _bits(q)):
                assert not g
            assert 0 <= g <= (bound(right.bit_count()) if touched else 1)
            if not r and not q:
                assert g == 1
            if not f.neighbours[discarded] & (r | q):
                assert g == 1
            sign = f.sign[discarded]*(-1)**(f.odd[right] & (contact | q)).bit_count()
            for extra in subsets(marks & ~f.neighbours[r] & ~q):
                rebuilt[r, contact, extra | q] += sign*g*(1 << q.bit_count())
        assert rebuilt == signs
    f.column.cache_clear()
    f.inverse.cache_clear()


def run():
    counts = Counter()
    for a, b in product(range(1, 4), repeat=2):
        for edges in range(1 << (a*b)):
            graph = [0]*(a+b)
            for i, j in product(range(a), range(b)):
                if edges >> (i*b+j) & 1:
                    graph[i] |= 1 << (a+j)
                    graph[a+j] |= 1 << i
            left = (1 << a)-1
            for marks in subsets(left):
                check(graph, left, marks, counts)
    graph, right, _ = example(1)
    check(graph, 255 ^ right, 255 ^ right, counts)
    print(counts)


if __name__ == "__main__":
    run()
