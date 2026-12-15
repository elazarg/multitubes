"""Verify independent Pauli preparations for all selections missing disjoint edges."""

from collections import Counter
from fractions import Fraction
from math import comb

from matching_projection import cost_bound, isolate
from squarefree import _tables
from squarefree_check import blocks


def check(graph):
    odd, h, reciprocal = _tables(graph)
    full = len(h) - 1
    requested = set()
    for s in range(full + 1):
        if all((row & ~s).bit_count() <= 1 for i, row in enumerate(graph) if not s >> i & 1):
            requested.add(s)
    count = Counter(graphs=1)
    total = Counter()
    for s in requested:
        weight = reciprocal[full ^ s]
        columns = isolate(graph, s, count)
        count["coefficients"] += 1
        count["columns"] += len(columns)
        one = Counter()
        for x, y in columns:
            assert x != y and y and not (x | y) & ~s
            assert x & odd[y] == y & odd[x]
            assert h[x] * h[y] == h[x ^ y]
            col = {0: 1, y: -1}
            if x:
                col.update({x: 1, x ^ y: -1})
            assert sum(col.values()) == 0
            for t, sign in col.items():
                one[t] += sign * h[t]
                total[t] += weight * sign * h[t]
        assert one[s] == 1
        assert all(not value or t == s or t not in requested for t, value in one.items())
    assert 1 not in requested and total[0] <= reciprocal[-1], (graph, total[0], reciprocal[-1])
    total[1] += reciprocal[-1] - total[0]
    total[0] = reciprocal[-1]
    assert all(total[s] == reciprocal[full ^ s] for s in requested)
    assert sum(value * h[s] for s, value in total.items()) == 0
    return count


def arithmetic():
    # Verify the trace bound, squaring only positive quantities.
    for n in (10, 11):
        k = cost_bound(n - 4)
        slack = 6 * (1 + n + 3 * comb(n, 2) + 3 * comb(n, 3))
        assert 49 * 3**(n-4) > slack
        assert (49 * 3**(n-4) - slack)**2 >= k*k * Fraction(2, 3)**2 * 6**n


if __name__ == "__main__":
    total = Counter()
    for n in range(4, 11):
        for graph in blocks(n):
            total.update(check(graph))
        print(n, dict(total), flush=True)
    assert total["graphs"] == 1159 and total["coefficients"] == 235594
    arithmetic()
    # These labellings exercise branches that the canonical orders above do not take.
    for graph, branch in (
        ((136, 72, 192, 51, 72, 72, 54, 5), "regroup"),
        ((18, 133, 66, 80, 169, 80, 44, 18), "second choice"),
        ((288, 384, 160, 160, 384, 589, 288, 542, 83, 160), "smaller"),
    ):
        count = check(graph)
        assert count[branch]
        total.update(count)
    n = 12
    cycle = tuple(1 << ((i - 1) % n) | 1 << ((i + 1) % n) for i in range(n))
    print("Twelve-cycle", dict(check(cycle)))
    print("Other checks", dict(total))
