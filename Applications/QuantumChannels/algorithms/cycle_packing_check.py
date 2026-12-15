"""Reconstruct weighted targets and check local commutation with exact arithmetic."""

from collections import Counter
from fractions import Fraction as Q
from math import prod

from attenuated_paths_check import table, verified
from cycle_packing import certificate, cycle_mass
from feedback_paths import even_sets, loss
from squarefree_check import blocks


def check(g, level):
    weights = {(i, j): level for i, row in enumerate(g)
               for j in range(i+1, len(g)) if row >> j & 1}
    target = table(len(g), weights)[0]
    stats = Counter(graphs=1)
    for w, col in certificate(len(g), weights, stats):
        assert w > 0
        verified(col, g)
        for s, x in col.items():
            target[s] -= w*x
        stats['terms'] += 1
    assert not any(target)
    return stats


def example():
    weights = {(i, 10+(i+k) % 10): Q(1, 2) for i in range(10) for k in (0, 1, 3)}
    assert cycle_mass(weights) == Q(691513, 1048576)
    # Old selection bound at the singleton {0}.
    old = 0
    for f in even_sets(weights):
        if any(i == 0 for i, j in f):
            rest = {e: p for e, p in weights.items() if e[0] and e not in f}
            old += prod(weights[e] for e in f)*loss(rest)
    assert old == Q(1131149, 1048576)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    example()
    total = Counter()
    for n in range(4, 9):
        for graph in blocks(n):
            total.update(check(graph, Q(1, 3)))
        print(n, total, flush=True)
    # Two squares joined by one edge and two squares with no edge between.
    for edge in (0, 1):
        graph = (12, 12, 3, 3 + 16*edge, 192 + 8*edge, 192, 48, 48)
        counts = check(graph, Q(1))
        assert counts['active', 2] > 0
        total.update(counts)
    total.update(check((28, 28, 3, 3, 3), Q(1)))
    try:
        check((60, 60, 3, 3, 3, 3), Q(1))
    except ValueError as e:
        assert e.args[0] == "Negative packing weight"
    else:
        raise AssertionError("Expected an overdrawn singleton partition")
    print("Total", total)
