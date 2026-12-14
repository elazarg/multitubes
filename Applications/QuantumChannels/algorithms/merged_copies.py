"""Integer stabilizer tables after grouping copies by computational parity."""

from itertools import product
from math import comb, prod


def signs(adjacency):
    """All-minus signs in increasing mask order, using adjacency bit masks."""
    h = [1]
    for i, row in enumerate(adjacency):
        for mask in range(1 << i):
            h.append(h[mask] if (row & mask).bit_count() % 2 else -h[mask])
    return h


def merged(adjacency, counts):
    """Return the unnormalized table, including its identity coefficient.

    Counts are positive integers. The table is in the stabilizers of the
    original graph, not those of the graph with sum(counts) vertices.
    """
    if len(adjacency) != len(counts) or not counts or min(counts) < 1:
        raise ValueError("Expected one positive count per vertex")
    counts = tuple(counts)
    h = signs(adjacency)
    n = len(counts)
    parity = [[(i % 2) << j for i in range(m + 1)] for j, m in enumerate(counts)]
    choose = [[comb(m, i) for i in range(m + 1)] for m in range(max(counts) + 1)]
    table = [0] * (1 << n)
    reciprocal = {(0,) * n: 1}
    for m in product(*(range(c + 1) for c in counts)):
        if not any(m):
            continue
        total = 0
        for a in product(*(range(c + 1) for c in m)):
            if not any(a):
                continue
            mask = sum(row[i] for row, i in zip(parity, a))
            value = reciprocal[tuple(c-i for c, i in zip(m, a))]
            value *= prod(choose[c][i] for c, i in zip(m, a))
            total -= h[mask] * value
            if m == counts:
                table[mask] += value
        reciprocal[m] = total
    table[0] += reciprocal[counts]
    return table


def edge(k):
    """The three different entries (empty, one, both) for equal edge counts.

    A Stirling-type recurrence uses only linear storage.
    """
    if k < 1:
        raise ValueError("Expected at least one copy")
    # e^(a*x) (e^(2*x)-1)^j, a=0,2. Derivative advances the order.
    low, high = [1] + [0]*k, [1] + [0]*k
    for _ in range(k):
        for j in range(k, 0, -1):
            low[j] = 2*j*(low[j] + low[j-1])
            high[j] = (2*j+2)*high[j] + 2*j*high[j-1]
        low[0] = 0
        high[0] *= 2
    rows = [((a+b)//2, (b-a)//2) for a, b in zip(low, high)]
    return tuple(sum((row[i]*row[l]) >> j for j, row in enumerate(rows))
                 for i, l in [(0, 0), (0, 1), (1, 1)])
