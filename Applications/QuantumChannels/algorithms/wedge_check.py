"""Exact binary checks for reducing stabilizer projections by edge deletion."""

from itertools import combinations, product
from random import Random


def basis(columns):
    """Binary echelon form retaining column coordinates."""
    pivots = {}
    for i, value in enumerate(columns):
        mask = 1 << i
        while value:
            j = value.bit_length()
            if j not in pivots:
                pivots[j] = value, mask
                break
            col, bits = pivots[j]
            value ^= col
            mask ^= bits
    return pivots


def express(pivots, value):
    mask = 0
    while value:
        j = value.bit_length()
        if j not in pivots:
            return None
        col, bits = pivots[j]
        value ^= col
        mask ^= bits
    return mask


def intersection(incidence, labels):
    """Return the common independent set and the two parts of the dual partition."""
    edges = set(range(len(labels)))
    forest = []
    while True:
        n = len(forest)
        first, second = (basis(c[e] for e in forest) for c in (incidence, labels))
        assert len(first) == len(second) == n
        arcs = [[] for _ in edges]
        queue, targets = [], set()
        for e in edges.difference(forest):
            x, y = express(first, incidence[e]), express(second, labels[e])
            if x is None:
                queue.append(e)
            if y is None:
                targets.add(e)
            for j, f in enumerate(forest):
                if x is None or x >> j & 1:
                    arcs[f].append(e)
                if y is None or y >> j & 1:
                    arcs[e].append(f)
        parent = dict.fromkeys(queue)
        for e in queue:
            if e in targets:
                new = set(forest)
                while e is not None:
                    new.symmetric_difference_update([e])
                    e = parent[e]
                assert len(new) == n + 1
                forest = sorted(new)
                break
            for f in arcs[e]:
                if f not in parent:
                    parent[f] = e
                    queue.append(f)
        else:
            return set(forest), edges.difference(parent), set(parent)


def check(edges, rows, r):
    def wedge(u, v):
        return sum((((u >> a & v >> b) ^ (u >> b & v >> a)) & 1) << j
                   for j, (a, b) in enumerate(combinations(range(r), 2)))

    incidence = [(1 << i) | (1 << j) for i, j in edges]
    labels = [wedge(rows[i], rows[j]) for i, j in edges]
    d = len(basis(labels))
    f, a, b = intersection(incidence, labels)
    assert len(basis(incidence[e] for e in a)) == len(f & a)
    assert len(basis(labels[e] for e in b)) == len(f & b)
    kept = f if len(f) == d else a | f
    bridges = f if len(f) == d else f & b
    assert len(basis(incidence[e] for e in kept)) == (
        len(bridges) + len(basis(incidence[e] for e in kept - bridges)))
    assert len(basis(incidence[e] for e in kept - bridges)) < max(1, d)
    forms = []
    # Request the r basis words and preserve one anticommuting site per conflict.
    constraints = []
    for x, y in combinations(range(r), 2):
        mask = 0
        for e, (i, j) in enumerate(edges):
            if ((rows[i] >> x & rows[j] >> y) ^ (rows[j] >> x & rows[i] >> y)) & 1:
                mask ^= incidence[e]
        if mask:
            bit = mask & -mask
            constraints.append((bit, x, y))
    columns = []
    for e, (i, j) in enumerate(edges):
        columns.append(sum(1 << k for k, (bit, x, y) in enumerate(constraints)
                           if incidence[e] & bit and
                           ((rows[i] >> x & rows[j] >> y) ^ (rows[j] >> x & rows[i] >> y)) & 1))
    target = (1 << len(constraints)) - 1
    choice = express(basis(columns), target)
    assert choice.bit_count() <= len(constraints)
    for e, col in enumerate(columns):
        if choice >> e & 1:
            target ^= col
    assert target == 0
    for graph in (range(len(edges)), kept):
        w = [0] * len(rows)
        z = [0] * len(rows)
        for e in graph:
            i, j = edges[e]
            w[i] ^= labels[e]
            w[j] ^= labels[e]
            z[i] ^= rows[j]
            z[j] ^= rows[i]
        assert w == [wedge(x, y) for x, y in zip(rows, z)]
        forms.append(w)
    span = basis(forms[1])
    assert all(express(span, w) is not None for w in forms[0])
    return len(f) < d, len(kept) < len(edges)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    counts = []
    pairs = list(product(range(2), range(2, 4)))
    for mask in range(16):
        graph = [e for i, e in enumerate(pairs) if mask >> i & 1]
        for row in product(range(8), repeat=4):
            counts.append(check(graph, row, 3))
    print(len(counts), 'labelled two-by-two instances')
    rng = Random(211)
    for _ in range(1000):
        r = rng.randrange(4, 10)
        n = rng.randrange(3, 11)
        graph = [e for e in product(range(n), range(n, 2*n)) if rng.randrange(2)]
        rows = [rng.randrange(1 << r) for _ in range(2*n)]
        counts.append(check(graph, rows, r))
    print('1000 larger instances through nine label coordinates')
    print(sum(x for x, y in counts), 'using the partition,',
          sum(y for x, y in counts), 'discarding edges')
