"""Match each missed-edge layer together with all immediate successors, replica by replica."""

from collections import Counter, defaultdict, deque
from functools import cache

from missed_edges_check import check as layer_check
from replica_check import refined_tables
from squarefree import _subsets, _tables
from squarefree_check import blocks


def check(graph, left, covers_only=False):
    odd, sign, reciprocal = _tables(graph)
    full = len(odd) - 1
    certificates = {}
    layer_check(graph, left, certificates)
    counts = Counter(graphs=1)

    @cache
    def missed(s):
        return sum(1 << i for i, row in enumerate(graph)
                   if not (s >> i) & 1 and row & ~s)

    layers = defaultdict(list)
    for s in range(1, full + 1):
        layers[missed(s)].append(s)

    # Obtain the immediate successors from the inclusion order alone.
    successors = {}
    for b in layers:
        if b and covers_only:
            continue
        next_sets = []
        for c in sorted(layers, key=int.bit_count):
            if b != c and b & c == b and not any(d & c == d for d in next_sets):
                next_sets.append(c)
                extra = c ^ b
                if extra.bit_count() > 1:
                    assert extra.bit_count() == 2
                    assert all(not row & b for i, row in enumerate(graph) if extra & (1 << i))
        successors[b] = next_sets

    def terms(s, d, a, b):
        """Verify and expand a column in signed coordinates."""
        assert d and s != d and s & odd[d] == d & odd[s]
        assert sign[s ^ d] == sign[s] * sign[d]
        col = {0: 1, d: -1}
        if s:
            col.update({s: 1, s ^ d: -1})
        assert sum(col.values()) == 0
        for t in col:
            assert not t & b and not t & (odd[t] ^ a)
        return col.items()

    @cache
    def moves(x, c, mask):
        """List possible transfers, including a final move outside the layer."""
        out = []
        for d in _subsets(full ^ c):
            if x == d or x & odd[d] != d & odd[x] or d & (odd[d] ^ mask):
                continue
            if missed(d) == c:
                continue
            y = x ^ d
            if missed(y) != c:
                return [y]
            out.append(y)
        return out

    def route(a, c, residual):
        """Send each excess to a deficit or a marked vertex along a shortest path."""
        for x in layers[c]:
            while residual[x] > 0:
                parent = {x: None}
                queue = deque([x])
                while queue:
                    t = queue.popleft()
                    if missed(t) != c or residual[t] < 0:
                        break
                    for y in moves(t, c, a & ~c):
                        if y not in parent:
                            parent[y] = t
                            queue.append(y)
                else:
                    raise AssertionError((graph, a, c, x, residual))
                w = min(residual[x], -residual[t]) if missed(t) == c else residual[x]
                residual[x] -= w
                if missed(t) == c:
                    residual[t] += w
                while parent[t] is not None:
                    yield w, parent[t], t ^ parent[t]
                    t = parent[t]
        for t in layers[c]:
            if residual[t]:
                assert residual[t] < 0
                yield -residual[t], 0, t

    mass = 0
    combined = Counter()

    def cover_tables():
        # At the covers and the next layers the reciprocal uses at most one edge.
        rows = defaultdict(dict)
        for b in [0, *successors[0]]:
            for t in layers[b]:
                a = t & odd[t]
                rows[a][t] = 2 if b else 1
                if b:
                    rows[a | b][t] = 1
        return rows.items()

    tables = cover_tables() if covers_only else refined_tables(graph, odd, sign)
    for a, row in tables:
        target = Counter({t: sign[t] * v for t, v in row.items() if v})
        active = {missed(t) for t in target if t}
        for b in active & successors.keys():
            if not successors[b]:
                continue
            counts["starts"] += 1
            total = Counter()
            weight = next(abs(target[t]) for t in layers[b] if target[t])
            for s, d in certificates[b, a & ~b]:
                if not b:
                    mass += weight
                for t, value in terms(s, d, a, b):
                    total[t] += weight * value
                counts["columns"] += 1
            assert all(total[t] == target[t] for t in layers[b])
            for c in successors[b]:
                if c not in active and not any(total[t] for t in layers[c]):
                    continue
                counts["extensions"] += 1
                if any(total[t] for t in layers[c]):
                    counts["charged vertices" if (c ^ b).bit_count() == 1 else "charged edges"] += 1
                residual = {t: target[t] - total[t] for t in layers[c]}
                for w, s, d in route(a, c, residual):
                    if not b:
                        mass += w
                    assert type(w) is int and w > 0
                    for t, value in terms(s, d, a, c):
                        total[t] += w * value
                    counts["columns"] += 1
            if not b:
                combined.update(total)
            for c in [b, *successors[b]]:
                for t in layers[c]:
                    assert total[t] == target[t]
                    counts["entries"] += 1
    # Also verify replicas without a cover term, starting from the successor itself.
    for a, row in cover_tables():
        if any(not missed(t) for t in row):
            continue
        for b in {missed(t) for t in row}:
            total = Counter()
            weight = next(row[t] for t in layers[b] if t in row)
            for s, d in certificates[b, a & ~b]:
                mass += weight
                for t, value in terms(s, d, a, b):
                    total[t] += value * weight
                counts["columns"] += 1
            assert all(total[t] * sign[t] == row.get(t, 0) for t in layers[b])
            counts["extra layers"] += 1
            combined.update(total)
    assert combined[0] == mass <= reciprocal[-1]
    # Pad the identity coefficient with the single-generator column at vertex zero.
    assert missed(1).bit_count() > 2
    combined[1] -= reciprocal[-1] - mass
    combined[0] = reciprocal[-1]
    assert sum(combined.values()) == 0
    for b in [0, *successors[0]]:
        for t in layers[b]:
            assert combined[t] * sign[t] == reciprocal[full ^ t]
    counts["total weight"] = mass
    counts["total identity"] = reciprocal[-1]
    return counts


if __name__ == "__main__":
    total = Counter()
    for n in range(4, 9):
        for graph in blocks(n):
            p = next(i for i, row in enumerate(graph) if row & 1)
            total.update(check(graph, (1 << p) - 1))
        print(n, dict(total), flush=True)
    n = 12
    cycle = tuple(1 << ((i - 1) % n) | 1 << ((i + 1) % n) for i in range(n))
    print("12-cycle", dict(check(cycle, sum(1 << i for i in range(0, n, 2)), True)))
