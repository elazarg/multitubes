"""Lift one set of missed edges at a time and verify the Pauli columns exactly."""

from collections import Counter, defaultdict
from functools import cache

from replica_check import refined_tables
from squarefree import _subsets, _tables
from squarefree_check import blocks


def check(graph, left, certificates=None):
    odd, sign, reciprocal = _tables(graph)
    full = len(odd) - 1
    degree = sum(1 << i for i, row in enumerate(graph) if row.bit_count() % 2)

    @cache
    def neighbours(s):
        if not s:
            return 0
        v = s & -s
        return graph[v.bit_length() - 1] | neighbours(s ^ v)

    def missed(s):
        u = full ^ s
        return u & neighbours(u)

    groups = defaultdict(set)
    for s in range(1, full + 1):
        groups[missed(s), s & odd[s]].add(s)
    counts = Counter(graphs=1)
    targets = {}
    for (b, a), group in groups.items():
        counts["groups"] += 1
        columns = []

        @cache
        def generators(s):
            pool = full & ~(degree | neighbours(full ^ s))
            return tuple(d for side in (left, full ^ left) for d in _subsets(pool & side)
                         if d != side and not odd[d])

        def shift(s):
            space = {0}
            for d in generators(s):
                space.update([x ^ d for x in space])
            return space

        def escape(s):
            return next((d ^ e for d in generators(s) for e in generators(s)
                         if neighbours(d) & e), None)

        def cancel(d):
            # Supply +W_d if the negative side of a transfer is prescribed.
            if missed(d) != b:
                return
            assert not odd[d] and not d & degree and not b
            l, r = d & left, d & ~left
            if l and r:
                columns.append((d, l))
                assert missed(l) and missed(r)
            else:
                i = d & -d
                assert d != i and missed(i) and missed(d ^ i)
                columns.append((d, i))

        def transfer(s, d):
            assert d and d != s
            columns.append((s, d))
            cancel(d)

        pending = group.copy()
        while pending:
            s = min(pending)
            space = shift(s)
            bad = escape(s)
            if bad is not None:
                pending.remove(s)
                counts["escape"] += 1
                if sign[s] < 0:
                    columns.append((0, s))
                elif bad == s:
                    cancel(s)
                else:
                    transfer(s, bad)
                continue
            orbit = {s ^ d for d in space}
            assert orbit <= group and all(shift(t) >= space for t in orbit)
            larger = next((t for t in sorted(orbit) if shift(t) != space), None)
            if larger is not None:
                pending.remove(s)
                counts["larger"] += 1
                bad = escape(larger)
                assert bad
                if sign[s] < 0:
                    columns.append((0, s))
                else:
                    transfer(s, s ^ larger)
                    if bad == larger:
                        cancel(larger)
                    else:
                        transfer(larger, bad)
                continue
            assert orbit <= pending
            pending -= orbit
            m = min(orbit, key=lambda t: (t.bit_count(), t))
            flip = next((d for d in space if d.bit_count() % 2), None)
            if flip:
                counts["paired"] += len(orbit) // 2
                for t in sorted(orbit):
                    if sign[t] > 0:
                        assert sign[t ^ flip] < 0
                        transfer(t, flip)
            elif sign[m] < 0:
                counts["negative"] += len(orbit)
                columns.extend((0, t) for t in sorted(orbit))
            else:
                counts["split"] += len(orbit)
                x = next(x for x in _subsets(m) if x != m and
                         not x & odd[m ^ x] and not (m ^ x) & odd[x])
                if missed(x) == b or missed(m ^ x) == b:
                    assert m == full and len(orbit) == 1
                    cancel(x)
                    cancel(m ^ x)
                for t in sorted(orbit):
                    if t != m:
                        transfer(t, t ^ m)
                    columns.append((m, x))

        # A pair (s,d) denotes (I+W_s)(I-W_d), omitting the first factor at s=0.
        counts["columns"] += len(columns)
        counts["selections"] += len(group)
        assert 0 < len(columns) <= 4 * len(group)
        total = Counter()
        for s, d in columns:
            assert d and s != d and s & odd[d] == d & odd[s]
            assert sign[s ^ d] == sign[s] * sign[d]
            entries = [(0, 1), (d, -1)]
            if s:
                entries.extend([(s, 1), (s ^ d, -1)])
            assert sum(value for _, value in entries) == 0
            for t, value in entries:
                assert not t & b and not t & (odd[t] ^ a)
                assert missed(t) & b == b
                if missed(t) == b:
                    total[t] += sign[t] * value
        assert total == Counter(group)
        if certificates is not None:
            certificates[b, a] = tuple(columns)
        for t in total:
            assert not total[t] or reciprocal[full ^ t] == reciprocal[b]
        for t in group:
            targets[t] = (a, b, total[t])

    # Test the residual criterion on the ordinary table, without restricting axes.
    layers = defaultdict(set)
    for t in targets:
        layers[missed(t)].add(t)
    for b, layer in layers.items():
        if not b:
            continue
        pool = full ^ b
        pending = layer.copy()
        while pending:
            seed = min(pending)
            pending.remove(seed)
            component = {seed}
            queue = [seed]
            free = False
            while queue:
                x = queue.pop()
                for y in _subsets(pool):
                    if x == y or x & odd[y] != y & odd[x]:
                        continue
                    if y in layer:
                        assert (x ^ y) not in layer
                        if y in pending:
                            queue.append(y)
                            component.add(y)
                            pending.remove(y)
                    elif (x ^ y) not in layer:
                        free = True
            counts["free" if free else "constrained"] += 1
            assert free or sum(sign[t] for t in component) <= 0

    # Independently compare with the inverse of every replica denominator.
    if len(graph) <= 8:
        for mask, row in refined_tables(graph, odd, sign):
            for t, (a, b, value) in targets.items():
                c = 0
                if mask & ~b == a:
                    # Compute c_mask(B) by the two-copy Walsh formula.
                    c = sum((-1) ** (mask & j).bit_count() * reciprocal[j] * reciprocal[b ^ j]
                            for j in (0, *_subsets(b))) // (1 << b.bit_count())
                assert value * c == row.get(t, 0)
                counts["replica entries"] += 1
    return counts


def connected_examples():
    """Include bridges, leaves and several blocks in the same graph."""
    for n in range(3, 10):
        yield tuple(((1 << i) * 2 | (1 << i) // 2) & ((1 << n) - 1)
                    for i in range(n)), sum(1 << i for i in range(0, n, 2))
        yield (((1 << n) - 2,) + (1,) * (n - 1)), 1
    yield (60, 12, 3, 3, 65, 65, 48), 67


if __name__ == "__main__":
    total = Counter()
    for n in range(2, 10):
        samples = [(2, 1)] if n == 2 else blocks(n)
        for g in samples:
            p = next(i for i, row in enumerate(g) if row & 1)
            total.update(check(g, (1 << p) - 1))
        print(n, dict(total), flush=True)
    for g, side in connected_examples():
        total.update(check(g, side))
    print("Total", dict(total))

    trace = [2, 4]
    for n in range(2, 13):
        trace.append(4 * trace[-1] - 2 * trace[-2])
        if n >= 4 and not n % 2:
            cycle = tuple(1 << ((i - 1) % n) | 1 << ((i + 1) % n) for i in range(n))
            _, _, b = _tables(cycle)
            assert b[-1] == 3**n - 2**(n + 1)
            assert sum(b) == trace[n] - 2**(n + 1)
            print("Cycle", n, "identity", b[-1], "sum", sum(b))
