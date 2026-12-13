"""Reconstruct five-terminal degree-two examples without series or parity compression."""

from functools import cache

from squarefree import _bits, _subsets, _tables
from squarefree_check import verify


def check(right):
    assert all(0 < r < 32 and r.bit_count() == 2 for r in right)
    adj = tuple(sum(32 << j for j, e in enumerate(right) if e >> i & 1)
                for i in range(5)) + right
    odd, sign, reciprocal = _tables(adj)

    @cache
    def column(t):
        if not t:
            return {0: 1}
        part = t & -t
        while True:
            rest = t ^ part
            for i in _bits(part):
                part |= adj[i.bit_length()-1] & t
            if not part & rest:
                break
        if rest:
            return {x | y: v*w for x, v in column(part).items()
                    for y, w in column(rest).items()}
        classes = {}
        for i in _bits(t & ~31):
            r = adj[i.bit_length()-1]
            if r & t == r:
                classes[r] = classes.get(r, 0) | i
        group = {0: 1, t: 1}
        choices = [r for r, mask in classes.items() if mask.bit_count() % 2 == 0]
        if choices:
            side = classes[min(choices)]
        else:
            # Enumerate all Eulerian subsets, testing the degree at each terminal.
            edges = sorted(classes)
            options = []
            for s in _subsets((1 << len(edges))-1):
                chosen = [edges[j] for j in range(len(edges)) if s >> j & 1]
                if all(sum(bool(e & i) for e in chosen) in (0, 2) for i in _bits(31)):
                    options.append(((4, 5, 3).index(len(chosen)), s, chosen))
            if not options:
                assert sign[t] == -1
                return group
            side = sum(classes[e] for e in min(options)[2])
        group[side] = group[t ^ side] = -sign[side]
        return group

    values = reciprocal[::-1]
    for t in range(len(values)-1, 0, -1):
        if values[t]:
            for u, v in column(t).items():
                if t != u:
                    values[u] -= v*values[t]
    assert values[0] == 0
    terms = []
    counts = [0, 0]
    for t in range(len(values)-1, 0, -1):
        if values[t] >= 0:
            continue
        if t & 31:
            candidates = [t ^ i for i in _bits(t & 31) if not adj[i.bit_length()-1] & t]
            parent = max(candidates, key=values.__getitem__)
        else:
            assert values[t] == -2 * right.count(9)
            assert odd[t] == 0
            parent = t ^ (t & -t)
        counts[bool(t & 31)] += 1
        assert values[parent] >= -2*values[t]
        group = column(t).copy()
        for u, v in column(parent).items():
            assert group[u] == v
        for u in group:
            if u & (t ^ parent):
                group[u] *= -1
        terms.append((-values[t], group))
        values[parent] += 2*values[t]
        values[t] = 0
    terms.extend((v, column(s)) for s, v in enumerate(values) if v)
    verify(adj, terms)
    print(right, counts, flush=True)
    return counts


def main():
    if not __debug__:
        raise SystemExit("Enable assertions.")
    pairs = tuple(r for r in range(32) if r.bit_count() == 2)
    examples = (pairs, (3, 5, 6, 9, 17, 24), (3, 3, 3, 5, 6, 9, 17, 24),
                (3, 5, 6, 9, 9, 17, 24), (3, 5, 6, 9, 10, 17, 18, 24))
    assert [check(graph) for graph in examples] == [[0, 20], [1, 0], [1, 0], [1, 0], [0, 1]]


if __name__ == "__main__":
    main()
