"""Test the partition reduction by direct integer certificates and a second enumeration."""

from collections import Counter
from itertools import combinations
from math import factorial, prod
from subprocess import PIPE, Popen
from sys import argv

from replica_check import search
from squarefree import _basis, _tables
from squarefree_check import blocks


def check_terms(row, g, odd, h, basis):
    """Read signed row weights, reconstruct all stabilizer coefficients including identity."""
    target = {0: sum(row.values())}
    target.update((s, -h[s]*row[s]) for s in sorted(row))
    terms = search(target, basis, odd)
    total = [0]*len(h)
    for weight, col in terms:
        assert type(weight) is int and weight > 0
        span = {0: 1}
        for s, sign in col.items():
            assert sign in (-1, 1) and 0 <= s < len(h)
            total[s] += sign*weight
            if s not in span:
                for t in span:
                    assert all(not ((s >> i & 1)*(v & t).bit_count()
                                    ^ (t >> i & 1)*(v & s).bit_count()) % 2
                               for i, v in enumerate(g))
                span.update({s ^ t: sign*w for t, w in span.items()})
        assert span == col and sum(h[s]*sign for s, sign in col.items()) == 0
    assert total == [target.get(i, 0) for i in range(len(h))]
    return len(terms)


def partitions(n):
    """Insert vertices in order into any available part or start a new part."""
    if n == 0:
        yield ()
        return
    x = 1 << (n-1)
    for p in partitions(n-1):
        yield p + (x,)
        for i, s in enumerate(p):
            yield p[:i] + (s+x,) + p[i+1:]


def orientation_sum(group, g, h):
    """Sum sink products independently, using all linear orders to orient the edges."""
    from itertools import permutations
    from squarefree_check import connected
    total = Counter()
    for p in group:
        if not all(connected(g, s) for s in p):
            continue
        edges = [(s, t) for s, t in combinations(p, 2)
                 if any(u & t for i, u in enumerate(g) if s >> i & 1)]
        directions = set()
        for order in permutations(p):
            position = {s: i for i, s in enumerate(order)}
            directions.add(tuple(s if position[s] < position[t] else t for s, t in edges))
        for tails in directions:
            col = {0: prod(-h[s] for s in p)}
            for s in p.difference(tails):
                col.update({s | t: -h[s]*v for t, v in col.items()})
            total.update(col)
    return total


def audit(g, rows, expected):
    """Compute components by explicit graph traversal. Also recover Q and every replica."""
    n = len(g)
    full = (1 << n)-1
    graph = {frozenset(p): [] for p in partitions(n)}
    assert len(graph) == expected
    sign = []
    for s in range(full+1):
        e = sum((s & v).bit_count() for i, v in enumerate(g) if s >> i & 1)//2
        sign.append((-1)**(s.bit_count()+e))
    odd = [sum(1 << i for i, v in enumerate(g) if (s & v).bit_count() % 2)
           for s in range(full+1)]
    for p, adj in graph.items():
        for a, b in combinations(p, 2):
            if not (a & odd[b] or b & odd[a]):
                q = (p - {a, b}) | {a | b}
                adj.append(q)
                graph[q].append(p)
    count = 0
    selected = []
    left = set(graph)
    replicas = {}
    while left:
        count += 1
        group = [left.pop()]
        for p in group:
            for q in graph[p]:
                if q in left:
                    group.append(q)
                    left.remove(q)
        row = Counter()
        label = sum(s & odd[s] for s in group[0])
        for p in group:
            assert sum(s & odd[s] for s in p) == label
            c = factorial(len(p)-1)*prod(-sign[s] for s in p)
            for s in p:
                row[s] += c
        if n <= 7:
            target = Counter({s: -sign[s]*v for s, v in row.items()})
            target[0] = sum(row.values())
            assert orientation_sum(group, g, sign) == target
        total = replicas.setdefault(label, Counter())
        for s, v in row.items():
            total[s] -= sign[s]*v
            total[0] += v
        if all(any(s >> i & s >> j & 1 for s in row)
               for i, j in combinations(range(n), 2)):
            selected.append(sorted(row.items()))
    assert sorted(selected) == sorted(sorted(row.items()) for row in rows)
    from replica_check import refined_tables
    for label, target in refined_tables(g, odd, sign):
        assert replicas.pop(label) == Counter(target)
    assert not replicas
    return count


def run(binary, n):
    counts = [0]*4
    with Popen([binary, str(n)], text=True, stdin=PIPE, stdout=PIPE) as process:
        for g in blocks(n):
            print(*g, file=process.stdin, flush=True)
            count, k, size = map(int, process.stdout.readline().split())
            assert size == (15, 52, 203, 877, 4140, 21147, 115975)[n-4]
            assert 0 < k <= count <= size
            odd, sign, _ = _tables(g)
            basis = _basis(g, odd, sign)
            rows = []
            for _ in range(k):
                line = list(map(int, process.stdout.readline().split()))
                row = dict(zip(line[1::2], line[2::2], strict=True))
                assert len(row) == line[0] and all(0 < s < 1 << n for s in row)
                rows.append(row)
                counts[3] += check_terms(row, g, odd, sign, basis)
            if n <= 8:
                assert audit(g, rows, size) == count
            counts[0] += 1
            counts[1] += count
            counts[2] += k
        process.stdin.close()
        assert process.stdout.read() == '' and process.wait() == 0
    assert counts[0] == (1, 1, 5, 8, 42, 146, 956)[n-4]
    print(n, *counts, flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    print('Order, blocks, classes, classes covering every pair, verified terms')
    for order in range(4, 11):
        run(argv[1], order)
