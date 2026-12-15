"""Exact singleton transforms, contraction sums and mixed columns on three terminals."""

from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from math import prod

from mixed_colours_check import tables
from squarefree import _bits, _subsets, _tables


@cache
def reciprocals(graph):
    """Return b and all marked c tables at full support by direct division."""
    odd, h, b = _tables(graph)
    rows = [{0: 1}]
    for s in range(1, 1 << len(graph)):
        row = Counter()
        for t in _subsets(s):
            mark = odd[t] & t
            for a, w in rows[s ^ t].items():
                row[a | mark] -= h[t]*w
        rows.append(row)
    assert b[-1] == sum(rows[-1].values())
    return b[-1], rows[-1]


def check(starts, contacts):
    """Last sites form the independent set, with all marks on the base."""
    n = len(starts)
    full = (1 << len(contacts))-1
    base, marked = reciprocals(starts)
    size = 1 << n
    direct = {}
    for s in range(full+1):
        g = list(starts)
        for i in _bits(s):
            edges = contacts[i.bit_length()-1]
            for j in _bits(edges):
                g[j.bit_length()-1] |= 1 << len(g)
            g.append(edges)
        b, c = reciprocals(tuple(g))
        direct[s] = [b, *(c[a] for a in range(size))]
    count = 0
    for s in range(full+1):
        # Keep exactly s as sites contracted onto the base.
        sums = [0]*(size+1)
        lists = [list(_bits(contacts[i.bit_length()-1])) for i in _bits(s)]
        for choice in product(*(range(1, len(v)) for v in lists)):
            graph = list(starts)
            for k, v in zip(choice, lists, strict=True):
                for j in v[:k]:
                    graph[j.bit_length()-1] ^= v[k]
                    graph[v[k].bit_length()-1] ^= j
            b, c = reciprocals(tuple(graph))
            sums[0] += (1 << s.bit_count())*b
            for a in range(size):
                sums[a+1] += c[a]
        factor = prod(len(v)-1 for v in lists)
        for a, total in enumerate(sums):
            scale = 2 if a == 0 else 1
            value = sum((-(1+scale))**(s ^ u).bit_count()*direct[u][a]
                        for u in (0, *_subsets(s)))
            assert total == value >= 0
            if not any(starts):
                old = base if a == 0 else marked[a-1]
                assert value >= factor*scale**s.bit_count()*old
            count += 1
    return count


def three(sizes):
    """Build all mixed terms and verify the rows by direct reciprocal convolution."""
    graph = [0]*3
    groups = {}
    for kind, size in zip((6, 5, 3, 7), sizes, strict=True):
        groups[kind] = ((1 << size)-1) << len(graph)
        for i in _bits(kind):
            graph[i.bit_length()-1] |= groups[kind]
        graph.extend([kind]*size)
    odd, h, c = tables(tuple(graph))
    full = len(c)-1
    target = {s: h[s]*c[full ^ s] for s in _subsets(full) if h[s] and s & 7 and s >> 3}
    total = Counter()
    count = 0

    def split(x, y):
        assert x in target and y in target and x | y in target
        assert (x & y) in (x & 7, x & ~7) and x & y
        assert not (odd[x ^ y] & (x | y))
        total[x | y] -= 1
        total[x] += 1
        total[y] += 1

    for s in target:
        if s & 7 != 7:
            continue
        if target[s] == 1:
            total[s] += 1
            continue
        assert target[s] == -1
        tail = s & ~7
        for pair in (3, 5, 6):
            f = tail & groups[pair]
            if f:
                tail ^= f
                if tail:
                    split(7 | f, 7 | tail)
                split(pair | f, (7 ^ pair) | f)
        assert not tail
    for s, w in target.items():
        if (s & 7).bit_count() == 2:
            assert total[s] <= w
            total[s] = w
    for i in (1, 2, 4):
        sites = groups[7 ^ i]
        den = 1 << sites.bit_count()
        rest = {s: target[i | s]-total[i | s] for s in _subsets(sites)}
        numer = Counter()
        for x in _subsets(sites):
            weight = 2*sum(v for s, v in rest.items() if (s & x).bit_count() % 2)
            assert weight >= 0
            count += 1
            for s in rest:
                numer[s] -= weight*(-1)**(s & x).bit_count()
        for s in rest:
            assert numer[s] == den*rest[s]
            total[i | s] += numer[s]//den
    assert dict(total) == target
    return count


def obstruction():
    graph = (248, 376, 384, 3, 3, 3, 3, 5, 6)
    _, h, _ = tables(graph)
    data = {(4, 1): 48, (4, 2): 16, (3, 2): 3, (7, 2): 1}
    a = {s: data.get((s & 7, (s >> 3).bit_count()), 0) if s < 128 else 0
         for s in range(512) if s & 7 and s >> 3 and h[s]}
    for t in a:
        for s in a:
            if t & s != t or not a[s]:
                continue
            for order in permutations(_bits(s ^ t)):
                u, cost = t, 1
                for i in order:
                    cost *= 1+(graph[i.bit_length()-1] & ~u).bit_count()
                    u |= i
                assert a[t] >= cost*a[s]
    assert sum(h[s]*w for s, w in a.items() if s & 4 and s & 8) == -3


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    obstruction()
    tests = 0
    for n in range(1, 5):
        edges = list(combinations(range(n), 2))
        for mask in range(1 << len(edges)):
            background = [0]*n
            for k, (i, j) in enumerate(edges):
                if mask >> k & 1:
                    background[i] |= 1 << j
                    background[j] |= 1 << i
            for row in product(range(1, 1 << n), repeat=min(3, 6-n)):
                if tuple(sorted(row)) == row:
                    tests += check(tuple(background), row)
            reciprocals.cache_clear()
    print(tests, "transform coefficients", flush=True)
    cases = [v for v in product(range(8), repeat=4)
             if v[0] >= v[1] >= v[2] and sum(v) <= 7]
    print(len(cases), "graphs,", sum(three(v) for v in cases), "Fourier weights")
