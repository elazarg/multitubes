"""Check the segment counts in the obstruction to the joined block columns."""

from collections import Counter
from functools import cache
from math import prod

from reconnecting_paths_check import components, zero_pattern
from squarefree import _bits, _subsets
from squarefree_check import connected


def chain(segment, k):
    """Glue the terminal of each segment to the first terminal of the next."""
    graph = []
    for j in range(k):
        idx = list(range(len(graph), len(graph)+9))
        if j:
            idx[1] = graph_end
            idx[2:] = [x-1 for x in idx[2:]]
        graph.extend([0]*(8 if j else 9))
        for i, row in enumerate(segment):
            graph[idx[i]] |= sum(1 << idx[t] for t in range(9) if row >> t & 1)
        graph_end = idx[8]
    for i in (1, graph_end):
        graph[i] |= 1 << len(graph)
    graph.append(2 | (1 << graph_end))
    return tuple(graph)


def direct(graph):
    """Compute the singleton weight from even selections without segment data."""
    root = 1 << (len(graph)-1)
    full = 2*root-1
    odd = [0]
    even = set()
    for s in range(1, full+1):
        bit = s & -s
        odd.append(odd[s ^ bit] ^ graph[bit.bit_length()-1])
        if not s & odd[s]:
            even.add(s)

    @cache
    def reciprocal(mask):
        if not mask:
            return 1
        parts = list(components(graph, mask))
        if len(parts) > 1:
            return prod(reciprocal(part) for part in parts)
        return -sum((-1) ** t.bit_count()*reciprocal(mask ^ t)
                    for t in _subsets(mask) if t in even)

    total = 0
    for s in even:
        if not s & root:
            continue
        component = next(t for t in components(graph, s) if t & root)
        block = component
        if component != root:
            for i in _bits(component ^ root):
                for part in components(graph, component ^ i):
                    if not part & root:
                        block &= ~part
            if block.bit_count() % 2:
                continue
        total += (-1) ** (s ^ root).bit_count()*reciprocal(full ^ s)
    return total


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    # Left vertices p,u,q. Right neighbourhoods pu,pu,pu,pu,pq,puq.
    graph = (504, 376, 384, 3, 3, 3, 3, 5, 7)
    full = 511
    ends = 2 | 256
    h, inverse, g = zero_pattern(graph)
    sep = sum(g[t] * g[full ^ t] for t in _subsets(full) if t & ends == 2)
    assert (g[full], sep) == (40, 56)

    counts = Counter()
    for t in _subsets(full):
        if t & ends != ends or not connected(graph, t):
            continue
        degrees = {i: (t & graph[i.bit_length()-1]).bit_count() for i in _bits(t)}
        if sum(i for i, deg in degrees.items() if deg % 2) != ends:
            continue
        away = full ^ t
        core = t
        for i in degrees:
            away &= ~graph[i.bit_length()-1]
            for part in components(graph, t ^ i):
                if not part & ends:
                    core &= ~part
        d = inverse[full ^ t] + sum(h[x]*inverse[full ^ t ^ x] for x in _subsets(away))
        counts[t, core, d] += 1
        assert (sum(degrees.values()) // 2 - t.bit_count() + 1) % 2 == (t != ends)
    assert counts[ends, ends, 48] == counts[391, ends, 1] == 1
    assert sum(n for (t, core, d), n in counts.items() if t == core and d == 1) == 7
    assert sum(counts.values()) == 9
    for k in (2, 12):
        kept = 40**k + k*56*40**(k-1)
        weight = kept - (40**k + 54**k)//2
        joined = chain(graph, k)
        assert len(joined) == 8*k+2
        vertices = (1 << len(joined))-1
        assert all(connected(joined, vertices ^ i) for i in _bits(vertices))
        if k == 2:
            assert weight == direct(joined)
        print(len(joined), weight)
        assert weight == (3822 if k == 2 else -17147976288254199808)


if __name__ == "__main__":
    main()
