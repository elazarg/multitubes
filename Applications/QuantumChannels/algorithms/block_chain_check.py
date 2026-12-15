"""Check the segment counts in the obstruction to the joined block columns."""

from collections import Counter

from reconnecting_paths_check import components, zero_pattern
from squarefree import _bits, _subsets
from squarefree_check import connected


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
        print(8*k+1, weight)
        assert weight == (3822 if k == 2 else -17147976288254199808)


if __name__ == "__main__":
    main()
