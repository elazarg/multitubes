"""Check squared spectral differences and the equality test with integers."""

from itertools import combinations

from reconnecting_paths_check import components
from squarefree import _bits, _subsets, _tables


def transform(values, full):
    for b in _bits(full):
        for s in range(full+1):
            if not s & b:
                u, v = values[s], values[s | b]
                values[s], values[s | b] = u+v, u-v
    return values


def check(graph):
    full = (1 << len(graph))-1
    odd, h, _ = _tables(graph)
    even = [h[s] if not s & odd[s] else 0 for s in range(full+1)]
    c = [1]
    for s in range(1, full+1):
        c.append(-sum(even[t]*c[s ^ t] for t in _subsets(s)))
    values = transform([even[s]*c[full ^ s] for s in range(full+1)], full)
    assert values[0] == 0

    # All signs at t_i = 1/(2n) are strictly positive by the triangle bound.
    scale = 2*len(graph)
    p = transform([v * scale**(full ^ s).bit_count() for s, v in enumerate(h)], full)
    assert min(p) > 0
    parts = list(components(graph, full))
    for x in range(1, full):
        common = full
        for i in _bits(x):
            common &= graph[i.bit_length()-1]
        for y in _subsets(full ^ x):
            if x > y:
                continue
            f = values[x | y]-values[x]-values[y]
            d = p[x | y]**2+p[0]**2-p[x]**2-p[y]**2
            assert d >= 0
            strict = bool(y & ~common)
            if not strict:
                def touches(part, side):
                    return any(graph[i.bit_length()-1] & side for i in _bits(part))

                strict = any(touches(part, x) and touches(part, y)
                             for part in components(graph, full ^ x ^ y))
            assert (d > 0) == strict
            if strict and all(part & (x | y) for part in parts):
                assert f >= 4
            else:
                assert f == 0


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for n in range(2, 7):
        edges = list(combinations(range(n), 2))
        count = 0
        for mask in range(1 << len(edges)):
            graph = [0]*n
            for b in _bits(mask):
                i, j = edges[b.bit_length()-1]
                graph[i] |= 1 << j
                graph[j] |= 1 << i
            # Assign the first vertex to the second colour.
            bipartite = any(all(not row & (side if side >> i & 1 else ~side)
                                for i, row in enumerate(graph))
                            for side in range(0, 1 << n, 2))
            count += int(bipartite)
            check(graph)
        print(n, 1 << len(edges), count, flush=True)


if __name__ == "__main__":
    main()
