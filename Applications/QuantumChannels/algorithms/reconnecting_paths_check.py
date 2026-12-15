"""Integer checks of the reconnection and complete bipartite formulas."""

from math import prod

from squarefree import _bits, _subsets, _tables
from squarefree_check import blocks


def components(graph, mask):
    while mask:
        part = mask & -mask
        while True:
            old = part
            for bit in _bits(old):
                part |= mask & graph[bit.bit_length() - 1]
            if part == old:
                break
        mask ^= part
        yield part


def series(poly):
    """Reciprocal and negative logarithm of a squarefree polynomial."""
    inverse, logarithm = {0: 1}, {0: 0}
    assert poly[0] == 1
    for s in sorted(poly)[1:]:
        root = s & -s
        inverse[s] = logarithm[s] = 0
        for t in _subsets(s):
            if poly[t]:
                v = -poly[t] * inverse[s ^ t]
                inverse[s] += v
                if root & t:
                    logarithm[s] += v
    return inverse, logarithm


def zero_pattern(graph):
    odd, signs, _ = _tables(graph)
    poly = {s: 0 if odd[s] & s else signs[s] for s in range(len(signs))}
    c, log = series(poly)
    assert min(log.values()) == 0
    return poly, c, log


def restricted(graph, outside, tags):
    """Tags equal zero on untouched vertices and -1 on excluded ones."""
    def weight(part):
        ends = [i for i in range(len(graph)) if part >> i & 1 and tags[i]]
        if any(tags[i] == -1 for i in ends):
            return 0
        if not ends and part.bit_count() == 1:
            return -1
        if ends and (len(ends) != 2 or tags[ends[0]] != tags[ends[1]]):
            return 0
        if any((row & part).bit_count() != 2 - (i in ends)
               for i, row in enumerate(graph) if part >> i & 1):
            return 0
        return -1 if ends else 1

    return {s: prod(weight(p) for p in components(graph, s))
            for s in (0, *_subsets(outside))}


def check_paths(graph):
    assert max(row.bit_count() for row in graph) <= 3
    full = (1 << len(graph)) - 1
    poly, c, log = zero_pattern(graph)
    total = [0] * (full + 1)
    count = 0
    for s in poly:
        if not poly[s]:
            continue
        count += 1
        single = 0
        column = {0: 1}
        for part in components(graph, s):
            if part.bit_count() == 1:
                single |= part
                factor = {0: 1, part: 1}
            else:
                factor = {bit: 1 for bit in _bits(part)}
                factor.update({0: part.bit_count() - 1, part: 1})
            column = {x | y: a * b for x, a in column.items() for y, b in factor.items()}

        tags = [t if t.bit_count() <= 1 and not t & ~single else -1
                for row in graph for t in [row & s]]
        u = full ^ s
        small = restricted(graph, u, tags)
        _, sublog = series(small)
        assert all(0 <= value <= log[t] for t, value in sublog.items())
        weight = sum(v * c[u ^ t] for t, v in small.items())
        assert weight >= 0
        for t, value in column.items():
            total[t] += weight * value
    assert total == [c[full ^ s] if poly[s] else 0 for s in poly]
    return count


def check_complete(m, n):
    left, full = (1 << m) - 1, (1 << (m + n)) - 1
    right = full ^ left
    poly, c, log = zero_pattern((right,) * m + (left,) * n)
    total = [0] * (full + 1)
    for s in _subsets(full):
        if not poly[s]:
            continue
        u = full ^ s
        if s & left and s & right:
            column = {0: 1, s: 1, s & left: -1, s & right: -1}
            weight = c[u]
        else:
            same = (left if s & left else right) ^ s
            column = {0: 1, **{t: 1 for t in _subsets(s)}}
            weight = 0
            for t in (0, *_subsets(u)):
                if not t & ~same:
                    weight += (-1) ** t.bit_count() * c[u ^ t]
                elif not (t & ~same).bit_count() % 2 and not (s | t).bit_count() % 2:
                    weight += (-1) ** s.bit_count() * c[u ^ t]
            if s.bit_count() % 2:
                assert weight == log[u | (s & -s)]
        assert weight >= 0
        for t, value in column.items():
            total[t] += weight * value
    assert total == [c[full ^ s] if poly[s] else 0 for s in poly]


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for n in range(4, 11):
        counts = [check_paths(graph) for graph in blocks(n)
                  if max(row.bit_count() for row in graph) <= 3]
        print(n, len(counts), sum(counts), flush=True)
    prism = tuple(1 << (i ^ 1) | 1 << ((i + 2) % 12) | 1 << ((i - 2) % 12)
                  for i in range(12))
    print("Hexagonal prism", check_paths(prism), flush=True)
    count = 0
    for n in range(2, 13):
        for m in range(1, n // 2 + 1):
            check_complete(m, n - m)
            count += 1
    print("Complete bipartite graphs", count)
    graph = (56, 88, 96, 3, 3, 5, 6)
    _, _, log = zero_pattern(graph)
    _, sublog = series(restricted(graph, 127, [1, 0, 1, 0, 0, 0, 0]))
    assert (log[127], sublog[127]) == (8, 9)
    print("Degree-three endpoint", log[127], sublog[127])


if __name__ == "__main__":
    main()
