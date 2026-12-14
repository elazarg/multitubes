"""Check both orientations, the edge identity and exact Pauli certificates."""

from incidence_split_check import tables, times
from mark_choice_check import certify, components, relabel
from odd_parity_check import insert
from shared_branches_check import transpose_spectrum
from squarefree import _bits, _tables
from squarefree_check import blocks


def extra(g, v, i):
    """Can the cut switch just the head i?"""
    full = (1 << len(g))-1
    for j in range(len(g)):
        if j != v and g[i] >> j & 1:
            if not any(not (u >> i & 1) and u & g[v] == u & g[j]
                       for u in components(g, full ^ (1 << v) ^ (1 << j))):
                return False
    return True


def parallel(g, v, i):
    return all(g[k].bit_count() == 2 and (g[k] >> v & 1 or g[k] >> i & 1)
               for k in range(len(g)) if k not in (v, i))


def oriented(g, v, i):
    """Move i,v to the last two positions and extract the edge coefficient."""
    h, contacts = relabel(g, v)
    j = i-int(i > v)
    old, d = relabel(h, j)
    a = (contacts & ((1 << j)-1)) | ((contacts >> (j+1)) << j)
    x = 1 << len(old)
    graph = insert(insert(old, d), a | x)
    inv, ratio = tables(old)
    s = times(ratio(d), inv)
    r = times(ratio(a), inv)
    rs = times(ratio(a), s)
    c = times(ratio(a | d), inv)
    target = [p+q for p, q in zip(rs, c, strict=True)][::-1]+[0]*x+list(s[::-1])+list(inv[::-1])
    odd, sign, recip = _tables(graph)
    removed = list(rs[::-1])+list(r[::-1])+[0]*(2*x)
    assert [p+q for p, q in zip(target, removed, strict=True)] == recip[::-1]
    colour = x
    for _ in graph:
        opposite = sum(1 << j for j, m in enumerate(graph) if m & colour)
        colour = sum(1 << j for j, m in enumerate(graph) if m & opposite)
    full = 4*x-1
    labels = {(colour, full)}
    if extra(g, v, i):
        labels.add((colour ^ x, full ^ x))
    zeros = set()
    for cut in range(2*x):
        row = transpose_spectrum(target, odd, cut)
        assert min(row) >= 0
        zeros.update((cut, m) for m, y in enumerate(row) if not y)
    assert zeros == labels
    certify(odd, sign, target, transverse=False)


def check(n):
    edges = second = both = 0
    for graph in blocks(n):
        for v, mask in enumerate(graph):
            for bit in _bits(mask):
                i = bit.bit_length()-1
                edges += 1
                flag = extra(graph, v, i)
                second += flag
                pair = flag and extra(graph, i, v)
                both += pair
                assert pair == parallel(graph, v, i)
                if n <= 8:
                    oriented(graph, v, i)
    print(n, edges, second, both, edges << (2*n-1) if n <= 8 else 0, flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    for order in range(4, 11):
        check(order)
