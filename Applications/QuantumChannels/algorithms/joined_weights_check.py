"""Verify compression to eight sites and removal of whole pieces at a mark."""

from itertools import product

from incidence_split_check import subsets, tables
from mark_choice_check import singular
from odd_parity_check import graph, insert, sign
from shared_branches_check import transpose_spectrum
from squarefree import _tables
from squarefree_check import blocks


def marked(g, n, w):
    """Stabilizer coefficients directly from squarefree division."""
    inv, ratio = tables(g)
    r = ratio(n)
    full = len(inv)-1
    return [sum(r[full ^ s ^ t]*inv[t]*w((s | t) & n) for t in subsets(full ^ s))
            for s in range(full+1)] + inv[::-1]


def compress():
    # a, x_1, x_2, four stars with two contacts each, then f
    edges = [(0, 1), (0, 2)]
    n = 1
    for j in range(4):
        start = 3+3*j
        for k in (start, start+1):
            edges.extend([(k, start+2), (k, 1+j//2)])
            n |= 1 << k
    g = graph(15, edges)
    assert all(g[j].bit_count() >= 2 for j in range(15) if n >> j & 1)
    full = (1 << 15)-1
    inv, ratio = tables(g)
    r = ratio(n)
    # Empty contact weight only. Avoid computing the unused diagonal terms.
    diagonal = [0 if s & n else sum(r[full ^ s ^ t]*inv[t] for t in subsets(full ^ s ^ n))
                for s in range(full+1)]
    star = (4, 4, 3)
    h = _tables(star)[1]
    compressed = [0]*256
    for s, value in enumerate(diagonal+inv[::-1]):
        target = (s & 7) | ((s >> 8) & 128)
        for j in range(4):
            u = (s >> (3+3*j)) & 7
            value *= h[u]*sign(u & 3)
            target |= ((u & 3).bit_count() % 2) << (3+j)
        compressed[target] += value
    old = (6, 25, 97, 2, 2, 4, 4)
    contacts = 121
    odd = _tables(insert(old, contacts))[0]
    colour = contacts
    zeros = set()
    for cut in range(128):
        row = transpose_spectrum(compressed, odd, cut)
        assert min(row) >= 0
        zeros.update((cut, m) for m, x in enumerate(row) if x == 0)
    assert zeros == {(colour ^ u, 255 ^ (u & contacts)) for u in singular(old, contacts)}
    assert len(zeros) == 72
    for a, b in product((8, 16), (32, 64)):
        assert compressed[135 | a | b] == 8**4
    print('Compression:', len(diagonal)*2, 'terms,', len(zeros), 'zeros, correlation', 4*8**4)


def contraction(h, n, g, m):
    """Check the contraction separately on every basis weight on the contacts."""
    shift = len(h)
    old = 1 << shift
    f = old << len(g)
    joined = h+tuple(t << shift for t in g)
    contacts = n | (m << shift)
    scale = tables(g)[1](m)[-1]
    assert scale > 0
    hsign = _tables(g)[1]
    count = 0
    for mask in subsets(contacts):
        target = marked(h, n, lambda t: int(t == mask))
        values = marked(joined, contacts, lambda t: int(t == mask))
        # The transverse half is independent of the weights.
        for s, y in enumerate(target):
            x = sum(c*sign(t & m if s & old else 0)*values[
                (s & (old-1)) | (t << shift) | (f if s & old else 0)]
                    for t, c in enumerate(hsign))
            assert x == scale*y
            count += 1
    return count


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    compress()
    cases = [((0,), 1), ((2, 1), 1), ((6, 1, 1), 6), (next(blocks(4)), 3)]
    print(sum(contraction(h, n, g, m) for (h, n), (g, m) in product(cases, repeat=2)),
          'contraction coefficients')
