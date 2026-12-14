"""Count parity layers, check cut bounds and optionally verify all block reserves."""

from functools import cache
from itertools import product
from subprocess import run
import sys

from odd_parity_check import graph
from squarefree import _subsets, _tables
from squarefree_blocks import blocks as large_blocks
from squarefree_check import blocks, connected
from squarefree_nauty_check import graph6


def walsh(values):
    out = list(values)
    bit = 1
    while bit < len(out):
        for j in range(len(out)):
            if j & bit:
                a, b = out[j ^ bit], out[j]
                out[j ^ bit], out[j] = a+b, a-b
        bit *= 2
    return out


def layers(g, left):
    """Enumerate the alternating ordered partitions with their syndrome conditions."""
    d = 1 << len(g)
    right = d-1-left
    odd, _, _ = _tables(g)

    @cache
    def finish(rem, previous):
        if not rem:
            return 1
        return sum(finish(rem ^ s, s) for s in _subsets(rem & odd[previous]))

    counts = [0]*d
    for x, y in product((0, *_subsets(left)), (0, *_subsets(right))):
        paths = finish((d-1) ^ x ^ y, y)
        if not paths:
            continue
        fixed = x | (y & ~odd[x])
        free = (d-1) ^ x ^ y
        for a in (0, *_subsets(free)):
            counts[fixed | a] += paths
    return counts


def components(g):
    unseen = (1 << len(g)) - 1
    c = 0
    while unseen:
        reached = unseen & -unseen
        while True:
            old = reached
            for i, neighbors in enumerate(g):
                if reached >> i & 1:
                    reached |= neighbors
            if old == reached:
                break
        c += 1
        unseen ^= reached
    return c


def check(g, left):
    d = 1 << len(g)
    _, h, b = _tables(g)
    values = walsh(x*y for x, y in zip(h, reversed(b)))
    assert values == [d*w for w in layers(g, left)]
    assert values[0] == 0 and min(values[1:]) >= d
    for cut in range(d//2):
        f = tuple(neighbors & (~cut if cut >> i & 1 else cut)
                  for i, neighbors in enumerate(g))
        if f == g:
            continue
        k = sum((a ^ b).bit_count() for a, b in zip(g, f))//2 + 1 - components(f)
        assert k >= 0
        signs = _tables(f)[1]
        spectrum = walsh(x*y for x, y in zip(signs, reversed(b)))
        removed = walsh(x*y for x, y in zip(h, signs))
        assert min(spectrum) >= (k+1)*d//2
        assert all(x >= d-y for x, y in zip(spectrum, removed))


def small():
    cases = entries = 0
    for n in range(2, 7):
        for p in range(1, n//2+1):
            edges = list(product(range(p), range(p, n)))
            for s in range(1 << len(edges)):
                g = graph(n, (edge for i, edge in enumerate(edges) if s >> i & 1))
                if connected(g, (1 << n)-1):
                    check(g, (1 << p)-1)
                    cases += 1
                    entries += 1 << (2*n-1)
    print(cases, 'connected graphs,', entries, 'cut eigenvalues', flush=True)


def verify(path):
    for n, expected in enumerate((1, 1, 5, 8, 42, 146, 956, 6643, 65921), 4):
        if n <= 10:
            rows = [graph6(g).rstrip() for g in blocks(n)]
        else:
            rows = large_blocks(n, expected)
        assert len(rows) == expected
        run([path, '--reserve'], input=b''.join(row+b'\n' for row in rows), check=True)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) > 2:
        raise SystemExit('Run python3 -B reserve_check.py [verifier] with assertions enabled.')
    small()
    if len(sys.argv) == 2:
        verify(sys.argv[1])
