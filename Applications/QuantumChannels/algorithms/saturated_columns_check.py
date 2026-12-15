"""Check all connected induced graphs and the three constraints on one leading support."""

from itertools import combinations, permutations

from saturated_columns import certificate, characters, kernel
from squarefree import _tables
from squarefree_check import connected

# a,b,x,y,z on one side. First the star, then three two-edge
# arms of the underlying multigraph, then the three possible chords.
CONTACTS = (31, 5, 6, 9, 10, 17, 18, 12, 20, 24)


def graph(n, cols):
    rows = tuple(sum(1 << (n+j) for j, x in enumerate(cols) if x >> i & 1)
                 for i in range(n))
    return rows + tuple(cols)


def representatives():
    """Drop right isolates and identify permutations on each side."""
    seen = set()
    for n in range(1, 6):
        maps = [[sum(1 << p[j] for j in range(n) if x >> j & 1) for x in range(1 << n)]
                for p in permutations(range(n))]
        for keep in combinations(range(5), n):
            cols = [sum(1 << j for j, i in enumerate(keep) if x >> i & 1) for x in CONTACTS]
            cols = [x for x in cols if x.bit_count() >= 1]
            for mask in range(1, 1 << len(cols)):
                v = tuple(sorted(x for j, x in enumerate(cols) if mask >> j & 1))
                if (n, v) in seen:
                    continue
                for m in maps:
                    seen.add((n, tuple(sorted(m[x] for x in v))))
                g = graph(n, v)
                if min(x.bit_count() for x in g) < 1:
                    continue
                if connected(g, (1 << len(g))-1):
                    yield g


def conflict():
    g = graph(5, CONTACTS)
    odd, h, _ = _tables(g)
    top = (1 << 12)-1
    demands = []
    for k, (i, j) in enumerate(combinations(range(3), 2)):
        d = (3 << (6+2*i)) | (3 << (6+2*j))
        s = top ^ d
        p = (1 << (6+2*i)) | (1 << (6+2*j))
        chord = 1 << (12+k)
        a, b = p | chord, (p << 1) | chord
        demands.append(d)
        hits = {t for t in range(1 << len(g)) if s & t == s and not s & odd[t ^ s]
                and not t & ~top & ~chord}
        assert hits == {s, top, s | a, s | b}
        for u in (a, b):
            assert h[s] == h[u] == -1 and h[s | u] == 1
            assert set(kernel(s | u, odd)) == {0, s, u, s | u}
            assert all(col[s] == 1 for col in characters(s | u, odd, h))
        assert all(s & odd[x ^ top] for x in range(top+1, len(odd)) if x & top == top
                   and not x & ~top & ~chord)
    assert demands[0] ^ demands[1] == demands[2]
    assert all(sum(col[top ^ d] for d in demands) >= -1 for col in characters(top, odd, h))


def disconnected_signs():
    """A functional excluding simultaneous saturation on all connected components."""
    g = graph(5, (5, 6, 9, 10, 12, 20, 31))
    odd, h, b = _tables(g)
    masks = (13, 14, 15, 29, 30, 31, 495, 511, 685, 687, 701, 703,
             846, 847, 862, 863, 2255, 2271, 2351, 2367, 2671, 2687,
             2959, 2975, 3229, 3231, 3358, 3359, 3645, 3647, 3678,
             3679, 4031, 4063)
    assert sum(-h[x]*b[~x] for x in masks) == -2
    checked = 0
    for t in range(1, len(h)):
        parts = []
        left = t
        while left:
            c = left & -left
            old = 0
            while old != c:
                old = c
                for i, row in enumerate(g):
                    if c >> i & 1:
                        c |= row & t
            parts.append(c)
            left ^= c
        for col in characters(t, odd, h):
            if all(col[c] == 1 for c in parts):
                checked += 1
                assert sum(-h[x]*col.get(x, 0) for x in masks) >= 0
    return checked


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    conflict()
    assert disconnected_signs() == 4456
    count = terms = 0
    for g in representatives():
        answer = certificate(g)
        assert answer is not None, g
        count += 1
        terms += len(answer)
    assert count == 300
    print('Three constraints verified. Connected restrictions and checked terms', count, terms)
