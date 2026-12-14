"""Exact polynomial checks of cancellation and the first-path term in weak-extension.md.

Use formal sections that satisfy the signed evaluation and support identities.
Their positivity is irrelevant to these polynomial identities. The existence
of positive sections near a given threshold is proved in the note.
"""

from collections import defaultdict

from first_path_check import basis
from squarefree import _bits, _subsets
from squarefree_check import connected


def reach(g, mask, start):
    part = mask & start
    while True:
        old = part
        for v in _bits(old):
            part |= g[v.bit_length()-1] & mask
        if old == part:
            return part


def inverse(cols):
    """Return the coefficients of every monomial after triangular elimination."""
    rows = [{s: 1} for s in range(len(cols))]
    for t in reversed(range(len(cols))):
        assert cols[t][t] == 1
        for s, v in cols[t].items():
            assert s & t == s
            if s != t:
                for u, w in rows[t].items():
                    rows[s][u] = rows[s].get(u, 0)-v*w
    return [{u ^ s: w for u, w in row.items() if w} for s, row in enumerate(rows)]


def difference(h, first, signed, second):
    # A monomial is determined by its support and the variables with exponent two.
    out = defaultdict(int)
    for a, b, factor in ((h, first, 1), (signed, second, -1)):
        for i, v in enumerate(a):
            for j, w in b.items():
                out[i | j, i & j] += factor*v*w
    return out


def check(g, left):
    """The old core is one edge. Each new site may meet the opposite old end."""
    full = (1 << len(g))-1
    h, scalar = basis(g)
    p = inverse(scalar)
    total = paths = 0
    for contact in _subsets(full):
        if reach(g, full, contact) != full:
            continue
        marked = {}
        for s in _subsets(full ^ contact):
            minimal = []
            for u in sorted(_subsets(full ^ s)):
                if any(u & w == w for w in minimal):
                    continue
                if reach(g, s | u, s) & contact:
                    minimal.append(u)
            assert minimal
            marked[s] = minimal
        for flip in (0, contact & left, contact & ~left, contact):
            # Signed evaluation divided by the sign of the old selection.
            signed = [(-1)**((s & flip).bit_count())*v for s, v in enumerate(h)]
            cols = []
            for t in range(full+1):
                active = reach(g, t, contact)
                touching = active & contact
                if not touching:
                    col = scalar[t]
                elif touching.bit_count() == 1:
                    col = {s: w*(-1 if touching & flip and not s & touching else 1)
                           for s, w in scalar[t].items()}
                else:
                    # Make arbitrary nonzero lower coefficients to test factorization.
                    block = {s: (1 if s == active else 1+(s % 3)) for s in _subsets(active)}
                    block[0] = -sum(w*signed[s] for s, w in block.items())
                    col = {i | j: x*y for i, x in block.items()
                           for j, y in scalar[t ^ active].items()}
                assert sum(w*signed[s] for s, w in col.items()) == int(t == 0)
                cols.append(col)
            rows = inverse(cols)
            assert rows[0] == dict(enumerate(signed))
            for s, minimal in marked.items():
                poly = difference(h, rows[s], signed, p[s])
                for (support, repeated), value in poly.items():
                    if value:
                        assert any(support & u == u for u in minimal)
                for u in minimal:
                    expected = -(1 << u.bit_count()) if u & flip else 0
                    assert poly[u, 0] == expected
                    assert not any(v for (m, r), v in poly.items() if m == u and r)
                total += 1
                paths += len(minimal)
    return total, paths


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    total = paths = 0
    for x, y in ((2, 3), (1, 4)):
        for edges in range(1 << (x*y)):
            rows = [sum(1 << (x+j) for j in range(y) if edges >> (i*y+j) & 1)
                    for i in range(x)]
            cols = [sum(1 << i for i in range(x) if edges >> (i*y+j) & 1)
                    for j in range(y)]
            a, b = check(rows+cols, (1 << x)-1)
            total += a
            paths += b
    for n in range(2, 9):
        g = [((1 << (i+1)) | ((1 << i) >> 1)) & ((1 << n)-1) for i in range(n)]
        assert connected(g, (1 << n)-1)
        a, b = check(g, sum(1 << i for i in range(0, n, 2)))
        total += a
        paths += b
    print(total, 'polynomials and', paths, 'minimal paths')
