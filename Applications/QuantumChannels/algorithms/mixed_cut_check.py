"""Exact mixed differences and reconstruction by auxiliary edges at a simplex vertex."""

from itertools import combinations_with_replacement

from reserve_check import walsh
from squarefree import _subsets, _tables


def subsets(mask):
    yield 0
    yield from _subsets(mask)


def check(width, contacts):
    """A is the first width vertices. Every control has at least one neighbour."""
    g = tuple(sum(1 << (j+width) for j, m in enumerate(contacts) if m >> i & 1)
              for i in range(width)) + contacts
    odd, h, b = _tables(g)
    full = len(b)-1
    left = (1 << width)-1
    right = full ^ left
    # Compute each restricted spectrum directly. The mask marks plus signs.
    spectra = {}
    diff = {}
    for controls in sorted(subsets(right)):
        vertices = left | controls
        d = 1 << vertices.bit_count()
        values = walsh([sum(h[a | c]*b[vertices ^ a ^ c] for c in subsets(controls))
                        for a in range(left+1)])
        assert all(v >= 0 and not v % d for v in values)
        spectra[controls] = [v//d for v in values]
        diff[controls] = [sum((-1)**(controls ^ t).bit_count()*spectra[t][a]
                              for t in subsets(controls)) for a in range(left+1)]
        assert min(diff[controls]) >= 0

    # An auxiliary minus is allowed on active edges with a control plus.
    direct = walsh([h[s]*b[full ^ s] for s in range(full+1)])
    for t, value in enumerate(direct):
        a, c = t & left, t & right
        total = sum(row[a ^ odd[u]] for s, row in diff.items()
                    for u in subsets(c & ~s))
        assert value == (full+1)*total
    return len(direct), sum(map(len, diff.values()))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    cases = entries = weights = 0
    for n in range(2, 9):
        for width in range(1, n):
            for contacts in combinations_with_replacement(range(1, 1 << width), n-width):
                e, w = check(width, contacts)
                cases += 1
                entries += e
                weights += w
    print(cases, 'graphs,', weights, 'mixed differences,', entries, 'eigenvalues')
