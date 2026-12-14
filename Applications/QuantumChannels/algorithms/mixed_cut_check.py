"""Exact mixed differences and reconstruction by auxiliary edges at a simplex vertex."""

from itertools import combinations_with_replacement

from reserve_check import walsh
from squarefree import _bits, _subsets, _tables
from squarefree_check import connected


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


def remainder(g):
    _, h, b = _tables(g)
    d = len(b)
    values = [x+y for x, y in zip(h, reversed(b))]
    values[0] -= d
    return values, h, b


def internal_edge(g, i, j):
    """Remove a non-bridge and compare all coefficients of (7)."""
    graph = list(g)
    graph[i] ^= 1 << j
    graph[j] ^= 1 << i
    full = (1 << len(g))-1
    if not connected(graph, full):
        return 0
    expected = remainder(g)[0]
    values, h, b = remainder(graph)
    ends = (1 << i) | (1 << j)
    other = full ^ ends
    neighbors = graph[i] | graph[j]
    for s in subsets(other):
        r = sum((-1)**(t & neighbors).bit_count()*h[t]*b[s ^ t] for t in subsets(s))
        assert r >= 0 and (s != other or r >= 1 << other.bit_count())
        for t in subsets(other ^ s):
            values[t] += 2*r*b[other ^ s ^ t]
        values[s | ends] -= 2*h[s | ends]
    assert values == expected
    return len(values)


def attachment(n):
    """Check (6) on all nonempty neighbourhoods of n old sites."""
    size = 1 << n
    for neighbors in range(1, size):
        even = [s for s in range(size) if (s & neighbors).bit_count() % 2 == 0]
        for t in range(size):
            for v in (0, 1):
                lhs = (t != 0) + v*(t != neighbors) - bool(t or v)
                rhs = 2*v*sum(1-(-1)**(t & s).bit_count() for s in even)
                assert size*lhs == rhs
    return 2*size*(size-1)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    cases = entries = weights = internal = attached = 0
    for n in range(2, 9):
        attached += attachment(n-1)
        for width in range(1, n):
            for contacts in combinations_with_replacement(range(1, 1 << width), n-width):
                e, w = check(width, contacts)
                if n <= 6:
                    g = tuple(sum(1 << j for j, m in enumerate(contacts, width) if m >> i & 1)
                              for i in range(width)) + contacts
                    for j, mask in enumerate(contacts, width):
                        for bit in _bits(mask):
                            internal += internal_edge(g, bit.bit_length()-1, j)
                cases += 1
                entries += e
                weights += w
    print(cases, 'graphs,', weights, 'mixed differences,', entries, 'eigenvalues')
    print(attached, 'attachment values,', internal, 'internal edge coefficients')
