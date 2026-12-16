"""Check the support reduction, exceptional phases and normalized product certificates."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import prod

from equatorial_faces import G, I, ONE, block, classify, inverse, surjective


def dependencies(n):
    """Minimal positive covers of 1 by proper nonzero binary columns.

    For a candidate edge 0--1 in a subcube, such a cover is precisely
    an obstruction to exposing the edge. Check independent supports only.
    """
    covers = []
    for k in range(1, n+1):
        for cols in combinations(range(1, (1 << n)-1), k):
            rows = [[c >> i & 1 for c in cols] for i in range(n)]
            for idx in combinations(range(n), k):
                inv = inverse([rows[i] for i in idx])
                if inv is not None:
                    w = list(map(sum, inv))
                    if min(w) > 0 and all(sum(x for x, b in zip(w, row) if b) == 1
                                          for row in rows):
                        covers.append(cols)
                    break
    return covers


def support_test(n):
    """Use the actual edges, independently of the tied-coordinate classifier."""
    size = 1 << n
    covers = {k: dependencies(k) for k in range(1, n+1)}
    candidates = []
    for a, b in combinations(range(size), 2):
        diff = a ^ b
        if diff == size-1:
            continue
        bits = [1 << i for i in range(n) if diff >> i & 1]

        def expand(w):
            return a ^ sum(bit for i, bit in enumerate(bits) if w >> i & 1)

        reject = [sum(1 << expand(w) for w in c) for c in covers[len(bits)]]
        candidates.append(((1 << a) | (1 << b), diff, a & diff, reject))
    allowed = 0
    for support in range(1, 1 << size):
        dirs = set()
        for ends, diff, start, reject in candidates:
            if support & ends != ends or any(support & mask == mask for mask in reject):
                continue
            d = diff, start
            if d not in dirs and any(u & diff for u, _ in dirs):
                break
            dirs.add(d)
        else:
            allowed += 1
            coeff = {w: ONE for w in range(size) if support >> w & 1}
            assert classify(n, coeff)[0] != 'all'
            continue
        assert classify(n, {w: ONE for w in range(size) if support >> w & 1})[0] == 'all'
    print(n, 'sites:', (1 << size)-1, 'supports,', allowed, 'survive the edge test')


def correlations(state, coeff):
    """Evaluate the entire table directly from a normalized product projector."""
    amps = [prod((pair[w >> i & 1] for i, pair in enumerate(state)), start=ONE)
            for w in range(1 << len(state))]
    assert sum((x*amps[w] for w, x in coeff.items()), start=G()) == G()
    norm = sum(x.norm2() for x in amps)
    result = []
    for axes in range(len(amps)):
        phase = (ONE, I, -ONE, -I)[axes.bit_count() % 4]
        v = sum((x*amps[~w].bar()*(-phase if (w & axes).bit_count() % 2 else phase)
                 for w, x in enumerate(amps)), start=G())
        assert not v.im
        result.append(Q(v.re)/norm)
    return result


def verify(n, coeff):
    radii = []
    for axes in range(1 << (n-2)):
        radius, states = block(n, coeff, axes)
        assert radius > 0
        radii.append(radius)
        cols = []
        for state in states:
            vector = correlations(state, coeff)
            assert all(not x or k >> 2 == axes for k, x in enumerate(vector))
            cols.append(vector[4*axes:4*axes+4])
        # Re-solve barycentric membership using affinely independent simplices.
        needed = set(product(range(4), (-1, 1)))
        for sub in combinations(cols, 5):
            inv = inverse([v+[Q(1)] for v in sub])
            if inv:
                needed = {(j, e) for j, e in needed if
                          any(inv[4][i]+e*radius*inv[j][i] < 0 for i in range(5))}
            if not needed:
                break
        assert not needed
    print(n, 'sites:', 8*len(radii), 'products verified, radius', min(radii))


def small_checks():
    for n in range(1, 5):
        support_test(n)
    assert classify(3, {0: ONE, 7: I})[0] == 'slice'
    for d, kind in [(G(), 'half'), (ONE, 'subspace'), (I, 'all'), (-ONE, 'half')]:
        assert classify(4, {0: ONE, 3: ONE, 12: ONE, 15: d})[0] == kind
    for n in range(3, 6):
        verify(n, {w: -ONE if (w & (w >> 1)).bit_count() % 2 else ONE
                   for w in range(1 << n)})
    verify(3, {0: ONE, 1: ONE, 2: I, 6: G(1, 2), 7: -I})


def graph_checks():
    """Connectivity and the bridge criterion, with the bra computed from edges."""
    tests = 0
    for n in range(2, 6):
        full = (1 << n)-1
        pairs = [a | b for a, b in combinations([1 << i for i in range(n)], 2)]
        for mask in range(1 << len(pairs)):
            edges = [p for i, p in enumerate(pairs) if mask >> i & 1]

            def connected(drop=0):
                seen = 1
                for _ in range(n):
                    for edge in edges:
                        if edge != drop and seen & edge:
                            seen |= edge
                return seen == full

            if not connected():
                continue
            bra = {w: -ONE if sum((e & w) == e for e in edges) % 2 else ONE
                   for w in range(full+1)}
            for measured in range(1, full+1):
                if measured.bit_count() < 2:
                    continue
                assert surjective(n, bra, measured) == connected(measured)
                tests += 1
    print(tests, 'graph projection tests passed')


if __name__ == '__main__':
    small_checks()
    # In both cases every generic two-site contraction is triangular.
    # A common spectator variable forces surjectivity only in the first.
    assert surjective(3, {4: ONE, 1: ONE, 2: ONE}, 3)
    assert not surjective(4, {0: ONE, 5: ONE, 10: ONE}, 3)
    graph_checks()
