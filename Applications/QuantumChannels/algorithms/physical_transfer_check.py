"""Exact mixed polynomial checks for physical-transfer.md."""

from fractions import Fraction as Q
from functools import cache
from itertools import product

from incidence_split_check import sign, subsets, times
from independent_split_check import graph, moments
from path_reduction_check import check_lift
from squarefree import _tables


def mixed(edges, formal):
    # Three contacts and two opposite sites, with one or both of the latter fixed.
    g = graph(3, edges)
    h = _tables(g)[1]
    n = 1 << formal
    fixed = 32-n
    values = moments([Q(1, j) for j in range(10, 15)])

    @cache
    def partition(omit, reverse):
        return sum(h[i]*values[i]*sign(i & reverse) for i in subsets(31 ^ omit))

    assert min(partition(0, a) for a in range(32)) > 0
    weight = [values[s]*partition(s, 0) for s in range(n)]

    @cache
    def polynomial(a):
        return tuple(sum(h[t | u]*values[u]*sign((t | u) & a) for u in subsets(fixed))
                     for t in range(n))

    z = polynomial(0)
    inverse = [1/z[0]]
    for s in range(1, n):
        inverse.append(-sum(z[t]*inverse[s ^ t] for t in subsets(s) if t)/z[0])

    @cache
    def ratio(a):
        w = times(polynomial(a), inverse)
        assert min(w) >= 0
        return w

    @cache
    def at(a):
        return partition(0, a)/partition(0, 0)

    @cache
    def average_row(w):
        # The row of the linear map L -> E(w L), from squarefree multiplication.
        return tuple(sum(w[t]*weight[s | t] for t in subsets((n-1) ^ s))
                     for s in range(n))

    assert average_row(ratio(0)) == tuple(weight)
    for a in range(32):
        for s, entry in enumerate(average_row(ratio(a))):
            assert entry == values[s]*partition(s, a)
            assert 0 <= entry <= at(a)*weight[s]

    # Every stabilizer coordinate of F is a shifted reciprocal.
    for k in range(32):
        active = k & (n-1)
        assert sum(weight[active | t]*inverse[t]*values[k & fixed]
                   for t in subsets((n-1) ^ active)) == values[k]

    masks = 0
    for a, d in product(range(8), repeat=2):
        if (a & ~d).bit_count() > 1:
            continue
        masks += 1
        # Check the scalar bound before averaging, then the cone differences
        # in the basis of the mixed coefficients of F.
        scale = 2 if a & ~d else 1
        ra, rd, rn = ratio(a), ratio(d), ratio(a ^ d)
        rs, cr = times(ra, rd), times(rn, ra)
        assert all(scale*x >= y for x, y in zip(rs, cr, strict=True))
        shifted = average_row(cr)
        cost = average_row(rs)
        for s in range(n):
            assert sign(s & a)*shifted[s] <= scale*cost[s]
            assert cost[s] <= at(a)*at(d)*weight[s]
        # Verify the signed substitution against every selected formal mask.
        # A fixed-site selection simply multiplies these equations by its moment.
        for k in range(n):
            rest = subsets((n-1) ^ k)
            copied = sign(k & a)*sum(average_row(rn)[k | t]*inverse[t] for t in rest)
            assert copied == sum(sign((k | t) & a)*shifted[k | t]*inverse[t] for t in rest)
            deficit = sum((at(a ^ d)*weight[k | t]-average_row(rn)[k | t])*inverse[t]
                          for t in rest)
            assert copied*sign(k & a)+deficit == at(a ^ d)*values[k]

    # Keep site 3 formal and site 4 fixed in a two-contact example. The shifted quotient, including the
    # denominator, is reconstructed before taking its sign comparison.
    if formal == 4:
        for a, d in ((8, 16), (24, 16), (16, 16)):
            ra, rd, rn = ratio(a), ratio(d), ratio(a ^ d)
            scale = 2 if a & ~d else 1
            rs, cr = times(ra, rd), times(ra, rn)
            assert all(scale*x >= y for x, y in zip(rs, cr, strict=True))
            za = polynomial(a)
            other = [1/za[0]]
            for k in range(1, n):
                other.append(-sum(za[t]*other[k ^ t] for t in subsets(k) if t)/za[0])
            assert times(ra, other) == tuple(inverse)
            for s in range(n):
                # Taylor comparison by deletion, entry by entry on Q_T.
                for fixed_selection in (0, 16):
                    for active in subsets(s):
                        selected = active | fixed_selection
                        def coefficient(reverse, reciprocal):
                            return sign(selected & reverse)*values[fixed_selection]*sum(
                                reciprocal[s ^ active ^ w]*sum(
                                    h[w | j]*values[j]*sign((w | j) & reverse)
                                    for j in subsets(fixed ^ fixed_selection))
                                for w in subsets(s ^ active))
                        assert abs(coefficient(a, other)) <= coefficient(0, inverse)

    # Opposite colours for the oriented-edge test. Check both corrections
    # against the two nonzero endpoint selections and the empty selection.
    for a, d in product(range(8), (0, 8, 16, 24)):
        ra, rd, rn = ratio(a), ratio(d), ratio(a ^ d)
        r, s, c = at(a), at(d), at(a ^ d)
        first = average_row(rd)
        joint = average_row(rn)
        single = average_row(ra)
        both = average_row(times(ra, rd))
        for k in range(n):
            assert 0 <= both[k] <= s*single[k] <= r*s*weight[k]
            assert 0 <= first[k] <= s*weight[k]
            assert 0 <= joint[k] <= c*weight[k]
            t = subsets((n-1) ^ k)
            assert sum(ratio(a)[u]*(s*weight[k | u]-first[k | u]) for u in t) == (
                s*single[k]-both[k])
    return 32*n, masks*n, 32*n


def components():
    # Two pieces. Encode endpoint signs with independent local choices of
    # which endpoint to flip when copying the computational diagonal.
    count = 0
    for a, d in [(5, 6), (9, 10), (13, 14)]:
        # Bits 0,2 form one piece and 1,3 the other.
        for word, parity, choices, selection in product(range(4), range(2), range(4), range(16)):
            i, j = word & 1, word >> 1
            actual = 1
            extra = 0
            for k, piece in enumerate((5, 10)):
                copy = int(i ^ j != parity)
                end = (choices >> k) & 1
                bit = (i ^ parity) if copy and end else j
                logical = (parity*a) ^ (bit*(a ^ d))
                actual *= sign(piece & selection & logical)
                if copy:
                    extra |= piece & (d if end else a)
            expected = sign(selection & ((i*a) ^ (j*d) ^ extra))
            assert actual == expected
            count += 1
    return count


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    check_lift()
    totals = list(map(sum, zip(*(mixed(e, u) for e in range(64) for u in (3, 4)))))
    print(*totals, 'averaging, split and oriented-edge entries,', components(), 'copy signs')
