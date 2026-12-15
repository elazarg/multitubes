"""Rational checks for the extreme point arguments in Bell compression."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import prod

from matching_controls_check import spectrum, walsh


def segments():
    # j = 1, 2, 3. Use unequal interior magnitudes and both possible
    # products of the signs, including every permutation/normalization.
    u = [prod(Q(10+d, 10) for d in (1, 2, 3) if (j & d).bit_count() % 2)
         for j in range(4)]
    c = [Q(w)/v for w, v in zip([3, 1, -2, -2], u)]
    for signs in product([-1, 1], repeat=3):
        direct = [prod(Q(10+d, 10)**signs[d-1] for d in (1, 2, 3)
                       if (j & d).bit_count() % 2) for j in range(4)]
        orientation = prod(signs)
        shift, = [a for a in range(4) if all(
            orientation*(-1)**(a & d).bit_count() == signs[d-1] for d in (1, 2, 3))]
        points = []
        for s in (Q(-1, 100), Q(1, 100)):
            slope = [0, 1, Q(1, 4), Q(1, 4)]
            f = [Q(v)**orientation*(1+s*b) for v, b in zip(u, slope)]
            new = [v**orientation for v in f]
            for i in (1, 2, 3):
                # The corresponding three log magnitudes are still positive.
                assert prod(new[j] for j in (1, 2, 3) if i != j) > new[i]
            value = sum(a*b for a, b in zip(c, new))
            assert value == (0 if orientation == 1 else
                             3*s*s/4/((1+s)*(1+s/4)))
            points.append([f[j ^ shift] for j in range(4)])
        total = [a+b for a, b in zip(*points)]
        assert direct == [v/total[0] for v in total]


def increments():
    count = 0
    pairs = list(combinations(range(4), 2))
    for flags in product([0, 1], repeat=len(pairs)):
        edges = [pair for pair, flag in zip(pairs, flags) if flag]
        t = [Q(i+1, 30) for i in range(4)]
        z = spectrum(edges, t)
        assert min(z) > 0
        for i, j in pairs:
            outside = [p for p in range(4) if p not in (i, j)]
            a, b = outside
            old = spectrum([(0, 1)] if (a, b) in edges else [], [t[a], t[b]])
            flip = sum(1 << p for p, v in enumerate(outside)
                       if sum(v in e and (i in e or j in e) for e in edges) % 2)
            for r in range(4):
                u = (r % 2 << a) + (r // 2 << b)
                diff = z[u]-z[u ^ (1 << i)]-z[u ^ (1 << j)]+z[u ^ (1 << i) ^ (1 << j)]
                assert diff == (-1 if (i, j) in edges else 1)*4*t[i]*t[j]*old[r ^ flip]
                count += 1
    return count


def projections():
    # Check the identities off the threshold at rational settings,
    # retaining z[0] in each formula.
    count = 0
    for k in (2, 3):
        n = (1 << k)-1
        forms = [sum(((d & i).bit_count() % 2) << (i-1) for i in range(1, n+1))
                 for d in range(n+1)]
        assert all(x.bit_count() == (n+1)//2 for x in forms[1:])
        for a, b in product(range(n+1), repeat=2):
            assert forms[a ^ b] == forms[a] ^ forms[b]
        t = Q(1, 3*n)
        for star in (False, True):
            size = 1 if star else n
            edges = [(i, n+j) for i in range(n) for j in range(size)]
            z = spectrum(edges, [t]*(n+size))
            words = forms if star else [a+(b << n) for b in forms for a in forms]
            values = [z[d] for d in words]
            z0, p = values[:2]
            assert p > z0 > 0
            if not star:
                q = values[n+2]
                assert 2*p-z0 > q > p
            for mask, val in enumerate(walsh(values)):
                if not mask:
                    continue
                expected = z0-p if star else z0+((n-1)*p-n*q if
                    mask <= n or mask % (n+1) == 0 else q-2*p)
                assert val == expected < 0
                count += 1
    return count


if __name__ == '__main__':
    segments()
    print(f'8 sign patterns, {increments()} mixed increments, '
          f'{projections()} nonconstant Fourier coefficients.')
