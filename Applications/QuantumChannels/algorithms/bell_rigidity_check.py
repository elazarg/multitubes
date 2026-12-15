"""Exact signed translations and four-entry rigidity identities on three controls."""

from fractions import Fraction as Q
from itertools import product
from math import prod

from matching_controls_check import spectrum, walsh


def sign(u):
    return (-1)**u.bit_count()


def image(rows, u):
    return sum(((a & u).bit_count() % 2) << i for i, a in enumerate(rows))


def check(t, masks, rates, zero=False):
    edges = [(0, 1), (1, 2)]
    h = sign(7)*(-1)**len(edges)
    graph = edges + [(i, 3+j) for j, a in enumerate(masks) for i in range(3) if a >> i & 1]
    z = spectrum(graph, t+rates)
    assert min(z) >= 0 and (z[0] == 0) == zero
    count = 0
    for w, c in product(range(8), repeat=2):
        s = [x*sign((c ^ image([2, 5, 2], w)) & (1 << i)) for i, x in enumerate(t)]
        d = []
        for u in range(8):
            x = image(masks, w ^ u)
            b = c ^ image([2, 5, 2], w ^ u)
            d.append([z[(x << 3)+(v ^ b)] for v in range(8)])
        full = sum(h*sign(image([2, 5, 2], u) & 7)*walsh(row)[7]
                   for u, row in enumerate(d))
        assert full == prod(s)*sum(map(sum, d))
        for i, x in enumerate(s):
            j = 1 << i
            a = (d[0][0]+d[0][j])/2
            b = (d[j][0]+d[j][j])/2
            assert d[0][j]-d[0][0] == 2*x*b
            assert d[j][j]-d[j][0] == 2*x*a
            for y in (t[i], Q(1, 3)):
                linear = (d[j][j]-d[j][0])/2-2*y*a+y*y*b
                assert linear == (x-y)**2*b+(x-2*y)*d[0][0]
            count += 1
    return count


if __name__ == '__main__':
    levels = [Q(1, 5), Q(1, 7), Q(1, 9)]
    old = spectrum([(0, 1), (1, 2)], levels)
    cases = sum(check(levels, [a], [old[0]/old[a]], True) for a in range(1, 8))
    cases += check(levels, list(range(1, 8)), [Q(a, 250) for a in range(1, 8)])
    cases += check([Q(0), Q(1, 2), Q(1, 3)], [1], [Q(1)], True)
    print(f'{cases} rational four-entry checks.')
