"""Exact tests of the orbit maps, polynomial and Bell entries for three controls."""

from fractions import Fraction as Q
from itertools import product
from math import prod

from matching_controls_check import spectrum


def sign(s):
    return (-1)**s.bit_count()


def image(rows, x):
    return sum(((x & row).bit_count() % 2) << i for i, row in enumerate(rows))


def maps():
    # Work in the graph basis on the joint party. Use integer amplitudes with
    # the common normalization omitted. The first register index runs at unit stride.
    n = 8
    edges = [(0, 1), (1, 2)]
    adj = [2, 5, 2]
    phase = [sign(z)*(-1)**sum(z >> i & z >> j & 1 for i, j in edges) for z in range(n)]
    bell = {}
    for u, b in product(range(n), repeat=2):
        v = b ^ image(adj, u)
        vector = [phase[z]*sign(b & z) for z in range(n)]
        phased = [phase[u ^ z]*vector[z] for z in range(n)]
        assert phased == [phased[0]*sign(v & z) for z in range(n)]
        bell[u, b] = vector
    # The phase for each b factors out of both maps.
    for rows in product(range(n), repeat=3):
        mu = [image(rows, z) for z in range(n)]
        for t in set(mu):
            preimages = [u for u in range(n) if mu[u] == t]
            for u in preimages:
                assert [(mu[u ^ z], bell[u, 0][z]) for z in range(n)] == [
                    (t ^ mu[z], phase[z]) for z in range(n)]
                for c in range(n):
                    # Reverse isometry with its control correction.
                    assert all(sign(c & (u ^ z))*sign(c & z) == sign(c & u)
                               for z in range(n))
                for v in preimages:
                    assert sum(sign(c & u)*sign(c & v) for c in range(n)) == n*(u == v)


def tables():
    # Give all seven nonempty masks distinct rational odds. For every sign
    # label verify all 64 entries against direct expansion on the ten sites.
    masks = range(1, 8)
    cross = [(i, 3+j) for i in range(3) for j, d in enumerate(masks) if d >> i & 1]
    aux = [Q(d, 125) for d in masks]
    t = [Q(1, 10), Q(1, 9), Q(1, 8)]
    count = 0
    for edges in [[], [(0, 1)], [(0, 1), (1, 2)], [(0, 1), (1, 2), (0, 2)]]:
        adj = [sum(1 << j for j in range(3) if tuple(sorted((i, j))) in edges)
               for i in range(3)]
        g = spectrum(edges+cross, t+aux)
        assert min(g) > 0
        coeff = [prod(-ti for i, ti in enumerate(t) if s >> i & 1)
                 * (-1)**sum(s >> i & s >> j & 1 for i, j in edges) for s in range(8)]
        odds = [(1+r)/(1-r) for r in aux]
        for y in range(128):
            a = [1/c if y >> j & 1 else c for j, c in enumerate(odds)]
            scale = prod(1-sign(y & (1 << j))*r for j, r in enumerate(aux))
            L = [prod(c for c, d in zip(a, masks) if sign(d & u) == -1) for u in range(8)]
            for u, v in product(range(8), repeat=2):
                b = v ^ image(adj, u)
                value = sum(k*sign(b & s)*L[u ^ s] for s, k in enumerate(coeff))
                assert scale*value == g[((y ^ image(masks, u)) << 3) + b]
                count += 1
            if y == 0:
                for r in [Q(0), Q(1, 3), Q(1)]:
                    actual = spectrum(edges+cross, [r*x for x in t]+aux)[0]
                    assert actual == scale*sum(k*L[s]*r**s.bit_count()
                                               for s, k in enumerate(coeff))
    return count


if __name__ == '__main__':
    maps()
    print(f'512 binary attachments and {tables()} rational Bell entries verified.')
