"""Check the four-cycle bouquet obstruction by exact three-site calculations."""

from fractions import Fraction as Q
from itertools import product
from math import prod


def signed(mask):
    return (-1)**(mask.bit_count() + (mask >> 2)*(mask & 3).bit_count())


def subsets(mask):
    s = mask
    while s:
        yield s
        s = (s-1) & mask
    yield 0


def operators(levels=None):
    # Compute both quotients from Z of the three-site path. The two low
    # bits are the neighbours of the deleted vertex. The high bit is the hub.
    if levels is None:
        reciprocal = []
        for m in range(8):
            reciprocal.append(int(not m)-sum(signed(s)*reciprocal[m ^ s]
                                             for s in subsets(m) if s))

        def ratio(m):
            return sum(signed(s)*(-1)**((s & 3).bit_count())*reciprocal[m ^ s]
                       for s in subsets(m))

        f = [reciprocal[7 ^ s] for s in range(8)]
        j = [ratio(7)+ratio(3), 0, 0, 0, ratio(3), 0, 0, 0]
    else:
        f = [prod(levels[i] for i in range(3) if s >> i & 1) for s in range(8)]
        corners = [sum(t*signed(s)*(-1)**((s & u).bit_count()) for s, t in enumerate(f))
                   for u in range(8)]
        assert min(corners) == Q(1, 800) and corners[3] == Q(2449, 800)
        assert min(corners[i] / corners[i ^ 3] for i in range(8)) == Q(1, 2449)
        scale = corners[3]/(1-levels[2])
        j = [scale, 0, 0, 0, scale*levels[2], 0, 0, 0]
    return j, f, [t*(-1)**((s & 3).bit_count()) for s, t in enumerate(f)]


def ghz(coeffs):
    # After Hadamards on the leaves the first two generators are ZZ
    # and the third is XXX. Read the four diagonal and antidiagonal pairs.
    return tuple(tuple(sum(coeffs[s+i]*(-1)**((s & m).bit_count()) for s in range(4))
                       for m in range(4)) for i in (0, 4))


def witness(pair):
    d, c = pair
    return 26*d[0]+5*c[0]-10*sum(c[1:])


def cut_bound(pair):
    d, c = pair
    return min(d) >= max(map(abs, c))


def test(levels, power, expected):
    j, f, g = operators(levels)
    for arr in (j, f, g, [a-b for a, b in zip(j, f)], [a-b for a, b in zip(j, g)]):
        assert cut_bound(ghz(arr))
    x, y, z = map(lambda a: witness(ghz(a)), (j, f, g))
    assert Q(y, x) == Q(*expected) and z > 0 and y**power+z**power > 2*x**power


def pauli():
    # The functional is zero off the stabilizer, and +1 on every
    # stabilizer except the generator at the hub.
    adj = (4, 4, 3)
    for sites in product(tuple(product((1, 2, 3), (1, -1))), repeat=3):
        value = 0
        for s in range(8):
            z = sum(((a & s).bit_count() % 2) << i for i, a in enumerate(adj))
            v = signed(s)*(-1)**(s.bit_count()+(z & s).bit_count()//2+(s == 4))
            for i, (axis, sign) in enumerate(sites):
                letter = ((s >> i) & 1)+2*((z >> i) & 1)
                if letter:
                    v *= sign*(letter == axis)
            value += v
        assert value >= 0
    x, y, z = (sum(t)-2*t[4] for t in operators())
    assert (x, y, z) == (16, 18, 2)
    assert x**6-(y**6+z**6)//2 == -228928


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    pauli()
    assert 3*Q(9, 4) < Q(13, 5)**2
    test(None, 19, (109, 105))
    test((Q(3, 4), Q(3, 4), Q(1, 50)), 640, (208397, 208165))
    t = Q(1, 2449**640)
    u = t/2
    v = (t-u)/(1-t*u)
    assert (u+v)/(1+u*v) == t
    assert (1-u*t)/(1-u) < 1+Q(1, 2449) < Q(208397, 208165)**640/2
    print('216 Pauli products, cut bounds, signed corners and three obstructions verified.')
