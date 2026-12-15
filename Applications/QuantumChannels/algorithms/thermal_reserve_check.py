"""Exact small graph tests and numerical checks of the extremal phase law."""

from cmath import exp
from fractions import Fraction as Q
from itertools import product
from math import atan, pi, prod, tan


def subsets(mask):
    part = mask
    while part:
        yield part
        part = (part - 1) & mask
    yield 0


def components(mask, edges):
    while mask:
        part = mask & -mask
        while True:
            more = part
            for e in edges:
                if part & e:
                    more |= e & mask
            if more == part:
                break
            part = more
        yield part
        mask ^= part


def graphs():
    """Ordered colours, with vertex zero as the centre."""
    for n in range(2, 6):
        full = (1 << n) - 1
        for side in subsets(full ^ 1):
            possible = [1 << i | 1 << j for i in range(n) for j in range(n)
                        if side >> i & 1 and not side >> j & 1]
            for choice in range(1 << len(possible)):
                edges = [e for i, e in enumerate(possible) if choice >> i & 1]
                if next(components(full, edges)) == full:
                    yield n, side, edges


def mass(r, binary):
    u = [(1 - x) / (1 + x) for x in r]
    return Q(1) / (prod(1 + x for x in u) if binary else 1 + sum(u))


def check_phase(r):
    """Find B=1 by monotone bisection and check all subset moments."""
    n = len(r)
    law = []
    for k in range(n + 1):
        lo, hi = -pi, pi
        for _ in range(65):
            theta = (lo + hi) / 2
            argument = theta + sum(2 * atan((1-x)/(1+x)*tan(theta/2)) for x in r)
            if argument < 2*pi*(k - n//2):
                lo = theta
            else:
                hi = theta
        z = exp(1j * theta)
        phases = [(x + z) / (1 + x*z) for x in r]
        assert abs(z * prod(phases) - 1) < 1e-11
        weight = 1 / (1 + sum((1-x*x)/abs(1 + x*z)**2 for x in r))
        law.append((weight, phases))
        if k == n//2:
            assert abs(weight - mass(r, False)) < 1e-12
        else:
            prefix, value = 1, 1
            for x, y in zip(r, phases):
                value += prefix * (y-x)/(1+x)
                prefix *= y
            assert abs(value) < 1e-11
    for bits in product((0, 1), repeat=n):
        def moment(xs):
            return prod(x for x, b in zip(xs, bits) if b)
        assert abs(sum(w * moment(xs) for w, xs in law) - moment(r)) < 1e-11


def check_graph(n, side, edges):
    h = (1 << n) - 2
    nb = sum(e ^ 1 for e in edges if e & 1)
    f = h ^ nb
    parts = list(components(h, edges))
    coeff = [prod((Q(1, 3*n+i) for i in range(1, n) if s >> i & 1), start=Q(1))
             for s in range(h + 2)]

    def spectrum(mask, cut):
        # Direct Y parity on the transposed qubits of each stabilizer word.
        words = []
        for s in subsets(mask):
            y = 0
            for e in edges:
                if e & s == e:
                    y ^= e
            words.append((s, (-1)**((y & cut).bit_count() + s.bit_count()) * coeff[s]))
        return {x: sum(c * (-1)**(s & x).bit_count() for s, c in words)
                for x in subsets(mask)}

    z = spectrum(h, side)
    assert min(z.values()) == z[0] > 0
    t = z[0] / z[nb]
    a = z[0] / spectrum(f, side)[0]
    r = []
    scales = []
    for part in parts:
        z = spectrum(part, side)
        r.append(z[0] / z[part & nb])
        scales.append(z[0] / spectrum(part & f, side)[0])
    assert t == prod(r) and a == prod(scales)
    for s in subsets(h):
        coeff[s | 1] = t * coeff[s]
    limit = (1 + t) / 2
    count = 0
    for cut in subsets(h):
        direct = spectrum(h | 1, cut)
        base = spectrum(f, cut)
        ratios = []
        for part, scale in zip(parts, scales):
            numerator = spectrum(part, cut)
            denominator = spectrum(part & f, cut)
            ratios.append({x: y / (scale * denominator[x & f])
                           for x, y in numerator.items()})
        for x in subsets(h):
            scale = a * base[x & f]
            diag = prod(z[x & part] for z, part in zip(ratios, parts))
            off = t * prod(z[(x ^ (cut & nb)) & part] for z, part in zip(ratios, parts))
            assert direct[x] == scale * (diag - off) >= 0
            assert direct[x | 1] == scale * (diag + off) >= 2 * limit * scale
            if x == 0 and cut == (h ^ side):
                assert direct[x | 1] == 2 * limit * scale
            if cut == side and all(x & part in (0, part & nb) for part in parts):
                target = prod(y for y, part in zip(r, parts) if x & part)
                assert diag * target == 1 and off == target
            m, c, s = Q(1), t, []
            for part, z, ri in zip(parts, ratios, r):
                pair = [x & part, (x ^ nb) & part]
                m *= min(z[i] for i in pair)
                low, high = sorted(z[i ^ (cut & nb & part)] for i in pair)
                s.append(low / high)
                assert s[-1] >= ri
                c *= high
            assert m >= 1 and t / prod(s) <= c <= m
            for binary in (False, True):
                lam = mass(r, binary)
                assert c - lam + 2 * max(0, lam - c * mass(s, binary)) <= m - lam
            count += 1
    return count


if __name__ == '__main__':
    counts = [check_graph(*g) for g in graphs()]
    print(len(counts), 'centred graphs,', sum(counts), 'pairs of eigenvalues')
    for size in range(1, 11):
        check_phase([0.0] * size)
        check_phase([(i+1)/(size+2) for i in range(size)])
    print('Phase laws verified through ten branches')
