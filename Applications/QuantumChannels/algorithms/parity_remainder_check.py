"""Exact checks for the parity remainder and its two different preparations."""

from fractions import Fraction as Q
from itertools import product

import numpy as np


T_RATE = Q(9, 41)
DELTA = Q(1, 41)
EPS = Q(1, 4096)
EDGES = [(0, 1), (0, 2), (1, 3), (2, 3), (1, 5), (2, 5), (3, 4)]


def words():
    """Work on sites 1,...,5. All displayed products are real."""
    i = np.eye(2, dtype=np.int64)
    z = np.diag([1, -1])
    x = np.array([[0, 1], [1, 0]])

    def pauli(xs=(), zs=()):
        out = np.array([[1]])
        for j in range(1, 6):
            out = np.kron(out, (x if j in xs else i) @ (z if j in zs else i))
        return out

    ident = pauli()
    a = pauli(zs=(1, 2))
    b = pauli((3,), (4,))
    c = pauli((1, 2), (1, 2))
    d = pauli((4, 5), (3,))
    generators = {j: pauli([j], [u+v-j for u, v in EDGES if j in (u, v) and u])
                  for j in range(1, 6)}
    assert all(np.array_equal(w @ w, ident) for w in (a, b, c, d))
    k = generators
    assert np.array_equal(a @ b, k[3])
    assert np.array_equal(a @ c, k[1] @ k[2])
    assert np.array_equal(a @ d, k[4] @ k[5])
    assert all(np.array_equal(u @ v, v @ u) for u, v in product((a, b, c, d), repeat=2))

    f = a @ b + b @ c + c @ d - d @ a
    assert np.array_equal(f @ f, 4*ident)
    assert all(np.array_equal(f @ u, u @ f) for u in [a, *k.values()])
    assert np.trace(f) == 0
    # Local compatibility of consecutive strings, including the two Y's in C.
    axes = ['ZZIII', 'IIXZI', 'YYIII', 'IIZXX']
    for u, v in zip(axes, axes[1:] + axes[:1]):
        assert all(x == y or 'I' in (x, y) for x, y in zip(u, v))
    for sign in (-1, 1):
        total = sum((ident + sign*s*u) @ (ident + e*u @ v) for u, v, s, e in
                    [(a, b, 1, 1), (b, c, -1, 1), (c, d, 1, 1), (d, a, -1, -1)])
        assert np.array_equal(total, 4*ident + f + sign*2*a)
    assert np.trace((ident - f) @ (4*ident + f)) == 0

    # Resolve F along one of three binary sector observables. In every
    # cut its restrictions commute with those of both surviving words.
    ab, bc, cd, ad = a @ b, b @ c, c @ d, a @ d
    ac, bd = a @ c, b @ d
    strings = {
        'ac': (ac, 'XXIII'), 'bd': (bd, 'IIYYX'), 'both': (ac @ bd, 'XXYYX'),
        'ab': (ab, 'ZZXZI'), 'bc': (bc, 'YYXZI'), 'ad': (ad, 'ZZZXX')
    }

    def commute(x, y, cut):
        return sum(i != j and 'I' not in (i, j) and on
                   for i, j, on in zip(x, y, cut)) % 2 == 0

    for cut in product((0, 1), repeat=5):
        if cut[0] == cut[1]:
            names = 'ac', 'ab', 'ad'
            sign = -1
        elif cut[2] == cut[3]:
            names = 'bd', 'bc', 'ab'
            sign = 1
        else:
            names = 'both', 'ab', 'bc'
            sign = 1
        (s, axis), (u, left), (v, right) = [strings[name] for name in names]
        assert np.array_equal(f, (ident+s) @ u + sign*(ident-s) @ v)
        for party in (cut, tuple(1-x for x in cut)):
            assert commute(axis, left, party) and commute(axis, right, party)

    # Check the joint stabilizer signs.
    for bits in product((0, 1), repeat=5):
        signs = [1 if not e else -1 for e in bits]
        u, v = signs[0]*signs[1], signs[3]*signs[4]
        assert abs(signs[2]*(1+u) + v*(u-1)) == 2
    return k, ident, f


def six():
    k, ident, f = words()
    t = T_RATE
    assert (1-DELTA)**2 == 1-t*t
    u = (1+EPS)**5-1
    assert 4*t+(1+t)*u < 1
    # Sum the contributions to E, recording the part using X on site 0.
    eta = Q(0)
    m = Q(1)
    for mask in range(1, 32):
        if (mask & 3).bit_count() % 2:
            continue
        weight = EPS**mask.bit_count()
        eta += t*weight
        w = ident
        for j in k:
            if mask >> (j-1) & 1:
                w = w @ k[j]
        m += weight*int(np.trace((ident-f) @ w))/32
    assert m == 1 - EPS - EPS**3 - EPS**4 + EPS**2
    assert eta-DELTA*m < 0
    assert t-t*t+eta >= t*t*u
    return eta-DELTA*m


def eight():
    t = T_RATE
    rates = [t] + [EPS]*6 + [Q(0)]
    edges = EDGES+[(5, 6), (6, 7)]
    full = 255
    signs = []
    for s in range(256):
        e = sum((s >> i & 1)*(s >> j & 1) for i, j in edges)
        signs.append((-1)**(e+s.bit_count()))

    def tables():
        weights = [Q(1)]
        for x in rates:
            weights += [x*w for w in weights]
        return weights

    def z(mask, flips=0):
        return sum(signs[s]*(-1)**((s & flips).bit_count())*weights[s] for s in sub(mask))

    weights = tables()
    g, h = z(63), z(63, 1 << 5)
    rates[7] = (g-EPS*h)/(g+EPS*h)
    weights = tables()
    assert all(0 < x < 1 for x in rates)
    assert z(full) == 0 and all(z(full, s) > 0 for s in range(1, 256))

    # A mask plus a separate exponent at 0 represents a monomial.
    # Compute 1/Z with cap two at 0 by formal inversion.
    inv = {}
    physical = [Q(0)]*256
    formal = [Q(0)]*256
    special = []
    for i in range(3):
        for s in range(0, 256, 2):
            upper = s | int(i > 0)
            inv[i, s] = -sum(signs[a]*inv[i-(a & 1), s ^ (a & ~1)]
                             for a in sub(upper) if a) if upper else 1
            assert inv[i, s] >= 1
            mass = t**i*weights[s]*z((254 ^ s) | int(i < 2))
            assert mass >= 0
            if s == 128:
                special.append(mass)
            for a in sub(upper):
                physical[a] += mass*inv[i-(a & 1), s ^ (a & ~1)]
                # Coefficient of -b_0, indexed by the surviving H generators.
                if i == 2 and not (a & 1) and (a & 6).bit_count() % 2 == 0:
                    formal[a] += mass*inv[0, s ^ a]
    assert physical == weights
    assert formal == [t*t*x if not (a & 1) and (a & 6).bit_count() % 2 == 0 else 0
                      for a, x in enumerate(weights)]
    assert all(inv[i, s] == 1 for i in range(3) for s in (0, 128))
    a = rates[7]*z(127)
    w = t*t*rates[7]*z(126)
    assert special == [a, t*a, w]
    p = sum(special)
    q = t*a+w
    assert p > Q(997, 1000) and 0 < 4*q < p and 3*(1-p) < DELTA*p
    return p, q/p, 3*(1-p)-DELTA*p


def sub(mask):
    a = mask
    while a:
        yield a
        a = (a-1) & mask
    yield 0


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    print('Six sites, normalized witness value', float(six()))
    p, t, value = eight()
    print('Eight sites, mass, conditional rate and upper bound', *map(float, (p, t, value)))
