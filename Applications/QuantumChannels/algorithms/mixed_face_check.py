"""Exact checks of an eight-qubit obstruction on the mixed face."""

from fractions import Fraction
from itertools import product
from math import lcm

import numpy as np
from scipy.optimize import linprog

from mixed_colours_check import chars
from squarefree import _bits, _subsets
from spectral_difference_check import transform

GRAPH = (112, 176, 224, 192, 3, 7, 13, 14)
LEFT, RIGHT, FULL = 15, 240, 255
MIXED = {235: 0, 220: -1, 219: 1, 215: 0, 204: 2, 166: 2, 129: 2, 101: 2,
         66: 2, 59: -1, 56: -1, 51: 2, 40: 2, 28: -1, 24: 3, 20: 2}
WITNESS = {235, 220, 215, 59, 56, 28, 24}


def odd(s):
    return sum(1 << i for i, n in enumerate(GRAPH) if (n & s).bit_count() % 2)


def sign(s):
    return (-1) ** s.bit_count()


def mixed_operator(w):
    """Coefficients in (-1)^|S| K_S coordinates, including the two margins."""
    r = [0]*256
    for s, value in w.items():
        r[s] += value
        r[LEFT & s] -= value
        r[RIGHT & s] -= value
        r[0] += value
    return r


def spectrum(r):
    # The target has no selected vertex of odd degree. Every transpose fixes it.
    assert all(not (s & odd(s)) for s in range(256) if r[s])
    return transform(r.copy(), FULL)


def check_witness():
    assert set(MIXED) == {s for s in range(256) if s & LEFT and s & RIGHT and not s & odd(s)}
    assert all((s | odd(s)).bit_count() >= 6 for s in MIXED)
    assert sum(MIXED[s] for s in WITNESS) == -1
    assert all(sign(s)*v >= 0 for s, v in MIXED.items())
    # All choices of active sites and all nontrivial characters on the full kernels.
    triples = set()
    for mask in range(256):
        p = [x for x in _subsets(mask & LEFT) if not odd(x) & mask]
        q = [y for y in _subsets(mask & RIGHT) if not odd(y) & mask]
        if len(p)*len(q) > 1:
            triples.add(tuple(sorted(x | y for x in p for y in q)))
        for a, b in product(chars(p), chars(q)):
            assert sum(i*j for x, i in zip(p, a) for y, j in zip(q, b)
                       if x | y in WITNESS) >= 0
    assert triples == {(24, 40, 56), (51, 56, 59), (59, 219, 235),
                       (215, 219, 220), (28, 204, 220), (20, 24, 28)}
    r = mixed_operator(MIXED)
    d = spectrum(r)
    assert r[0] == 16 and d.count(0) == 50 and min(d) == 0
    assert all(d[s] == 0 for side in (LEFT, RIGHT) for s in _subsets(side))
    for s in MIXED:
        for x in range(256):
            if not s & x:
                assert sign(s)*sum(v*sign(x & u) for u, v in MIXED.items() if s & u == s) >= 0
    # Padding by pure columns leaves the mixed entries unchanged.
    for side in (LEFT, RIGHT):
        for s in _subsets(side):
            for u in (0, *_subsets(s)):
                r[u] += 64*sign(u)
    d = spectrum(r)
    assert all(d[x | y] >= d[x]+d[y] for x in range(256) for y in _subsets(FULL ^ x))
    assert all(sign(s)*v >= 0 for s, v in enumerate(r))
    for s in range(256):
        if not s & odd(s):
            for x in range(256):
                if not s & x:
                    assert sign(s)*sum(v*sign(x & u) for u, v in enumerate(r) if s & u == s) >= 0


def subspaces():
    spaces = {frozenset({0})}
    for x in range(1, 16):
        spaces.update({p | frozenset(u ^ x for u in p) for p in spaces})
    return sorted(sorted(p - {0}) for p in spaces if len(p) > 1)


def candidates(parts):
    for p in subspaces():
        constraints = [odd(x & part) ^ (odd(x) & part) for x in p for part in parts]
        q = [y for y in _subsets(RIGHT) if all(sign(y & c) == 1 for c in constraints)]
        for a, b in product(chars(p), chars(q)):
            yield dict(zip(p, a)), dict(zip(q, b))


def find(parts):
    terms = list(candidates(parts))
    a = np.zeros((256, len(terms)), dtype=int)
    for i, (p, q) in enumerate(terms):
        for x, y in product(p, q):
            a[x | y, i] = p[x]*q[y]
    target = [MIXED.get(s, 0) for s in range(256)]
    result = linprog(abs(a).sum(axis=0), A_eq=a, b_eq=target)
    assert result.success
    return [(Fraction(float(v)).limit_denominator(10**6), terms[i])
            for i, v in enumerate(result.x) if v > 1e-9]


def verify(parts, terms):
    """Independently check the parties, characters, commutators and all 256 sums."""
    assert sum(parts) == FULL and all(not (x & y) for x in parts for y in parts if x != y)
    den = lcm(*(weight.denominator for weight, _ in terms))
    total = [0]*256
    for weight, (p, q) in terms:
        assert weight > 0
        for group, side in ((p, LEFT), (q, RIGHT)):
            assert all(x and x & side == x for x in group)
            assert -1 in group.values()
            group = {0: 1, **group}
            assert all(group[x ^ y] == group[x]*group[y] for x, y in product(group, repeat=2))
        for x, y in product([0, *p], [0, *q]):
            # X and Z exchange precisely at these sites.
            bad = (x & odd(y)) | (y & odd(x))
            assert all((bad & part).bit_count() % 2 == 0 for part in parts)
            total[x | y] += int(den*weight)*p.get(x, 1)*q.get(y, 1)
    assert total == [den*v for v in mixed_operator(MIXED)]


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check_witness()
    remaining = set(range(1, 128))
    for pair in (3, 192):
        parts = [pair, *_bits(FULL ^ pair)]
        verify(parts, find(parts))
        remaining = {c for c in remaining if c & pair not in (0, pair)}
    assert len(remaining) == 32
    for c in sorted(remaining):
        parts = [c, FULL ^ c]
        verify(parts, find(parts))
    print("Verified the witness, spectrum, conditioning tests and all 127 cuts.")


if __name__ == "__main__":
    main()
