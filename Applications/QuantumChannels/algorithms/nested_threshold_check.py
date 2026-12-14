"""Exact checks of nested-thresholds.md with formal bases of the zero hyperplanes.

The checks use triangular kernel bases for the coordinate identities. Positivity of
the bases used in the proof is a separate geometric assertion.
"""

from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import prod

from squarefree import _bits, _subsets


def subsets(s):
    yield 0
    yield from _subsets(s)


def check(extra, exponents):
    # Initial components {0}, {1}, then add {2,3} to the first and {4} to
    # the second. Sites {5,6,7} join the resulting components at threshold.
    edges = [(0, 2), (0, 3), (1, 4), (2, 5), (4, 5), (3, 6), (6, 7)]
    adj = [0] * 8
    for i, j in edges + list(extra):
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    nodes = [(1, ()), (2, ()), (12, (1,)), (16, (2,)), (224, (13, 18))]
    t = {}
    lam, rho, scale, forms = {}, {}, {}, {}
    count = blocks = 0

    @cache
    def boundary(s):
        out = 0
        for j in _bits(s):
            out ^= adj[j.bit_length() - 1]
        return out

    @cache
    def sign(s):
        k = s & -s
        if not k:
            return 1
        return sign(s ^ k) * (1 if k & boundary(s ^ k) else -1)

    def contacts(h, a):
        return [j for j in _bits(a) if adj[j.bit_length() - 1] & h]

    def monomial(s):
        return prod((t[k] for k in _bits(s)), start=Q(1))

    def evaluate(table, flip=0):
        return sum(v * sign(s) * (-1)**((s & flip).bit_count()) for s, v in table.items())

    @cache
    def mu(h, a):
        return evaluate({s: monomial(s) for s in subsets(h)}, boundary(a))

    @cache
    def factor(h, a):
        return prod(lam[h] / mu(h, j) for j in _bits(a))

    def f(h, a):
        return factor(h, a) * mu(h, a) / lam[h]

    def tensor(left, right):
        return {u | v: a * b for u, a in left.items() for v, b in right.items()}

    @cache
    def basis(h, a):
        # A formal basis Z obtained by subtracting the witness times identity.
        c, children = forms[h]
        hit = bool(contacts(h, a))
        k = scale[h] if hit else 1
        out = {}
        for s in subsets(c):
            for row in product(*(basis(i, s | a).items() for i in children)):
                mask, column = s, {s: k}
                for u, col in row:
                    mask |= u
                    column = tensor(column, col)
                if not hit:
                    if mask:
                        column[0] = column.get(0, 0) - evaluate(column)
                    else:
                        column = {0: lam[h]}
                out[mask] = column
        return out

    @cache
    def coordinates(h, a):
        c, children = forms[h]
        hit = bool(contacts(h, a))
        out = {}
        for s in subsets(c):
            row = {s: factor(h, a) * monomial(s) / (scale[h] if hit else 1)}
            for i in children:
                row = tensor(row, {m: v / factor(i, a | s)
                                   for m, v in coordinates(i, a | s).items()})
            out.update(row)
        if not hit:
            out[0] = Q(1)
        return out

    for (c, children), e in zip(nodes, (*exponents, 0)):
        h = c | sum(children)
        forms[h] = c, children
        rho[h] = prod(lam[i] for i in children)
        scale[h] = Q(1, 8**e) if e else Q(0)
        lam[h] = rho[h] * scale[h]
        # Solve directly for the final coherence in this group.
        last = 1 << (c.bit_length() - 1)
        for j in _bits(c ^ last):
            t[j] = prod(factor(i, j) for i in children) * Q(1, 8)
        rest = {s: monomial(s) for s in subsets(h ^ last)}
        t[last] = (evaluate(rest) - lam[h]) / evaluate(rest, boundary(last))
        assert 0 < t[last] < 1 and mu(h, 0) == lam[h]
        for a in subsets(255 ^ h):
            p = prod(factor(i, a) for i in children)
            total = sum(sign(s) * monomial(s) * (-1)**((boundary(a) & s).bit_count())
                        * prod(f(i, s | a) / factor(i, s) for i in children)
                        for s in subsets(c))
            assert total == p * mu(h, a) / rho[h]
            count += 1
            if not e:
                continue
            k = len(contacts(h, a))
            if k <= 1:
                assert f(h, a) == 1
            v = coordinates(h, a)
            assert all(isinstance(w, Q) for w in v.values())
            reconstructed = dict.fromkeys(subsets(h), 0)
            for m, col in basis(h, a).items():
                for r, b in col.items():
                    reconstructed[r] += v[m] * b
                if not k:
                    assert evaluate(col) == (0 if m else lam[h])
                else:
                    assert evaluate(col, boundary(a)) in (-lam[h], 0, lam[h])
            assert all(w == factor(h, a) * monomial(r) for r, w in reconstructed.items())
            blocks += len(v)
    # Independent full spectrum from signed stabilizer coefficients.
    spectrum = [sign(s) * monomial(s) for s in range(256)]
    for j in _bits(255):
        for a in subsets(255 ^ j):
            u, v = spectrum[a], spectrum[a | j]
            spectrum[a], spectrum[a | j] = u + v, u - v
    assert spectrum[0] == 0 and min(spectrum[1:]) > 0
    return count, blocks


if __name__ == '__main__':
    options = [(3, 5), (2, 6), (4, 6), (0, 7), (1, 7), (5, 7)]
    cases = sums = coordinates_checked = 0
    for mask in range(1 << len(options)):
        extra = [edge for j, edge in enumerate(options) if mask >> j & 1]
        for exponents in ((1, 2, 3, 5), (5, 3, 2, 1)):
            a, b = check(extra, exponents)
            cases += 1
            sums += a
            coordinates_checked += b
    print(cases, 'thresholds,', sums, 'flipped sums,', coordinates_checked, 'coordinates')
