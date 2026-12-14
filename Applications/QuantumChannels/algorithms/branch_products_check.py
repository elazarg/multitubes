"""Certify the parallel-path remainders by rational sums of Pauli product orbits."""

from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import comb, isqrt

from odd_parity_check import coefficients, graph, insert, sign
from squarefree import _subsets, _tables


def tilted(k, size, odd, h):
    """Twelve times one padded product, before permutation averaging."""
    # Signed squared Bloch entries in I, X, Z, Y order.
    q = Fraction
    a = (1, 0, 0, -1)
    b = (1, q(1, 3), q(2, 3), 0)
    x = (1, q(1, 2), 0, q(1, 2))
    v = (1, -q(3, 4), 0, -q(1, 4))
    pad = [(1, 1, 0, 0)]*(size-2)+[(1, 0, 1, 0)]*(k-size)
    axes = [a, b, b]+pad+[x, x]+pad+[v]
    assert all(sum(map(abs, row[1:])) == 1 for row in axes)
    result = []
    for s, t in enumerate(odd):
        z = 144*h[s]*sign(s)*(-1)**((s & t).bit_count()//2)
        for i, row in enumerate(axes):
            z *= row[((s >> i) & 1)+2*((t >> i) & 1)]
            if not z:
                break
        r = isqrt(int(abs(z)))
        assert r*r == abs(z)
        result.append(r if z >= 0 else -r)
    return result


def groups(k, odd):
    """Common local axes, up to permuting branches, with v transverse."""
    seen = set()
    for pairs in combinations_with_replacement(list(product((1, 2, 3), repeat=2)), k):
        for a, v in product((1, 2, 3), (1, 3)):
            axes = [a]+[u for u, w in pairs]+[w for u, w in pairs]+[v]
            x = sum(1 << i for i, p in enumerate(axes) if p & 1)
            y = sum(1 << i for i, p in enumerate(axes) if p == 3)
            group = (0, *(s for s in _subsets(x) if odd[s] & x == s & y))
            if group not in seen:
                seen.add(group)
                yield group


def solve(rows, target, candidate):
    """Solve the proposed support over the rationals, dropping free variables."""
    basis = {}
    active = [j for j, x in enumerate(candidate) if x > 0]
    for row, rhs in zip(rows, target, strict=True):
        eq = {j: Fraction(row[j]) for j in active if row[j]}
        rhs = Fraction(rhs)
        while eq:
            j = min(eq)
            scale = eq.pop(j)
            if j not in basis:
                basis[j] = ({i: x/scale for i, x in eq.items()}, rhs/scale)
                break
            other, value = basis[j]
            rhs -= scale*value
            for i, x in other.items():
                eq[i] = eq.get(i, 0)-scale*x
                if not eq[i]:
                    del eq[i]
        else:
            assert not rhs
    weights = [Fraction(0)]*len(candidate)
    for j in sorted(basis, reverse=True):
        eq, rhs = basis[j]
        weights[j] = rhs-sum(weights[i]*x for i, x in eq.items())
    return weights


def check(k):
    from scipy.optimize import linprog

    v = 2 << (2*k)
    edges = [(j, i+k) for i in range(1, k+1) for j in (0, i)]
    old = graph(2*k+1, edges)
    n = (2 << k)-1
    odd, h, _ = _tables(insert(old, n))
    # An invariant operator is determined by sums within each orbit of masks.
    types, ix = {}, []
    for s in range(2*v):
        word = [((s >> i) & 1)+2*((s >> (i+k)) & 1) for i in range(1, k+1)]
        ix.append(types.setdefault((s & 1, s // v, *sorted(word)), len(types)))

    def sums(column):
        result = [0]*len(types)
        for s, val in column:
            result[ix[s]] += val
        return tuple(result)

    target = list(sums(enumerate(coefficients(old, n))))
    for size in range(2, k+1, 2):
        raw = tilted(k, size, odd, h)
        for i, val in enumerate(sums(enumerate(raw))):
            target[i] -= comb(k, size)*3**(k-size)*val

    columns = set()
    for group in groups(k, odd):
        assert all(s & odd[t] == t & odd[s] for s in group for t in group)
        # Restrictions of binary characters to a locally commuting subgroup.
        chars = set()
        for z in range(2*v):
            vals = tuple(sign(s & z) for s in group)
            if vals in chars:
                continue
            chars.add(vals)
            if sum(t*h[s] for s, t in zip(group, vals)) == 0:
                columns.add(sums(zip(group, vals)))
            if len(chars) == len(group):
                break
    rows = list(zip(*sorted(columns)))
    solution = linprog([0]*len(columns), A_eq=rows, b_eq=target)
    assert solution.success
    weights = solve(rows, target, solution.x)
    assert min(weights) >= 0
    for row, value in zip(rows, target, strict=True):
        assert sum(w*t for w, t in zip(weights, row, strict=True) if t) == value
    print(k, 'branches:', len(types), 'mask orbits,', len(columns), 'Pauli columns,',
          sum(bool(w) for w in weights), 'used', flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    for k in range(2, 7):
        check(k)
