"""Check the three-axis identity and seek exact certificates of its odd part.

SciPy supplies candidates only. The verification uses Python integers and fractions.
"""

from fractions import Fraction
from itertools import combinations_with_replacement, product

from scipy.optimize import linprog
from scipy.sparse import csc_matrix

from incidence_split_check import sign, tables, times
from outerplanar_check import insert
from squarefree import _subsets, _tables


def columns(g):
    """Twirled product columns with Y at the final site and zero colour witness."""
    odd, h, _ = _tables(g)
    p = 1 << (len(g)-1)
    seen = set()
    for axes in product(range(3), repeat=len(g)-1):
        transverse = p + sum(1 << j for j, a in enumerate(axes) if a)
        y = p + sum(1 << j for j, a in enumerate(axes) if a == 2)
        group = (0, *(s for s in _subsets(transverse) if odd[s] & transverse == s & y))
        if group in seen:
            continue
        seen.add(group)
        chars = set()
        for t in range(2*p):
            values = tuple(sign(t & s) for s in group)
            if values in chars:
                continue
            chars.add(values)
            if not sum(h[s]*a for s, a in zip(group, values)):
                yield dict(zip(group, values))
            if len(chars) == len(group):
                break


def verify(g, target):
    # A rational reconstruction failure, like a solver failure, is inconclusive.
    candidates = list(columns(g))
    data, rows, offsets = [], [], [0]
    for col in candidates:
        data.extend(col.values())
        rows.extend(col)
        offsets.append(len(data))
    matrix = csc_matrix((data, rows, offsets), shape=(len(target), len(candidates)))
    result = linprog([0]*len(candidates), A_eq=matrix, b_eq=target)
    assert result.success, g
    total = [0]*len(target)
    odd, _, _ = _tables(g)
    for weight, col in zip(result.x, candidates, strict=True):
        if weight <= 0:
            continue
        q = Fraction(float(weight)).limit_denominator(100000)
        if not q:
            continue
        assert col[0] == 1
        for s, a in col.items():
            total[s] += q*a
            for t, b in col.items():
                assert s & odd[t] == t & odd[s]
                assert col[s ^ t] == a*b
    assert total == target, g


def check(g, contacts):
    B = 1 << len(g)
    H = g
    for mask in contacts:
        H = insert(H, mask)
    G = insert(H, 7*B)
    _, _, inv = _tables(G)
    _, rho = tables(H)
    F, ratio = tables(g)
    r = [ratio(m) for m in contacts]
    p = times(times(*r[:2]), r[2])
    R = rho(7*B)
    j = [n//2 for n in R[7*B:]]
    assert all(n >= 4*m for n, m in zip(j, p))
    # b = Z_B/Z_H, found directly by multiplying by the numerator.
    _, z, _ = _tables(g)
    _, _, recip = _tables(H)
    b = times(z + [0]*(7*B), recip)
    w = [n*(2-sign(k//B))//2 for k, n in enumerate(R)]
    w[0] = 1
    w[7*B:] = [0]*B
    zpart = times(w, recip)
    target = [0]*(16*B)
    J = times(j, F)
    for t in range(8):
        # Select terminal mask t. Index the background by omitted sites.
        base = (7 ^ t)*B
        for m in range(B):
            idx = base+m
            odd = t.bit_count() % 2
            y0 = J[m] if not t else 0
            y1 = recip[idx] if odd else 0
            x0 = (2*J[m]-recip[idx]) if not t else (-recip[idx] if not odd else 0)
            x1 = 0 if odd else recip[idx]
            assert zpart[idx]+x0+y0 == inv[idx+8*B]
            assert x1+y1 == inv[idx]
            target[(8*B-1) ^ idx] = y0
            target[(16*B-1) ^ idx] = y1
    assert times(b, F + [0]*(7*B)) == tuple(recip)
    verify(G, target)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    count = 0
    for n in range(5):
        for width in range(n+1):
            masks = range(1 << width)
            for rows in combinations_with_replacement(masks, n-width):
                g = (0,)*width
                for m in rows:
                    g = insert(g, m)
                for triple in combinations_with_replacement(masks, 3):
                    check(g, triple)
                    count += 1
        print(n, 'background sites,', count, 'cumulative cases', flush=True)
