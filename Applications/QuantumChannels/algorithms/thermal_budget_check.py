"""Exact primal and dual certificates for thermal-budget.md. No LP solver needed."""

from fractions import Fraction as F
from itertools import permutations, product
from pathlib import Path

from squarefree import _tables


GRAPH = (96, 160, 192, 224, 224, 27, 29, 30)
ODD, H, _ = _tables(GRAPH)
Z = [1, -8, 4, -20, 6, 16, 4, -4, 1]
LOW = F(128224256235, 10**12)
HIGH = LOW + F(1, 10**12)


def sign(i):
    return (-1)**i.bit_count()


def sum_by_degree(v):
    return [sum(a for i, a in enumerate(v) if i.bit_count() == k) for k in range(9)]


def bounds(p):
    """Enclose a polynomial on the entire root interval."""
    return (sum(a*(LOW if a >= 0 else HIGH)**i for i, a in enumerate(p)),
            sum(a*(HIGH if a >= 0 else LOW)**i for i, a in enumerate(p)))


def threshold():
    assert sum_by_degree(H) == Z
    assert sum(a*LOW**i for i, a in enumerate(Z)) > 0
    assert sum(a*HIGH**i for i, a in enumerate(Z)) < 0
    assert bounds([i*Z[i] for i in range(1, 9)])[1] < 0
    for mask in range(1, 256):
        p = sum_by_degree([s*sign(i & mask) for i, s in enumerate(H)])
        assert bounds(p)[0] > 0


def subgroups():
    """All maximal local axis choices, with duplicates removed."""
    groups = set()
    for axes in product((1, 2, 3), repeat=8):
        x = sum(1 << i for i, a in enumerate(axes) if a & 1)
        y = sum(1 << i for i, a in enumerate(axes) if a == 3)
        groups.add(tuple(s for s in range(256) if not s & ~x and ODD[s] & x == s & y))
    return groups


def dual(w, omit, groups):
    # Test all characters, including the ones outside the all-minus face.
    for group in groups:
        for bits in range(256):
            assert sum(w[s]*sign(s & bits) for s in group) >= 0
    prices = [sum(w[t << 5]*sign(t & x) for t in range(8)) for x in range(8)]
    assert prices == ([8, 0, 0, 0, 0, 0, 0, 8] if omit else [0, 8, 8, 0, 8, 0, 0, 0])
    p = sum_by_degree(w)
    assert p == ([2, -10, 2, -32, 40, 2, -6, 0, 2] if omit
                 else [3, -12, -12, -30, 4, -24, 24, 2, -3])
    return p


def symmetries(omit):
    for p in permutations(range(3)):
        if omit and p[2] != 2:
            continue
        for b in [0, 1]:
            perm = [2-p[2-i] for i in range(3)]+[3+b, 4-b]+[j+5 for j in p]
            lut = [sum(1 << j for i, j in enumerate(perm) if s >> i & 1)
                   for s in range(256)]
            assert all(lut[row] == GRAPH[perm[i]] for i, row in enumerate(GRAPH))
            yield lut


def orbit(line, maps):
    # Each signed integer represents a generator and its character value.
    col = {0: 1}
    for entry in map(int, line.split()):
        v = abs(entry)
        assert 0 < v < 256 and v not in col
        assert all(ODD[s] & v == ODD[v] & s for s in col)
        col.update({v ^ s: a if entry > 0 else -a for s, a in col.items()})
    assert sum(H[s]*a for s, a in col.items()) == 0
    values = [0]*256
    for perm in maps:
        for s, a in col.items():
            values[perm[s]] += a
    return values


def residual(p):
    p = list(p)
    while len(p) > 8:
        v = p.pop()
        for i, a in enumerate(Z[:-1]):
            p[len(p)-8+i] -= v*a
    return p


def budget(omit, numerator):
    """Stabilizer coefficients multiplied by eight and by the ratio denominator."""
    den = [0, 6, 0, 2] if omit else [0, 12, -12, 0]
    lo, hi = bounds(numerator)
    dlo, dhi = bounds(den)
    assert dlo > 0 and lo > 0
    assert ((F(89719, 100000) < lo/dhi <= hi/dlo < F(89720, 100000)) if omit else
            (F(89542, 100000) < lo/dhi <= hi/dlo < F(89543, 100000)))
    target = []
    for s in range(256):
        row = [0]*12
        for i, c in enumerate(den):
            row[s.bit_count()+i] += 8*c
        if not s & 31:
            for x in range(7):
                if omit and x == omit:
                    continue
                # D(x)-D(-), with x indexing the ordinary minus set.
                for t in range(8):
                    factor = sign(s >> 5 & x)*(sign(t & x)-sign(t))
                    for i, a in enumerate(numerator):
                        row[t.bit_count()+i] -= factor*a
        target.append(residual(row))
    return target


def check_solution(cols, rhs):
    """Solve for orbit weights over Q[t]/(Z) and verify positivity at the root."""
    n = len(cols)
    mat = [list(map(F, row))+list(map(F, y))
           for row, y in zip(zip(*cols), rhs, strict=True)]
    for j in range(n):
        i = next(i for i in range(j, len(mat)) if mat[i][j])
        mat[j], mat[i] = mat[i], mat[j]
        pivot = mat[j]
        v = pivot[j]
        pivot[j:] = [a/v for a in pivot[j:]]
        for i, row in enumerate(mat):
            if i != j and row[j]:
                c = row[j]
                row[j:] = [a-c*b for a, b in zip(row[j:], pivot[j:])]
    assert all(not any(row) for row in mat[n:])
    weights = [row[n:] for row in mat[:n]]
    assert all(bounds(w)[0] > 0 for w in weights)
    for s in range(256):
        actual = [F(0)]*8
        for col, w in zip(cols, weights):
            if col[s]:
                actual = [a+col[s]*b for a, b in zip(actual, w)]
        assert actual == rhs[s]


def check():
    threshold()
    groups = subgroups()
    certs = Path(__file__).with_name('thermal_budget.txt').read_text().split('omit ')[1:]
    assert len(certs) == 2
    for text, omit in zip(certs, (0, 4)):
        rows = text.splitlines()
        assert int(rows[0]) == omit
        w = [int(d)-4 for row in rows[1:9] for d in row]
        assert len(w) == 256
        num = dual(w, omit, groups)
        rhs = budget(omit, num)
        maps = list(symmetries(omit))
        cols = [orbit(line, maps) for line in rows[9:]]
        check_solution(cols, rhs)
        print(f'Omitted mask {omit or "none"}: {len(cols)} positive orbit weights, '
              f'{len(groups)} subgroups, {len(rhs)} coefficients')


if __name__ == '__main__':
    assert __debug__
    check()
