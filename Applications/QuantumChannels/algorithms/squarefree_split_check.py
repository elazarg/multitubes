"""Exact checks of the ordinary power series and the last-type splitting argument."""

from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import prod

from squarefree import _subsets, _tables


# The fifth terminal and two right sites can each occur through degree three.
powers = list(product(range(4), repeat=3))
splits = [[(i, k-i) for i, x in enumerate(powers) if all(a <= b for a, b in zip(x, y))]
          for k, y in enumerate(powers)]
one = [1] + [0]*63


def mul(a, b):
    return [sum(a[i]*b[j] for i, j in pairs) for pairs in splits]


def parts(mask):
    yield 0
    yield from _subsets(mask)


def reserve(rows):
    """Extract Z_B/Z and the sign ratios by division, directly from graph signs."""
    adj = [sum(1 << (5+j) for j, row in enumerate(rows) if row >> i & 1)
           for i in range(5)] + list(rows)
    signs = _tables(adj)[1]
    z = [[signs[s + 16*w + 32*x + 64*y] if max(w, x, y) < 2 else 0
          for w, x, y in powers] for s in range(16)]
    inv = [1]
    for pairs in splits[1:]:
        inv.append(-sum(z[0][i]*inv[j] for i, j in pairs if i))
    r = [[(-1)**s.bit_count()*a for a in mul(row, inv)] for s, row in enumerate(z)]
    q = [one]
    for s in range(1, 16):
        products = [mul(r[u], q[s ^ u]) for u in _subsets(s)]
        q.append([sum((-1)**(u.bit_count()+1)*v for u, v in zip(_subsets(s), values))
                  for values in zip(*products)])
    available = [sum(a)*4 for a in zip(*(mul(r[u], q[15 ^ u]) for u in _subsets(15)))]
    for u in _subsets(15):
        if u.bit_count() % 2:
            continue
        # Track the terms with precisely one factor using the fifth terminal.
        base, single, total = one, [0]*64, one
        for i in range(4):
            if u >> i & 1:
                a = r[1 << i]
                zero = a[:16] + [0]*48
                higher = [0]*16 + a[16:]
                single = [x+y for x, y in zip(mul(single, zero), mul(base, higher))]
                base, total = mul(base, zero), mul(total, a)
        price = [4*x+y for x, y in zip(total, single)]
        cost = mul(price, q[15 ^ u])
        available = [a-b for a, b in zip(available, cost)]
        for k, (w, x, y) in enumerate(powers):
            active = [(row, e) for row, e in zip(rows, (x, y)) if e]
            if not all(row & u for row, e in active):
                continue
            b = prod(2*e for row, e in active if row & 16)
            if w == 0:
                assert price[k] >= 4 << len(active)
            elif w == 1 and b > 1:
                assert price[k] >= (5*b) << len(active)
    assert min(available) >= 0
    return len(available)


def words(rates):
    """Expand the unnormalized copy factors directly, with rational coherences."""
    mask = (1 << len(rates))-1
    weights = {s: prod(t for i, t in enumerate(rates) if s >> i & 1) for s in parts(mask)}
    even, odd = (sum(a for s, a in weights.items() if s.bit_count() % 2 == p)
                 for p in range(2))
    ratio = even / odd
    for word in parts(mask):
        c, j = (sum(a*(-1)**(word & s).bit_count() for s, a in weights.items()
                    if s.bit_count() % 2 == p) / odd for p in range(2))
        e = ratio-c
        assert e >= 0 and 1-ratio*e >= abs(j)
        assert 1 == e*ratio + (1-ratio*e+j)/2 + (1-ratio*e-j)/2
    return mask+1


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    print(sum(reserve(rows) for rows in combinations_with_replacement(range(1, 32), 2)),
          "ordinary reserve coefficients checked")
    grid = [Fraction(t, 5) for t in range(5)]
    print(sum(words(rates) for n in range(2, 7)
              for rates in combinations_with_replacement(grid, n) if any(rates)),
          "diagonal words checked")
