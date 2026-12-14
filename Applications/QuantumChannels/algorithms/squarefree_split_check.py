"""Exact checks of the ordinary power series and successive splitting."""

from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import prod

from squarefree_twins_check import multiply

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


def inverse(a):
    """Reciprocal in a squarefree algebra with rational coefficients."""
    out = [1/a[0]]
    for s in range(1, len(a)):
        out.append(-sum(a[u]*out[s ^ u] for u in _subsets(s))/a[0])
    return out


def signed(free, fixed):
    """Five formal terminals, formal right sites and previously evaluated right sites."""
    result = []
    for mask in range(32 << len(free)):
        left, right = mask & 31, mask >> 5
        parity = mask.bit_count() + sum((left & m).bit_count()
                                        for i, m in enumerate(free) if right >> i & 1)
        val = Fraction((-1)**parity)
        for m, t in fixed:
            val *= 1-(-1)**(m & left).bit_count()*t
        result.append(val)
    return result


def successive(types, rates):
    """Verify the mixed quotient after each split by direct division on the new graph."""
    fixed = []
    checked = 0
    for i, neighbors in enumerate(types):
        free = types[i+1:]
        den = signed(free, fixed)
        old = inverse(signed(free + (neighbors,), fixed))
        n = len(den)
        flipped = [a*(-1)**(s & neighbors).bit_count() for s, a in enumerate(den)]
        ratio = multiply(old[:n], flipped)
        assert ratio[0] == 1 and min(ratio) >= 0
        assert multiply(old[:n], ratio) == old[n:]
        weights = [prod(t for j, t in enumerate(rates[i]) if s >> j & 1)
                   for s in range(1 << len(rates[i]))]
        even, odd = (sum(a for s, a in enumerate(weights) if s.bit_count() % 2 == p)
                     for p in range(2))
        tau = odd/even
        g = inverse([int(s == 0)-tau*a for s, a in enumerate(ratio)])
        assert min(g) >= 0
        # These are the multipliers of F_0 in the diagonal identity.
        assert [a-int(s == 0) for s, a in enumerate(g)] == [
            tau*a for a in multiply(g, ratio)]
        fixed.extend((neighbors, t) for t in rates[i])
        new = inverse(signed(free, fixed))
        assert [a*even for a in new] == multiply(g, old[:n])
        # Check every new copy mask, distinguishing even and odd selections.
        # The unselected factor of the old numerator uses the two old coefficients.
        z = [a+tau*b for a, b in zip(old[:n], multiply(g, old[n:]))]
        y = [tau*b for b in multiply(g, old[:n])]
        for s, weight in enumerate(weights):
            base, scale = (y, odd) if s.bit_count() % 2 else (z, even)
            assert [a*weight for a in new] == [a*weight/scale for a in base]
            checked += n
    return checked


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    print(sum(reserve(rows) for rows in combinations_with_replacement(range(1, 32), 2)),
          "ordinary reserve coefficients checked")
    grid = [Fraction(t, 5) for t in range(5)]
    print(sum(words(rates) for n in range(2, 7)
              for rates in combinations_with_replacement(grid, n) if any(rates)),
          "diagonal words checked")

    rates = ((grid[1], grid[3]), (grid[0], grid[4], grid[2]), (grid[1], grid[2]))
    print(sum(successive((pair, triple, end), rates)
              for pair in range(32) if pair.bit_count() == 2
              for triple in (7, 25)
              for end in (15, 31)), "successive split coefficients checked")
