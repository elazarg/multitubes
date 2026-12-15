"""Exact finite checks for the repeated-hub formula."""

from fractions import Fraction as F
from itertools import product


def phases(m):
    """Character sum using a+b*w for w a primitive third root."""
    words = list(product(range(2), repeat=m))
    checked = 0
    for u, v in product(words, repeat=2):
        differences = [x-y for x, y in zip(u, v)]
        a, b = 1, 0
        for d in differences[:-1]:
            # Sum over 0, 1 and 2 times this independent angle.
            counts = [0]*3
            for j in range(3):
                counts[j*(d-differences[-1]) % 3] += 1
            c, e = counts[0]-counts[2], counts[1]-counts[2]
            a, b = a*c-b*e, a*e+b*c-b*e
        keep = u == v or {u, v} == {(0,)*m, (1,)*m}
        assert (a, b) == ((3**(m-1) if keep else 0), 0)
        checked += 1
    return checked


def star(base, n, l):
    """Choose R a power so all geometric budgets are rational."""
    R = F(base)**(2*n)
    root = F(base)**n
    cost = F(base)**(2*n-abs(l-n))
    x = root if l >= n else 1/root
    d, e = cost*x, cost/x
    assert d**l * e**(2*n-l) == R**(2*n)
    assert cost * F(base)**abs(l-n) == R
    assert d*x <= cost*R and d/x <= cost
    assert e*x <= cost and e/x <= cost*R
    # Sum of signal coefficients times the four rank-one matrices.
    phases = [(1, 0), (0, 1), (-1, 0), (0, -1)]
    value = [F(0)]*8
    for a, b in phases:
        weight = (R+a*a-b*b)/(4*R)
        for j, (s, t) in enumerate([(x, 0), (a, b), (a, -b), (1/x, 0)]):
            value[2*j] += weight*R*(a*s+b*t)
            value[2*j+1] += weight*R*(a*t-b*s)
    assert value == [0, 0, R, 0, 1, 0, 0, 0]


def projection(r):
    """Enumerate all sign choices for k=r^2 successive two-bit gradients."""
    # The balanced laws are (t,1-t,1-t,t)/2. Store t in units 1/(2r).
    unit = 2*r

    def visit(k, t, a, b):
        if not k:
            # The worst comparator is one of the endpoint laws. M = 2.
            assert min(a, b) >= -4*r*unit
            return 1
        count = 0
        for sign in (1, -1):
            x, y = sign*(unit-t), -sign*t
            assert t*x + (unit-t)*y == 0
            nxt = max(0, min(unit, t-sign))
            for u in (0, unit):
                # Squared distance cannot grow on projection.
                assert (nxt-u)**2 <= (t-sign-u)**2
            count += visit(k-1, nxt, a+x, b+y)
        return count

    return visit(r*r, r, 0, 0)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    print(sum(phases(m) for m in range(1, 8)), 'phase coefficients')
    cases = 0
    for base in (2, 3, 5, F(3, 2)):
        for n in range(1, 13):
            for l in range(2*n+1):
                star(base, n, l)
                cases += 1
    print(cases, 'star laws')
    print(sum(projection(r) for r in range(1, 5)), 'adaptive paths')
