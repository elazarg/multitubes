"""Check two-terminal implications and witnesses by exact graph PPT tests."""

from fractions import Fraction as F
from itertools import product
from random import Random

from graph_ppt import ppt
from terminal_comparison import comparison


def pieces():
    """Interior labels start at 2. The terminals have labels 0 and 1."""
    for direct, fi, jg, ij in product(range(2), repeat=4):
        edges = [(0, 1)]*direct + [(0, 2)]*fi + [(1, 3)]*jg + [(2, 3)]*ij
        for u, v in [(F(1, 3), F(1, 4)), (F(1, 8), F(2, 3)), (F(2, 5), F(2, 5))]:
            def z(f, g):
                x = (-1)**(f*fi)*u
                y = (-1)**(g*jg)*v
                return 1-x-y+(-1)**ij*x*y
            r, s, c = (z(f, g)/z(0, 0) for f, g in ((1, 0), (0, 1), (1, 1)))
            yield (r, s, (-1)**(1-direct)*c/(r*s)), (u, v), edges


def physical(piece, pair, ext=None):
    _, rates, edges = piece
    if max(pair) > 1:
        return False
    if ext:
        rates += ext[1]
        edges = edges + [(i+2*(i >= 2), j+2*(j >= 2)) for i, j in ext[2]]
    return ppt(pair+rates, edges)


def scaled(t, gains):
    return t[0]*gains[0], t[1]*gains[1]


def formula(a, b, k, ell):
    # Square only when the difference on the left is positive.
    term = (1-a)*(1-b)
    gap = (1+ell)*a*b-(1+k)-term
    return max(a, b) <= 1 and (gap <= 0 or gap**2 <= 4*(1+k)*term)


def run():
    grid = [F(i, 6) for i in range(7)]
    count = 0
    for k, ell, a, b in product([x*2-1 for x in grid], [x*2-1 for x in grid], grid, grid):
        witness = comparison((1, 1, k), (1, 1, ell), (a, b))
        assert (witness is None) == formula(a, b, k, ell)
        if witness:
            x, y = witness
            assert 1-x-y-k*x*y >= 0 > 1-a*x-b*y-ell*a*b*x*y
        count += 1
    print('Rational comparisons', count)

    cases = list(pieces())
    exteriors = [e for e in cases if e[0][2] < 0]
    rng = Random(145)
    passed = failed = 0
    for old, new in product(cases, repeat=2):
        r, s, k = old[0]
        p, q, ell = new[0]
        for a, b in ((F(1), F(1)), (F(2, 3), F(3, 5)), (rng.choice(grid), rng.choice(grid))):
            gains = a*r/p, b*s/q
            witness = comparison(old[0], new[0], gains)
            assert (witness is None) == formula(a, b, k, ell)
            if witness:
                assert physical(old, witness)
                assert not physical(new, scaled(witness, gains))
                failed += 1
                continue
            ext = rng.choice(exteriors)
            R, S, h = ext[0]
            x = rng.choice(grid)
            y = (1-x)/(1-h*k*x) if h*k*x != 1 else F(1)
            pair = x/(r*R), y/(s*S)
            assert physical(old, pair, ext)
            assert physical(new, scaled(pair, gains), ext)
            passed += 1
    print('Tests with exterior and empty-exterior witnesses', passed, failed)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Enable assertions.")
    run()
