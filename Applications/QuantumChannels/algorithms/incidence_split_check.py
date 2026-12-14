"""Integer checks for the simultaneous transverse bounds on incidence graphs."""

from functools import cache
from itertools import product

from path_reduction_check import check_lift, check_reduction, sign
from squarefree import _subsets, _tables


@cache
def subsets(mask):
    return (0, *_subsets(mask))


def times(a, b):
    return tuple(sum(a[t]*b[m ^ t] for t in subsets(m)) for m in range(len(a)))


def tables(graph):
    _, h, inv = _tables(graph)

    @cache
    def ratio(mask):
        return times(tuple(sign(mask & m)*v for m, v in enumerate(h)), inv)
    return inv, ratio


def check(background, width, R):
    """Attach w with mask R and i with neighbour w after erasing f."""
    base = len(background)
    w, i = 1 << base, 2 << base
    L = tuple(t | (w if R >> j & 1 else 0) for j, t in enumerate(background)) + (R,)
    K = (*L[:-1], R | i, w)
    F, rho = tables(background)
    G, sigma = tables(L)
    H, theta = tables(K)
    r = rho(R)
    for J, D in product(range(1 << width), repeat=2):
        S = J ^ D
        a, b = rho(J), rho(D)
        x = times(a, b)
        u = times(x, r)
        y = times(b, rho(J ^ R))
        z = times(a, rho(D ^ R))
        assert all(m >= max(n, t) for m, n, t in zip(u, y, z))

        # Compute the two target products directly on the larger graphs.
        # A stabilizer label is the subset selected in the numerator.
        full = times(theta(i | J), theta(D))
        part = times(sigma(J), sigma(D))
        # For the leaf identity w plays the role of the sole contact.
        # The ratio identity holds for any mask omitting that contact.
        leaf = times(sigma(J), sigma(w | J))
        # Check all choices of the selected background. Values also test
        # the scalar multipliers for all squarefree degrees on B.
        xf, uf, yf, zf = (times(t, F) for t in (x, u, y, z))
        aa = times(a, a)
        af, arf = times(aa, F), times(times(aa, r), F)
        for m in range(w):
            # m is the background omitted in the stabilizer selection.
            # Take the convolution of the scalar weight with the reciprocal.
            def value(weight, recip, mask):
                return sum(weight[t]*recip[mask ^ t] for t in subsets(mask))

            X, U, Y, Z = xf[m], uf[m], yf[m], zf[m]
            assert value(leaf, G, m | w) == 3*arf[m]
            assert value(leaf, G, m) == af[m]
            assert value(part, G, m | w) == 3*U-Y-Z
            assert value(part, G, m) == X
            target = [value(full, H, m | t) for t in (i | w, w, i, 0)]
            assert target == [15*U-Y-5*Z, 3*U-Y-Z, 3*X, X]

            # I, P, U, PU in the proof. The residual lift in the two
            # sectors pays 2y in the negative and 2z in the positive.
            first = [2*(3*U-Y-Z)+2*U, 0, 2*X, 0]
            lifted = [Y+Z, Z-Y, 0, 0]
            rotations = [2*U, 0, X, X]
            slack = [5*U-4*Z, 3*U-2*Z, 0, 0]
            assert slack[0] >= abs(slack[1])
            assert target == [sum(t) for t in zip(first, lifted, rotations, slack)]

        # The new charge on the merged site is shifted by J or J xor R.
        # Check the sign of the split and the resulting mask independently.
        for bit, eigen in product(range(2), (-1, 1)):
            e = int(eigen == 1)
            shifted = J ^ (R if 1-e else 0) ^ (R if bit else 0)
            negative = eigen*(-1)**bit == -1
            assert shifted == (J ^ R if negative else J)
            assert times(rho(shifted), rho(shifted ^ S ^ R)) == (y if negative else z)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    check_lift()
    for args in product(range(16), range(4), range(4)):
        check_reduction(*args)
    count = 0
    for rows in product(range(8), repeat=2):
        B = tuple(sum(8 << i for i, row in enumerate(rows) if row >> j & 1)
                  for j in range(3)) + rows
        for R in range(8):
            check(B, 3, R)
            count += 64
    print(count, 'mask choices,', count*32*4, 'target coefficients')
