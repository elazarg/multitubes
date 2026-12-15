"""Exact universal PPT comparison at two terminals, with rational gains."""

from fractions import Fraction as F


def comparison(old, new, gains=(1, 1)):
    """Return None on success, else a passing terminal pair lost with empty exterior.

    Each profile is (r, s, k) with normalized test 1-X-Y-k*X*Y >= 0,
    X = r*t_f, Y = s*t_g. The direct edge, if any, is counted in k.
    A target coherence above one counts as failure.
    """
    r, s, k = map(F, old)
    p, q, ell = map(F, new)
    u, v = map(F, gains)
    if min(r, s, p, q) < 1 or max(abs(k), abs(ell)) > 1 or min(u, v) < 0:
        raise ValueError("Inadmissible profile or gain")
    a, b = u*p/r, v*q/s
    if a > 1:
        return 1/r, F(0)
    if b > 1:
        return F(0), 1/s
    # Minimize the new test on the old upper boundary.
    linear, quadratic = k-a+b-ell*a*b, ell*a*b-k*a
    if quadratic <= 0:
        return None
    x = -linear/(2*quadratic)
    if not 0 < x < 1 or 1-b+x*(linear+x*quadratic) >= 0:
        return None
    return x/r, (1-x)/((1+k*x)*s)
