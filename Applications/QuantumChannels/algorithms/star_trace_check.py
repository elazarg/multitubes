"""Integer upper bounds for the simultaneous star-forest projection."""

from functools import cache
from math import comb

SCALE = 10**6


def upper(num, den):
    return (num * SCALE + den - 1) // den


def cost(s):
    return max(SCALE, upper(81, 49) if s >= 4 else 0, upper(729 * (s // 2 - 1), 601))


@cache
def weights(i, cap, leaf):
    return tuple((k, comb(i - leaf, k - leaf) * upper(3**(2*k+1), 2*5**k+1))
                 for k in range(1 + leaf, min(i, cap-1) + 1))


@cache
def stars(m, s, cap, i, leaf):
    # i is the centre degree, leaf indicates one prescribed leaf.
    # m sites remain and s-k sites have been selected if the star has k leaves.
    return sum(w * bound(m, s-k, cap) for k, w in weights(i, cap, leaf))


def branch(m, s, cap, i, h, root=False):
    # At the root the centre can have at most i-1 leaves.
    if h == 1:
        chosen = bound(m-2, s+1, cap) + bound(m-2, s+2, cap)
    else:
        chosen = bound(m-1, s+1, cap)
    isolated = bound(m-i-1, s+i, cap)
    if root:
        centre = sum(w * bound(m-i-h, s+i+h-k-1, cap) for k, w in weights(i, i, 0))
    else:
        centre = stars(m-i-h, s+i+h-1, cap, i, 0)
    leaf = max((stars(m-i-j, s+i+j-1, cap, j, 1)
                for j in range(2, min(i if root else cap, m-i)+1)), default=0)
    return chosen + isolated + (centre + (i + h - 2) * leaf + SCALE-1) // SCALE


@cache
def bound(m, s, cap):
    if not m:
        return cost(s)
    best = bound(m-1, s, cap) + bound(m-1, s+1, cap)
    for h in (1, 2):
        for i in range(h, min(m-h, cap)+1):
            best = max(best, branch(m, s, cap, i, h))
    return best


def check():
    for n in range(13, 72):
        worst, degree = max((branch(n, 0, next(c for c in (4, 8, 12, 72) if c >= d),
                                    d, 2, True), d) for d in range(3, n-4))
        slack = SCALE * 3**(n-1) - worst
        assert slack > 0 and (49 * slack)**2 > (18 * SCALE)**2 * 6**n, (n, degree)
        if n % 10 == 0 or n in (13, 14, 18, 71):
            print(n, degree, worst, slack, flush=True)
    n = 72
    assert 61 * n * 14**n < 99 * 3**(n-1) * 5**n
    assert (1800**2) * 6**n < (49 * 3**(n-1))**2


if __name__ == "__main__":
    check()
