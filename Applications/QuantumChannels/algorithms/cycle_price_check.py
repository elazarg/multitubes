"""Check the minimum prices, reconstructed tables and Pauli lower bounds."""

from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product
from random import Random

from cycle_price import certificate, cycle, feasible, price, rates
from squarefree import _subsets, _tables
from tilted_columns import mismatch, pauli_columns


@cache
def base(n):
    return _tables(cycle(n))


def expected(n, t, x, y):
    """Independent reciprocal calculation by ordering the two endpoint layers."""
    _, h, b = base(n)
    last, full = 1 << (n-1), (1 << n)-1
    middle = full ^ last ^ 1
    if t is not None:
        z = [Q(1)]
        for a in (1, *t, 1):
            z += [a*w for w in z]

        def signed(mask):
            return 1+sum(h[s]*z[s]*(-1)**((s & mask).bit_count()) for s in _subsets(middle))

        d = signed(0)
        r, s, k = (signed(mask)/d for mask in (2, last >> 1, 2 | (last >> 1)))
        scales = {0: k+(x+y)*r*s, 1: x*s, last: y*r, last+1: 1}
        return [w*scales[j & (last+1)] for j, w in enumerate(z)]

    @cache
    def strict(remaining, first):
        # The endpoint 'first' is in a strictly earlier layer, possibly the numerator.
        other = 1+last-first
        if not remaining & other:
            return 0
        if not remaining & first:
            return b[remaining]
        return -sum(h[a]*strict(remaining ^ a, first)
                    for a in _subsets(remaining) if not a & other)

    return [b[j]+(x-1)*strict(j, 1)+(y-1)*strict(j, last) for j in range(full, -1, -1)]


def bounds(n, vector):
    """Nonpositive values are necessary. Each surviving inequality is sharp."""
    _, h, _ = base(n)
    full, last = len(h)-1, len(h)//2
    a = [i*j for i, j in zip(vector, h, strict=True)]
    if n == 4:
        return [a[i]+a[j]+a[full ^ i]+a[full] for i, j in ((1, 5), (8, 10))]
    denied = (full ^ 3, full ^ last ^ (last >> 1))
    return [2*a[full]+sum(w for j, w in enumerate(a)
                          if j & (last+1) in (1, last) and j not in denied)]


def verify(n, t, x, y, counts):
    assert feasible(n, t, x, y)
    odd, h, _ = base(n)
    actual = [0]*len(h)
    for w, col in certificate(n, t, x, y):
        assert w > 0 and col[0] == 1
        assert not sum(h[s]*v for s, v in col.items())
        for s, v in col.items():
            actual[s] += w*v
            for j in col:
                assert not mismatch(s, j, odd) and col[s ^ j] == v*col[j]
        counts["columns"] += 1
    assert actual == expected(n, t, x, y)
    assert max(bounds(n, actual)) == 0
    assert not feasible(n, t, x*Q(99, 100), y*Q(99, 100))
    counts["tables"] += 1
    counts["coefficients"] += len(h)


def example(n, t, counts):
    mass, a, b = rates(n, t)
    x = price(n, t)
    if t is None:
        assert x == (1 if n == 4 else Q(2, (n-1)*(1 << (n-2))-3))
    verify(n, t, x, 0, counts)
    if n == 4:
        denom = a[0]*b[0]-a[2]*b[2]
        x, y = Q(mass*(b[0]-b[2]), denom), Q(mass*(a[0]-a[2]), denom)
    else:
        x, y = x/3, Q(4*mass, 3*(sum(b)-b[-2]))
    verify(n, t, x, y, counts)


def main():
    counts = Counter()
    for n in (4, 6, 8):
        odd, h, _ = base(n)
        for col in pauli_columns(odd):
            if sum(col.values()):
                continue
            assert max(bounds(n, [col.get(j, 0)*h[j] for j in range(len(h))])) <= 0
            counts["dual_columns"] += 1
    for n in range(4, 13, 2):
        example(n, None, counts)
    for n in (4, 6):
        for t in product((Q(1, 16), Q(1, 8), Q(1, 6)), repeat=n-2):
            example(n, t, counts)
    rng = Random(130)
    for n in (8, 10, 12):
        for j in range({8: 15, 10: 4, 12: 1}[n]):
            # Some settings approach a singular path using a large first site.
            t = [Q(rng.randint(1, 9), 60) for _ in range(n-2)]
            t[0] = Q(3, 5)
            if j % 2:
                t.reverse()
            example(n, t, counts)
    print(counts)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    main()
