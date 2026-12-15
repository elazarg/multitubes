"""Verify the sharp diagonal comparisons by direct integer convolution."""

from functools import cache
from itertools import combinations, combinations_with_replacement

from mixed_incidence import Construction, both, parity
from squarefree import _bits, _tables


def graph(right, left):
    return tuple(sum(1 << (right+j) for j, n in enumerate(left) if n & b)
                 for b in _bits((1 << right)-1)) + left


def ratios(g):
    """The ratio product on all sites multiplied by the common power of two."""
    _, h, inv = _tables(g)
    full = len(g)
    mask = (1 << full)-1

    @cache
    def one(x):
        return tuple(sum(inv[s ^ t]*h[t]*parity(t & x) for t in both(s))
                     for s in range(mask+1))

    @cache
    def two(x, y):
        a, b = one(x), one(y)
        return tuple(sum(a[s ^ t]*b[t] for t in both(s)) for s in range(mask+1))

    def value(x, y, z=None):
        v = two(x, y)
        if z is None:
            return v[mask]
        a = one(z)
        return sum(a[s]*v[mask ^ s] for s in range(mask+1))

    return value


def compare(right, left):
    v = ratios(graph(right, left))
    count = 0
    all_right = (1 << right)-1
    for i, j in combinations(_bits(all_right), 2):
        for common in both(all_right ^ i ^ j):
            for x, y in ((common, common+i+j), (common+i, common+j)):
                den = v(x, y)
                num = v(i+j, x, x)
                if x != common:
                    num += v(i+j, y, y)
                    den *= 2
                assert num <= 4*den
                if common.bit_count() <= 1:
                    assert 3*num <= 11*den
                count += 1
    return count


def check_charge():
    count = 0
    for left in combinations_with_replacement(range(1, 4), 3):
        g = graph(2, left)
        full = 31
        for n in range(4):
            f = 32
            aug = graph(2, (*left, n))
            a = Construction(60)
            terms = a.prepare(aug, full | f, f)
            v = ratios(g)
            for y in range(4):
                cost = 0
                for (p, q), w in terms.items():
                    if q and not any(abs(x) & f for x in p):
                        continue
                    lval = 1 + sum(1 if x > 0 else -1 for x in p if not abs(x) & f)
                    rval = 1 + sum((1 if x > 0 else -1)*parity(abs(x) & y) for x in q)
                    cost += w*lval*rval
                assert cost*32 == v(y, y ^ n)
                count += 1
    return count


def examples():
    for k in range(1, 4):
        v = ratios(graph(3, (5, 6)*k))
        assert 3*v(3, 5, 5) == 3*v(3, 6, 6) == 11*v(5, 6) > 0
    for k in range(1, 3):
        left = tuple((1 << (2+j)) | (1 << (j % 2)) for j in range(2*k))
        v = ratios(graph(2+2*k, left))
        t = (4 << (2*k))-3
        assert 25**k*v(3, t, t) == (4*25**k-9**k)*v(t, t ^ 3) > 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    print("Charges", check_charge())
    print("Comparisons", sum(compare(4, left) for n in range(4)
                             for left in combinations_with_replacement(range(1, 16), n)))
    examples()
    print("Sharpness examples passed")
