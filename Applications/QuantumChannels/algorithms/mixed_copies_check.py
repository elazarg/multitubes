"""Exact series check of the two allocations in mixed-copies.md."""

from fractions import Fraction as Q
from math import comb, factorial

# Ordinary Taylor coefficients in w. All parity multipliers are even in w.
ORDER = 16
ONE = (Q(1),) + (Q(0),)*ORDER


def plus(*terms):
    return tuple(map(sum, zip(*terms, strict=True)))


def scale(a, x):
    return tuple(a*v for v in x)


def mul(x, y):
    return tuple(sum(x[j]*y[i-j] for j in range(i+1)) for i in range(ORDER+1))


def inverse(x):
    out = [1/x[0]]
    for i in range(1, ORDER+1):
        out.append(-sum(x[j]*out[i-j] for j in range(1, i+1))/x[0])
    return tuple(out)


def exponential(k):
    return tuple(Q(k**i, factorial(i)) for i in range(ORDER+1))


def at(polynomial, x):
    out = scale(0, ONE)
    for c in reversed(polynomial):
        out = plus(mul(out, x), scale(c, ONE))
    return out


def derivative(poly):
    # Differentiate L times a polynomial in L'/L.
    result = [0]*(len(poly)+1)
    for i, v in enumerate(poly):
        result[i+1] += (i+1)*v
        if i:
            result[i-1] -= i*v
    return result


def check(t):
    r, inv = exponential(2), exponential(-2)
    g = inverse(plus(ONE, scale(-t, r)))
    shifted = mul(g, plus(r, scale(-t, ONE)))
    u = t/(1-t)
    s = scale(Q(1, 4), plus(r, inv, scale(-2, ONE)))
    denominator = plus(ONE, scale(-4*u*(1+u), s))
    derivatives = []
    poly = [1]
    for j in range(11):
        value = mul(g, at(poly, shifted))
        assert min(value) >= 0
        if j:
            assert min(mul(inv, value)) >= 0
        derivatives.append(value)
        poly = derivative(poly)

    for m in range(1, 11):
        b = t if m % 2 else 1
        pair = 1 if m % 2 else 2
        # Average over the parity of the selected fixed labels for each
        # formal subset, then compare the two total costs.
        signals = []
        for parity in (0, 1):
            signals.append(plus(*(scale(comb(m, j)*(t if (m-j+parity) % 2 else 1),
                                        derivatives[j]) for j in range(m+1))))
        assert signals[0] == mul(r, signals[1])
        other = derivatives[pair]
        budget = mul(inv, plus(scale(b, g), other))
        assert min(plus(budget, scale(-1, mul(g, plus(ONE, scale(t, shifted)))))) >= 0
        for parity in (0, 1):
            # D_0 is odd, so even powers of w give odd contact degree.
            if t >= Q(1, 2):
                allocation = scale(b, mul(g, inv))
            else:
                numer = b*(1+u)*(1+2*u if parity else 1)
                factor = plus(scale(1+2*parity, ONE), scale(4, s))
                allocation = scale(numer, inverse(mul(denominator, factor)))
            remaining = plus(budget, scale(-1, allocation))
            assert min(allocation) >= 0 and min(remaining) >= 0
            source = tuple(v if i % 2 == parity else 0 for i, v in enumerate(exponential(3)))
            if not parity:
                total = mul(remaining, source)
                taken = mul(allocation, source)
            else:
                assert plus(taken, mul(allocation, source)) == scale(b, mul(g, exponential(1)))
                assert plus(total, mul(remaining, source)) == mul(other, exponential(1))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    values = [Q(382, 1000), Q(2, 5), Q(49, 100), Q(1, 2), Q(2, 3), Q(9, 10)]
    for t in values:
        check(t)
    print(len(values), 'fixed levels, 1 to 10 formal labels, through order', ORDER, 'OK')
