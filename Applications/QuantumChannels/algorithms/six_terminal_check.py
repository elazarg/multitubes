"""Exact checks for the six-terminal substitution proof. Run with assertions on."""

from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb, prod


# A positive index is a logarithm block, a negative one a sign ratio.
# Every row is averaged over all permutations of the labels.
IDENTITIES = {
    4: (3, 4, {(1, 3): 10, (1, -3): 14, (2, -2): 18, (-4,): 3}),
    5: (1, 1, {(1,)*5: 7, (1, 4): 4, (1, -4): 9, (2, -3): 14,
               (3, -2): 24, (5,): 1}),
    6: (4, 4, {(1,)*6: 4, (1, 1, 1, 3): 240, (1, 1, -4): 105,
               (1, 2, -3): 360, (1, 5): 33, (1, -5): 15, (4, -2): 120,
               (3, 3): 10, (3, -3): 70, (-6,): 4}),
}


def partitions(n):
    if not n:
        yield ()
        return
    for p in partitions(n-1):
        yield (1,)+p
        for i in range(len(p)):
            yield p[:i]+(p[i]+1,)+p[i+1:]


def identities():
    for n, (scale, charge, rows) in IDENTITIES.items():
        # In R only partitions into odd blocks survive. Multiplication
        # by the even product sum distinguishes an even subset of singletons.
        target = Counter()
        for p in partitions(n):
            odd = all(i % 2 for i in p)
            extra = 2**max(0, p.count(1)-1)-1
            target[tuple(sorted(p))] += scale*(odd*2**len(p)-1)-charge*extra
        actual = Counter()
        for row, m in rows.items():
            assert sum(map(abs, row)) == n and m > 0
            for parts in product(*[[(k,)] if k > 0 else partitions(-k) for k in row]):
                blocks = sum(parts, ())
                sign = (-1)**(sum(-k+len(p) for k, p in zip(row, parts) if k < 0))
                actual[tuple(sorted(blocks))] += sign*m
        assert actual == target, (actual-target, target-actual)


def seven():
    # Compute the four-variable coefficient directly in the squarefree ring.
    # Low seven bits index neighbours and high four bits index hidden sites.
    adj = (3, 12, 112, 112)
    n = 7

    @cache
    def denominator(m):
        if any((a & m).bit_count() % 2 == 0
               for i, a in enumerate(adj) if m >> (n+i) & 1):
            return 0
        return (-1)**((m & 127).bit_count()) * 2**(m >> n).bit_count()

    @cache
    def numerator(m):
        s = m & 127
        h = m >> n
        value = (-1)**s.bit_count()*denominator(m)
        if s.bit_count() % 2 == 0:
            value -= prod(2*(s & a).bit_count() for i, a in enumerate(adj) if h >> i & 1)
        return value

    @cache
    def quotient(m):
        value = numerator(m)
        t = m
        while t:
            value -= denominator(t)*quotient(m ^ t)
            t = (t-1) & m
        return value
    assert quotient(2047) == -2816


def coeff(k, degree):
    """Coefficient of ((1+z)/(1-z))**k."""
    if k == 0:
        return int(degree == 0)
    return sum(comb(k, i)*comb(k+degree-i-1, degree-i)
               for i in range(min(k, degree)+1))


def outside_check():
    # One or two outside sites, up to four contacts, all exponent choices.
    # An entry is (neighbours in U, neighbours outside U, exponent).
    # Sites meeting neither outside site are stripped before this check.
    cases = 0
    for size in range(1, 5):
        for data in combinations_with_replacement(product(range(1, 4), range(1, 4), (1, 2)), size):
            if not (any(u & 1 for u, w, l in data) and any(u & 2 for u, w, l in data)):
                continue
            if not any(w & 1 for u, w, l in data):
                continue
            m = 2**size
            a, b = (prod(2*l for u, w, l in data if w & bit) for bit in (1, 2))
            both = any(w == 3 for u, w, l in data)
            t = prod(2*l if w != 3 else 2*l*l+1 for u, w, l in data)
            d = prod(2*l for u, w, l in data if w != 3)

            # Bits 4 and 8 are the outside sites. Extra unmarked sites
            # meeting both contribute gamma per odd outside mask.
            @cache
            def term(*masks):
                power = sum((k >> 2).bit_count() % 2 for k in masks)
                value = prod(coeff(sum(((u+4*w) & k).bit_count() % 2 for k in masks), l)
                             for u, w, l in data)
                return power, value

            def val(*masks):
                return term(*masks)[1]

            if b == 1:
                assert sum(val(i, k, 4)-val(i+4, k) for i, k in ((1, 2), (2, 1))) >= m*(a+1)
                cases += 1
                continue
            budget = Counter()
            for i, k in ((1, 2), (2, 1)):
                for factor, masks in [(2, (i, k, 4, 8)), (-1, (i, k, 12)),
                                      (-1, (i+4, k, 8)), (-1, (i+8, k, 4)), (1, (i+12, k)),
                                      (1, (i, 4, k, 8)), (-1, (i+4, k, 8)),
                                      (-1, (i, 4, k+8)), (1, (i+4, k+8))]:
                    power, value = term(*masks)
                    budget[power] += factor*value
            assert not budget[1]
            assert 4*budget[2] >= 3*m*(2*t+a+b)+3*m//2
            assert 4*sum(budget.values()) >= 3*m*(2*t-d+1)
            if both:
                assert 4*sum(budget.values()) >= 3*m*(2*t-d+a+b+1)
            cases += 1
    return cases


def assignment_check():
    """Compare (10) with direct extraction in the product of ratios (8)."""
    from fractions import Fraction as Q

    results = 0
    for size in range(1, 5):
        choices = product(range(4), (1, 2, 3), (1, 2))
        for data in combinations_with_replacement(choices, size):
            m = 2**size
            labels = sorted({i for i, w, l in data})
            n = len(labels)

            # A numerator factor per assignee and n copies of the inverse
            # common denominator. Treat the gamma exponent separately.
            @cache
            def entry(i, w, l, a, b):
                # a and b indicate the numerator factor taking each terminal,
                # or -1 for selection in the reciprocal denominator.
                degree = sum((i == k) ^ (bool(w & 1) and a == k)
                             ^ (bool(w & 2) and b == k) for k in labels)
                degree += (a == -1 and bool(w & 1)) + (b == -1 and bool(w & 2))
                return coeff(degree, l)

            def terms(a, b):
                return prod(entry(i, w, l, a, b) for i, w, l in data)

            p = n*(n+1)*terms(-1, -1)
            p -= n*sum(terms(i, -1)+terms(-1, i) for i in labels)
            p += sum(terms(i, k) for i in labels for k in labels if k != i)
            q = n*prod(coeff(1+(w != 3), l) for i, w, l in data)
            q -= sum(terms(i, i) for i in labels)

            def fraction(k, bit):
                if any(i == k and w == bit for i, w, l in data):
                    return 1
                return 1-Q(1, prod(2*l*l+1 for i, w, l in data if i == k and w == 3))

            t = prod(2*l if w != 3 else 2*l*l+1 for i, w, l in data)
            d = prod(2*l for i, w, l in data if w != 3)
            u = {k: fraction(k, 1) for k in labels}
            v = {k: fraction(k, 2) for k in labels}
            assert p == m*t*(sum(u.values())+sum(v.values())
                             + sum(u[i]*v[k] for i in labels for k in labels if i != k))
            assert q == m*d*len({i for i, w, l in data if w != 3})
            results += 1
    return results


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    identities()
    seven()
    print(f'Three identities, degree-seven deficit, {outside_check()} contact cases,'
          f' and {assignment_check()} assignments verified.')
