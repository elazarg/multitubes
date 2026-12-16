"""Exact deletion comparisons and inclusion probabilities on four hubs."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import prod

from hubsyndrome_check import components, subs


def check(edges):
    bits = (1, 2, 4, 8)
    parts = {s: list(components(edges, s)) for s in range(16)}
    closed = {s: s | sum(i for i in bits if not i & s and
                         any(e & i and e & s for e in edges)) for s in parts}
    groups = [s for s in parts if len(parts[s]) == 1 and s.bit_count() > 1]
    p = {s: Q(s % 5+1, 512) for s in groups}
    m = {s: Q(s % 7+1, 160) for s in groups}
    delta = max(sum(2**(s.bit_count()-1)*p[s] for s in groups if i & s) for i in bits)
    eta = max(sum(m[s] for s in groups if i & s) for i in bits)
    assert delta < Q(1, 2)

    def poly(x, kind):
        weights = []
        for s, c in parts.items():
            sign = (-1)**(s.bit_count() if kind == 'P' else len(c))
            factors = {'P': p, 'M': m, 'I': {}}[kind]
            weights.append(sign*prod(x[i] for i in bits if i & s) *
                           prod(factors.get(j, 0) for j in c if j in groups))
        return [sum(weights[j] for j in subs(s)) for s in parts]

    def compare(a, b):
        assert min(b) > 0
        for s in parts:
            for i in bits:
                if s & i:
                    assert b[s]*a[s ^ i] >= a[s]*b[s ^ i]

    first = second = moments = 0
    for nums in product((1, 4, 7), repeat=4):
        x = {i: Q(v, 16) for i, v in zip(bits, nums)}
        a = poly(x, 'P')
        if min(a) > 0:
            compare(a, poly({i: (1-delta)*v for i, v in x.items()}, 'I'))
            first += 1
        b = poly(x, 'I')
        if min(b) > 0:
            y = {i: v/(1+eta) for i, v in x.items()}
            c = poly(y, 'M')
            compare(b, c)
            second += 1
            inc = [prod(y[i] for i in bits if i & s)*prod(m.get(j, 1) for j in l)
                   for s, l in parts.items()]
            prob = [inc[s]*c[15 ^ closed[s]] for s in parts]
            for s in parts:
                assert sum(prob[s | j] for j in subs(15 ^ closed[s])) == inc[s]
                moments += 1
    return first, second, moments


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    pairs = [i | j for i, j in combinations((1, 2, 4, 8), 2)]
    data = [check([e for e, bit in zip(pairs, word) if bit])
            for word in product(range(2), repeat=len(pairs))]
    print(*(sum(column) for column in zip(*data)), 'first passes, second passes, moments')
