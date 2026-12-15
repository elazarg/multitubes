"""Rational checks and algorithms for the complete bipartite Pauli test."""

from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import prod


def parity(rates):
    plus = prod(1 + x for x in rates)
    minus = prod(1 - x for x in rates)
    return (plus + minus)/2, (plus - minus)/2


def cost_data(others, right):
    """Return the centre threshold, inverse subset factors and price function."""
    p, q = parity(right)
    factors = [(1-x)/(1+x) for x in others]
    b = 1 / prod(factors, start=F(1))
    t = (p-q*b)/(p+q*b)
    assert 0 < t < 1

    def cost(y):
        return (p*(1+t-(1-t)*y) - (p-1)*max(0, 1+t-(1-t)*b*y*y))/2
    return t, factors, cost


def approximate(others, right, eps):
    """Upper approximation with additive error eps, for rational rates."""
    t, factors, cost = cost_data(others, right)
    if len(right) <= 2:
        return cost(F(1))
    if parity(right)[0] >= 2:
        return min(cost(F(1)), cost(prod(factors, start=F(1))))
    width = eps/(3*max(1, len(factors)))
    values = [F(1)]
    for x in factors:
        values = list({y//width: y for u in values for y in (u, u*x)}.values())
    return min(map(cost, values))


def reduction(items):
    delta = F(1, 10**10 * sum(items)**2)
    b = [1 + delta*i for i in items]
    h = prod(b)
    others = [(x*x-1)/(x*x+1) for x in b]
    p = 2*h/(2*h-1)
    right = [F(1, 2), F(1, 2), p - F(5, 4)]
    t, factors, cost = cost_data(others, right)
    j = (p-1)*(1-t)*h*h/2
    mu = (1+t-(p-1)*(1-t))/2 + j*delta**2/4
    assert 0 < mu < 1
    for bits in product((0, 1), repeat=len(items)):
        y = prod((x for x, bit in zip(factors, bits) if bit), start=F(1))
        m = sum(a for a, bit in zip(items, bits) if bit)
        assert (cost(y) < mu) == (2*m == sum(items))
        assert cost(y) - mu == j*((y-1/h)**2 - delta**2/4)
    return others, right, mu


def monomials(rates):
    table = [F(1)]
    for x in rates:
        table += [x*y for y in table]
    return table


def direct(others, right, mu, tilted=False):
    """Evaluate the four parity payments directly from the full coefficient table."""
    t, factors, cost = cost_data(others, right)
    ls, rs = monomials([t]+others), monomials(right)
    table = [[x*y for y in rs] for x in ls]
    for i, x in enumerate(monomials(others)):
        for bit in (0, 1):
            table[2*i+bit][0] -= x*mu
    if tilted:
        table[0][0] -= F(1, 1000)
        for k, coeff in enumerate([-1, 3, 3, 3]):
            table[1][k] -= F(coeff, 8000)

    def groups(seq):
        return [[i for i in range(len(seq)) if i.bit_count() % 2 == b] for b in (0, 1)]
    le, lo = groups(ls)
    re, ro = groups(rs)
    both = sum(abs(table[i][k]) for i in lo for k in ro)
    answers = []
    for mask in range(0, len(ls), 2):
        z = [(-1)**(i & mask).bit_count() for i in range(len(ls))]
        row = sum(abs(sum(table[i][k]*z[i] for i in lo)) for k in re)
        slack = []
        for word in range(len(rs)):
            w = [(-1)**(k & word).bit_count() for k in range(len(rs))]
            col = sum(abs(sum(table[i][k]*w[k] for k in ro)) for i in le)
            diag = sum(table[i][k]*z[i]*w[k] for i in le for k in re)
            slack.append(diag - row - col - both)
        y = prod((x for i, x in enumerate(factors) if not mask >> (i+1) & 1), start=F(1))
        if not tilted:
            assert (min(slack) >= 0) == (cost(y) >= mu)
        answers.append(slack)
    return answers


if __name__ == '__main__':
    cases = words = corrections = 0
    for size in range(1, 7):
        for items in combinations_with_replacement(range(1, 6), size):
            others, right, mu = reduction(items)
            cases += 1
            words += 2**size
            if size <= 3:
                base = direct(others, right, F(0))
                assert base == direct(others, right, mu, tilted=True)
                direct(others, right, mu)
                corrections += 1
    print(cases, 'partitions,', words, 'subsets,', corrections, 'full corrections')
    count = 0
    for size in range(1, 5):
        for x in [F(1, 8), F(1, 4), F(1, 2), F(3, 4)]:
            right = [x]*size
            p, q = parity(right)
            others = [(p-q)/(i*p) for i in (10, 15, 20, 25)]
            t, factors, cost = cost_data(others, right)
            limit = min(cost(y) for y in monomials(factors))
            if size <= 3:
                direct(others, right, limit)
                direct(others, right, limit + F(1, 10**6))
            for eps in [F(1, 2), F(1, 100), F(1, 10**5)]:
                assert limit <= approximate(others, right, eps) <= limit + eps
                count += 1
    print(count, 'approximation checks')
