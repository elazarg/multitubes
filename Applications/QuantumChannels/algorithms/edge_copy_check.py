"""Exact coefficient check for the three-row reserve in edge-copy.md and flip-components.md.

SciPy proposes positive mixtures. Only integer identities certify them.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import factorial, lcm

from scipy.optimize import linprog


def subsets(mask):
    part = mask
    while part:
        yield part
        part = (part-1) & mask


@cache
def partitions(mask):
    if not mask:
        return ((),)
    return tuple((part,)+tail for part in subsets(mask) if part & -mask
                 for tail in partitions(mask ^ part))


@cache
def inverse(n):
    """Degree n of C = (B^-)^{-1} as words in the homogeneous parts of B."""
    if not n:
        return {(): 1}
    return {(j,)+tail: (-1)**(j+1)*value
            for j in range(1, n+1) for tail, value in inverse(n-j).items()}


@cache
def reserve(n):
    """Degree n of CB(I+B_1) - C C_even."""
    words = Counter()
    for end in [(), (1,)]:
        d = n-len(end)
        for j in range(d+1):
            for head, value in inverse(d-j).items():
                words[head+((j,) if j else ())+end] += value
    for j in range(0, n+1, 2):
        for head, value in inverse(n-j).items():
            for tail, weight in inverse(j).items():
                words[head+tail] -= value*weight
    return {word: value for word, value in words.items() if value}


def expand(m, adj, side, active, row, col, direct=True, via=True):
    """Return the polynomial in q, keyed by partitions. Strip the row tags.

    Ordinary labels use the low m bits. The endpoint on the side of the
    split vertex can see 'adj'. The other endpoint may itself be a contact.
    """
    f, i = 1 << m, 2 << m
    tag = (i if side == 'f' else f) if active else 0
    support = (f-1) | tag

    @cache
    def entries(mask, r, s):
        u = mask & (f-1)
        sign = (-1)**((u & adj).bit_count())
        a, b = (sign, 1) if side == 'f' else (1, sign)
        if r == s:
            return ((1, (u,)),) if mask == u else ()
        if (r, s) == (1, 0):
            if tag == f:
                return ((1, (f+u,)),) if mask & f else ()
            return ((1, (f, u)), (-a, (f+u,))) if mask == u else ()
        if (r, s) == (2, 1):
            if not via:
                return ()
            if tag == i:
                return ((1, (i+u,)),) if mask & i else ()
            return ((1, (i, u)), (-b, (i+u,))) if mask == u else ()
        assert (r, s) == (2, 0)
        # Separate the direct step 20 and the two-step path 21,10.
        if tag == f:
            first = ((b, (i+f+u,)),) if mask & f else ()
            second = ((1, (i, f+u)),) if mask & f else ()
        elif tag == i:
            first = ((a, (i+f+u,)),) if mask & i else ()
            second = ()
        else:
            first = ((1, (i+f, u)), (-a*b, (i+f+u,)))
            second = ((1, (i, f, u)), (-a, (i, f+u)))
        return (first if direct else ()) + (second if via else ())

    @cache
    def coefficient(word, mask, r):
        if not word:
            assert mask == 0
            return {(): 1} if r == col else {}
        result = Counter()
        for v in subsets(mask):
            if v.bit_count() != word[0]:
                continue
            for j in range(col, r+1):
                for weight, factors in entries(v, r, j):
                    for p, value in coefficient(word[1:], mask ^ v, j).items():
                        result[tuple(sorted(x for x in factors+p if x))] += weight*value
        return result

    target = Counter()
    for word, weight in reserve(support.bit_count()).items():
        for p, value in coefficient(word, support, row).items():
            target[p] += weight*value
    return {p: v for p, v in target.items() if v}


def log_terms(blocks):
    """Mixed coefficient of minus log on independent auxiliary vertices."""
    for p in partitions((1 << len(blocks))-1):
        unions = tuple(sum(b for j, b in enumerate(blocks) if part >> j & 1) for part in p)
        yield unions, (-1)**(len(blocks)+len(p))*factorial(len(p)-1)


def solve(columns, rhs):
    """Solve on the proposed support by sparse elimination over the rationals."""
    rows = [{j: Fraction(x) for j, x in enumerate(row) if x}
            for row in zip(*columns, rhs)]
    pivots = []
    for j in range(len(columns)):
        pivot = min((row for row in rows if j in row), key=len)
        rows.remove(pivot)
        scale = pivot.pop(j)
        pivot = {k: x/scale for k, x in pivot.items()}
        pivots.append(pivot)
        for row in rows:
            factor = row.pop(j, None)
            if factor:
                for k, x in pivot.items():
                    value = row.get(k, 0)-factor*x
                    if value:
                        row[k] = value
                    else:
                        row.pop(k, None)
    weights = [Fraction(0)]*len(columns)+[Fraction(-1)]
    for j in reversed(range(len(columns))):
        weights[j] = -sum(x*weights[k] for k, x in pivots[j].items())
    return weights[:-1]


def certify(m, adj, target):
    def orbit(p):
        return tuple(sorted(((b & adj).bit_count(), (b & other).bit_count(), b >> m)
                            for b in p))

    other = ((1 << m)-1) ^ adj
    labels = sum(next(iter(target)))
    reps = {orbit(p): p for p in partitions(labels)}
    index = {key: j for j, key in enumerate(reps)}
    rhs = [0]*len(reps)
    for p in partitions(labels):
        p = tuple(sorted(p))
        key = orbit(p)
        assert target.get(p, 0) == target.get(tuple(sorted(reps[key])), 0)
        rhs[index[key]] += target.get(p, 0)
    assert target.keys() <= {tuple(sorted(t)) for t in partitions(labels)}

    @cache
    def log(blocks):
        return list(log_terms(blocks))

    columns = {}
    for p in reps.values():
        for grouping in partitions((1 << len(p))-1):
            factors = [log(tuple(b for j, b in enumerate(p) if part >> j & 1))
                       for part in grouping]
            column = [0]*len(reps)
            for terms in product(*factors):
                blocks, weight = [], 1
                for unions, value in terms:
                    blocks.extend(unions)
                    weight *= value
                column[index[orbit(blocks)]] += weight
            columns[tuple(column)] = None

    fit = linprog([1]*len(columns), A_eq=list(zip(*columns)), b_eq=rhs,
                  options={"primal_feasibility_tolerance": 1e-9,
                           "dual_feasibility_tolerance": 1e-9})
    if not fit.success:
        raise ValueError(fit.message)
    support = [c for c, x in zip(columns, fit.x) if x > 1e-8]
    mixture = list(zip(support, solve(support, rhs)))
    scale = lcm(*(x.denominator for _, x in mixture))
    check = [0]*len(rhs)
    for column, x in mixture:
        assert x >= 0 and (x*scale).denominator == 1
        for j, v in enumerate(column):
            check[j] += v*int(x*scale)
    if check != [scale*x for x in rhs]:
        raise ValueError("inexact decomposition")
    return len(rhs)


def audit(m, adj, side, active, direct=True, via=True):
    """Independently divide M C = M_0 and M W = M^- on a small exterior.

    Use one vertex of each colour, joined by an edge, at coherences 1/7
    and 1/11. The two endpoints meet opposite exterior vertices. Ordinary
    contacts alternate between seeing the opposite exterior vertex and
    seeing neither. Scale the four exterior weights by 77.
    """
    f, i = 1 << m, 2 << m
    tag = (i if side == 'f' else f) if active else 0
    support = (f-1) | tag
    neighbors = [i, f]
    neighbors[0 if side == 'f' else 1] |= (f-1) & 0b10101

    def signed(labels):
        x, y = [(-1)**((labels & mask).bit_count()) for mask in neighbors]
        return 77-11*x-7*y-x*y

    def step(r, s):
        return (f if s == 0 < r else 0) | (i if r == 2 and s < 2 else 0)

    def matrix(r, s, subset):
        if ((r, s) == (2, 0) and not direct) or ((r, s) == (2, 1) and not via):
            return 0
        ends = step(r, s)
        if (subset & tag) != (ends & tag):
            return 0
        ordinary = subset & (f-1)
        edges = (ordinary & adj).bit_count() if ends & (f if side == 'f' else i) else 0
        return (-1)**(ordinary.bit_count()+edges+(r != s))*signed(ordinary | ends)

    @cache
    def divide(r, s, subset, flip):
        if flip:
            rhs = (-1)**subset.bit_count()*matrix(r, s, subset)
        else:
            rhs = 0 if subset else matrix(r, s, 0)
        for j in range(s, r+1):
            for mask in [0, *subsets(subset)]:
                if j != r or mask:
                    rhs -= matrix(r, j, mask)*divide(j, s, subset ^ mask, flip)
        return Fraction(rhs, signed(0))

    def compare(r, s, target):
        value = divide(r, s, support, True)
        for j in range(s, r+1):
            for mask in [0, *subsets(support)]:
                rem = support ^ mask
                if mask.bit_count() == 1:
                    value += divide(r, j, rem, True)*divide(j, s, mask, False)
                if mask.bit_count() % 2 == 0:
                    value -= divide(r, j, rem, False)*divide(j, s, mask, False)
        check = Fraction(0)
        for p, weight in target.items():
            term = Fraction(weight)
            for block in p:
                term *= Fraction(signed(block), signed(0))
            check += term
        assert value == check

    return compare


def verify(direct, via):
    if not __debug__:
        raise RuntimeError('enable assertions')
    assert not reserve(0)
    for n in range(1, 6):
        cases = nonzero = coordinates = 0
        for side, active in product(('f', 'i'), (False, True)):
            m = n-int(active)
            for k in range(m+1):
                adj = (1 << k)-1
                compare = audit(m, adj, side, active, direct, via)
                entries = [(0, 0), (1, 0), (2, 1), (2, 0)] if direct and via else [(2, 0)]
                for r, s in entries:
                    cases += 1
                    target = expand(m, adj, side, active, r, s, direct, via)
                    compare(r, s, target)
                    if target:
                        coordinates += certify(m, adj, target)
                        nonzero += 1
        print(n, cases, nonzero, coordinates, flush=True)


if __name__ == '__main__':
    for direct, via in [(True, True), (True, False), (False, True)]:
        print('direct', direct, 'via', via, flush=True)
        verify(direct, via)
