"""Check the copying comparisons on labelled partitions, using rational arithmetic."""

from collections import Counter
from fractions import Fraction
from functools import cache, reduce
from itertools import permutations, product
from math import factorial, prod
from operator import xor
from pathlib import Path


def subsets(s):
    original = s
    while s:
        yield s
        s = (s-1) & original
    yield 0


@cache
def partitions(s):
    if not s:
        return [()]
    bit = s & -s
    return [tuple(sorted((t | bit,)+p)) for t in subsets(s ^ bit)
            for p in partitions(s ^ bit ^ t)]


def points(mask):
    return [i for i in range(8) if mask >> i & 1]


@cache
def maps(n, fixed):
    """All permutations for n<8. At eight test affinity by the parallelogram law."""
    group = []
    for p in permutations(range(n)):
        if fixed and p[0]:
            continue
        if n == 8 and any(p[x ^ y] != p[x] ^ p[y] ^ p[0]
                          for x in range(n) for y in (1, 2, 4)):
            continue
        row = [0]
        for v in p:
            row += [s | (1 << v) for s in row]
        group.append(row)
    if n == 8:
        assert len(group) == (168 if fixed else 1344)
    return group


@cache
def images(n, fixed):
    orbits = {}
    for p in partitions((1 << n)-1-int(fixed)):
        if p not in orbits:
            orbit = tuple({tuple(sorted(m[s] for s in p)) for m in maps(n, fixed)})
            for q in orbit:
                orbits[q] = orbit
    return orbits


def bracket(row, n, blocks, weight, out):
    """First expand negative blocks and then distribute uniformly over each orbit."""
    spec = [] if blocks == '_' else blocks.split('.')
    fixed = row != 'T'
    labels = ''.join(spec).replace('-', '')
    assert sorted(map(int, labels)) == list(range(int(fixed), n))
    choices = []
    for word in spec:
        s = sum(1 << int(i) for i in word.lstrip('-'))
        if word.startswith('-'):
            choices.append([(p, (-1)**(len(p)+s.bit_count())) for p in partitions(s)])
        else:
            choices.append([((s,), 1)])
    terms = Counter()
    for factors in product(*choices):
        p, sign = (), 1
        for pieces, w in factors:
            p += pieces
            sign *= w
        terms[images(n, fixed)[tuple(sorted(p))]] += sign
    for orbit, sign in terms.items():
        value = weight*sign/len(orbit)
        for q in orbit:
            out[q] += value


@cache
def ways(mode, p):
    """A selection must be a union of blocks. Cheap ones use singletons only."""
    total = 0
    for pick in product(*[(0, b) for b in p]):
        s = sum(pick)
        k = s.bit_count()
        if k % 2 and mode != 'full':
            continue
        cheap = mode in ('overlap', 'affine') and k >= 6
        cheap |= mode == 'affine' and k == 4 and reduce(xor, points(s)) == 0
        if not cheap or all(b.bit_count() <= 1 for b in pick):
            total += 1
    return total


def check(mode, n, entries):
    rows = {r: Counter() for r in 'TEH'}
    for row, weight, blocks in entries:
        assert weight > 0
        bracket(row, n, blocks, weight, rows[row])

    whole = (1 << n)-1
    tested = 0
    for p in partitions(whole ^ 1):
        singles = sum(b for b in p if b.bit_count() == 1)
        cost = 0
        for d in subsets(singles):
            k = d.bit_count()
            remaining = tuple(b for b in p if not b & d)
            cost += Fraction(ways(mode, remaining), (k+1)*4**k)
        assert rows['H'][p] == 4-cost+rows['E'][p], (mode, n, p)
        tested += 1

    for p in partitions(whole):
        singles = [b for b in p if b.bit_count() == 1]
        budget = 0
        if all(b.bit_count() % 2 for b in p):
            budget = (2+len(singles))*2**(len(p)-1)
        payment = Fraction()
        for i in singles:
            # Translate the distinguished point to zero in affine space.
            # At smaller orders use a transposition.
            j = i.bit_length()-1
            perm = [(x ^ j if n == 8 else j if x == 0 else 0 if x == j else x)
                    for x in range(n)]
            q = tuple(sorted(sum(1 << perm[x] for x in points(b)) for b in p if b != i))
            payment += rows['E'][q]/4
        assert rows['T'][p] == budget-ways(mode, p)-payment, (mode, n, p)
        tested += 1
    return tested


def repeated(labels, contacts, full=False):
    """Directly divide the scalar series on separate physical sites.

    Use three independent exterior vertices at a common variable through
    order six. Each column mask records which of the three it meets.
    """
    size = 1 << len(labels)
    one = (1, 0, 0, 0, 0, 0, 0)

    @cache
    def times(a, b):
        return tuple(sum(a[i]*b[n-i] for i in range(n+1)) for n in range(len(one)))

    def accumulate(a, b, sign):
        for j, v in enumerate(b):
            a[j] += v*sign

    ratio = [one]
    for _ in range(3):
        ratio.append(times(ratio[-1], (1, 2, 2, 2, 2, 2, 2)))

    masks = [contacts[i] for i in labels]
    flipped = [ratio[reduce(xor, (m for j, m in enumerate(masks) if s >> j & 1), 0).bit_count()]
               for s in range(size)]
    # c is Z_B/Z_H. Its inverse has coefficient (-1)^|s| times flipped[s].
    c = [one]
    for s in range(1, size):
        v = [0]*len(one)
        for t in subsets(s):
            if t:
                accumulate(v, times(flipped[t], c[s ^ t]), (-1)**(1+t.bit_count()))
        c.append(tuple(v))

    diff = []
    for s in range(size):
        v = list(flipped[s])
        selected = [i for i in range(len(labels)) if s >> i & 1]
        for i in selected:
            accumulate(v, times(flipped[1 << i], flipped[s ^ (1 << i)]), 1)
        if full or len(selected) % 2 == 0:
            counts = Counter(labels[i] for i in selected)
            odd = [i for i, k in counts.items() if k % 2]
            cheap = (len(odd) >= 6 or len(odd) == 4 and reduce(xor, odd) == 0)
            cheap &= all(sum(contacts[i] >> j & 1 for i in odd) != 1 for j in range(3))
            w = c[sum(1 << labels.index(i) for i in odd)]
            if cheap:
                w = one
                for i in odd:
                    w = times(w, ratio[contacts[i].bit_count()])
            for i, k in counts.items():
                if k % 2 == 0:
                    r = ratio[contacts[i].bit_count()]
                    # 1+(r^2-1)/2 for a positive even group.
                    w = times(w, tuple((a+b)//2 for a, b in zip(times(r, r), one)))
            accumulate(v, w, -1)
        diff.append(tuple(v))
    for s in range(size):
        v = [0]*len(one)
        for t in subsets(s):
            accumulate(v, times(diff[t], c[s ^ t]), 1)
        assert min(v) >= 0
    return size*len(one)


def seven():
    """The leading common-contact terms, obtained directly from the partitions."""
    budget = cost = Fraction()
    for p in partitions(127):
        leading = prod(factorial(b.bit_count()-1) for b in p)
        j = sum(b.bit_count() == 1 for b in p)
        if all(b.bit_count() % 2 for b in p):
            budget += leading*(2+j)*2**(len(p)-1)
        cost += leading*ways('even', p)
    assert budget == cost == 4*factorial(7)
    high = Fraction()
    for p in partitions(63):
        leading = prod(factorial(b.bit_count()-1) for b in p)
        for d in subsets(sum(b for b in p if b.bit_count() == 1)):
            k = d.bit_count()
            choices = ways('even', tuple(b for b in p if not b & d))
            high += Fraction(leading*choices, (1+k)*4**k)
    assert high/factorial(6) == Fraction(90990173, 20643840) > 4


def main():
    seven()
    groups = {(kind, n): [] for kind, sizes in (('full', range(1, 4)), ('even', range(1, 7)),
                                               ('overlap', [7]), ('affine', [8])) for n in sizes}
    for line in Path(__file__).with_name('type-payments.txt').read_text().splitlines():
        if line.startswith('#'):
            continue
        mode, n, row, weight, blocks = line.split()
        groups[mode, int(n)].append((row, Fraction(weight), blocks))
    tested = sum(check(mode, n, group) for (mode, n), group in groups.items())
    print(sum(map(len, groups.values())), 'positive weights,', tested, 'labelled identities')

    direct = repeated([0, 1, 2]*3, [3, 5, 6], True)
    direct += repeated([0, 1, 2, 3, 4, 5, 1, 2, 3, 3], [1, 2, 3, 4, 5, 7])
    direct += repeated(list(range(8))+[1, 7], list(range(8)))
    print(direct, 'coefficients with repeated sites')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    main()
