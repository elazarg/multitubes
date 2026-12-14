"""Check the joint substitution identities by exact enumeration of set partitions."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

from six_terminal_check import partitions
from neighbourhood_check import ghz, signed, subsets, witness


def expand(word):
    factors = []
    for c in word:
        if c in '123456789':
            factors.append([((int(c),), 1)])
        else:
            assert c in 'abcdefghij'
            n = ord(c)-ord('a')+1
            factors.append([(p, (-1)**(n+len(p))) for p in partitions(n)])
    for choice in product(*factors):
        p, sign = (), 1
        for pieces, s in choice:
            p += pieces
            sign *= s
        yield tuple(sorted(p)), sign


def target(p):
    k, j = len(p), p.count(1)
    odd = sum(t % 2 for t in p)
    budget = (2+j)*2**(k-1) if odd == k else 0
    if sum(p) <= 3:
        return budget-2**k
    if sum(p) <= 7:
        return budget-2**(k-int(odd > 0))
    return 3*(budget-1)-4*(2**max(0, j-1)-1)


def check():
    sums = {n: Counter() for n in range(1, 11)}
    terms = 0
    for line in Path(__file__).with_name('joint-partitions.txt').read_text().splitlines():
        if line.startswith('#'):
            continue
        size, *data = line.split()
        n = int(size)
        for coeff, word in zip(data[::2], data[1::2], strict=True):
            weight = Q(coeff)
            assert weight > 0
            for p, sign in expand(word):
                assert sum(p) == n
                sums[n][p] += sign*weight
            terms += 1
    for n, actual in sums.items():
        expected = Counter()
        for p in partitions(n):
            expected[tuple(sorted(p))] += target(p)
        assert actual == expected, (n, actual-expected, expected-actual)
    return terms


def branch_bound():
    """Extract the path quotients used in the many-branch lower bound."""
    b, r = [], []
    for mask in range(8):
        b.append(int(not mask)-sum(signed(s)*b[mask ^ s] for s in subsets(mask) if s))
        r.append(sum((-1)**((s & 3).bit_count())*signed(s)*b[mask ^ s]
                     for s in subsets(mask)))
    rr = [sum(r[s]*r[m ^ s] for s in subsets(m)) for m in range(8)]
    q = [sum(rr[s]*b[7 ^ i ^ s] for s in subsets(7 ^ i)) for i in range(8)]
    flipped = [v*(-1)**((i & 3).bit_count()) for i, v in enumerate(q)]
    j = [r[7]+r[3], 0, 0, 0, r[3], 0, 0, 0]
    assert tuple(witness(ghz(t)) for t in (q, flipped, j)) == (3700, 1840, 420)
    assert 2*1024*(420+Q(3280, 1024))**300 < 436**300


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    branch_bound()
    print(f'Verified the branch bound and ten identities with {check()} nonnegative terms.')
