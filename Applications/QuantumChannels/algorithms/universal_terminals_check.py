"""Reconstruct initial sets with a bound on clique vertices."""

from fractions import Fraction
from itertools import combinations_with_replacement, product

from missing_pair_check import check


def prices():
    def term(s):
        return Fraction(1, 2**((s+2)*(s+1)//2 - 1))

    # Majorize the tail from s=3 by a geometric series.
    large = sum(term(s)*(1+Fraction(1, 2**(s+2)))**11 for s in (1, 2))
    large += term(3)*(1+Fraction(1, 32))**11 * Fraction(32, 31)
    assert large < Fraction(98, 100)
    mixed = (term(1) + term(2) + term(3) * Fraction(32, 31)) * Fraction(5, 4)**2
    assert mixed < Fraction(1, 2)
    for k in range(4):
        # k eligible exceptions before the first further universal terminal.
        total = Fraction(5, 4)**k - 1 + mixed * Fraction(9, 8)**(3-k) / 8**k
        assert total < 1


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    prices()
    for n, cap, quota in [(5, 2, 1), (6, 0, 1), (6, 0, 2)]:
        types = [u for u in range(1 << n) if u.bit_count() >= 2]
        runs = [check(n, extra, gaps=(3, 5, 6), quota=quota) for k in range(cap+1)
                for extra in combinations_with_replacement(types, k)]
        print(n, 'terminals,', quota, 'allowed,', len(runs), 'graphs,',
              sum(runs), 'coefficients', flush=True)
    runs = [check(5, extra, powers, (3, 5, 6), 1)
            for extra in [(7, 11), (31, 31), (7, 24), (14, 21)]
            for powers in product(range(3), repeat=2)]
    print(len(runs), 'power choices,', sum(runs), 'coefficients', flush=True)
    for h in (1, 2, 3):
        gaps = (17, 18, 20)[:h]
        runs = [check(5, extra, gaps=gaps, quota=3, clique=15)
                for extra in [(), (17,), (28,), (31,)]]
        print(h, 'missing, four-clique,', len(runs), 'graphs,',
              sum(runs), 'coefficients', flush=True)
