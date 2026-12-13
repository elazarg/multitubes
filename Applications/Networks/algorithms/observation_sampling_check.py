"""Check sampling-based partition recovery on exact and perturbed histograms."""

from fractions import Fraction
from itertools import permutations, product
from math import isqrt, log

from boundary_network import equilibria
from observation_sampling import (
    PairCounts, pair_counts, prime_context, prime_partition, recover_partition, sample_budget,
)


def _classify(cells: PairCounts, bound: int, independent: bool, known_total: bool) -> None:
    expected = ((0,), (1,)) if independent else ((0, 1),)
    assert recover_partition(2, {(0, 1): cells}, bound, known_total=known_total) == expected


def check_small() -> None:
    """Check small nonnegative tables and perturbations just within the error radius."""
    checked = 0
    for cells in product(range(5), repeat=4):
        a, b, c, d = cells
        total = sum(cells)
        if total == 0 or a * d < b * c:
            continue
        independent = a * d == b * c
        for bound, exact in ((total, True), (total, False), (total + 5, False)):
            _classify(cells, bound, independent, exact)
            replication = 2 * bound if exact else 8 * bound * isqrt(bound)
            for donor, receiver in permutations(range(4), 2):
                if not cells[donor]:
                    continue
                # Shift just under one error radius of probability mass.
                perturbed = [x * replication for x in cells]
                perturbed[donor] -= total - 1
                perturbed[receiver] += total - 1
                _classify(tuple(perturbed), bound, independent, exact)
        checked += 1
    print(f"Checked exact and near-threshold frequencies for {checked} small tables.")


def check_hard_pairs() -> None:
    """Check dependent and independent laws separated by order B to the power -3/2."""
    for a in (2, 3, 4, 10, 100, 1000):
        q = (a * a, a * (a + 1), a * (a + 1), (a + 1) ** 2)
        p = tuple(((a - 1) * value + a - 1) // a for value in q)
        assert q[0] * q[3] == q[1] * q[2]
        assert p[0] * p[3] - p[1] * p[2] == a - 1
        bound = sum(q)
        assert sum(p) <= bound
        distance = max(abs(Fraction(x, sum(p)) - Fraction(y, bound))
                       for x, y in zip(p, q, strict=True))
        assert Fraction(1, 6 * a ** 3) < distance < Fraction(1, 4 * a ** 3)
        _classify(q, bound, True, False)
        _classify(p, bound, False, False)


def check_blocks_and_budget() -> None:
    """Check transitive closure, singleton blocks and the numerical sample guarantee."""
    rows = ((a, a, b, 1, b) for a, b in product(range(2), repeat=2))
    counts = pair_counts(rows, 5)
    for exact, bound in ((True, 4), (False, 9)):
        assert recover_partition(5, counts, bound, known_total=exact) == ((0, 1), (2, 4), (3,))
        budget = sample_budget(5, bound, 0.01, known_total=exact)
        inverse_radius = 2 * bound if exact else 8 * bound * isqrt(bound)
        assert log(8 * 10 / 0.01) <= 2 * budget / inverse_radius ** 2
    assert recover_partition(0, {}, 1) == ()
    assert recover_partition(1, {}, 1) == ((0,),)
    assert sample_budget(1, 1, 0.1) == 0


def check_prime() -> None:
    """Evaluate all small two-port tables with prime total by exact context weights."""
    for total in (2, 3, 5, 7):
        weights = [0] * 4
        for a, b, *_ in equilibria(prime_context((2, 2), total)):
            weights[2 * a + b] += 1
        assert weights == [(3 * total) ** 2, 3 * total, 3 * total, 1]
        for a, b, c in product(range(total), repeat=3):
            d = total - a - b - c
            if d <= 0 or a * d < b * c:
                continue
            expected = ((0,), (1,)) if a * d == b * c else ((0, 1),)
            mass = [x * w for x, w in zip((a, b, c, d), weights, strict=True)]
            correct = sum(w for i, w in enumerate(mass)
                          if prime_partition((bool(i & 2), bool(i & 1))) == expected)
            assert 3 * correct >= 2 * sum(mass)
    assert prime_partition((True, False, True, False)) == ((0,), (1, 3), (2,))


if __name__ == "__main__":
    check_prime()
    check_small()
    check_hard_pairs()
    check_blocks_and_budget()
