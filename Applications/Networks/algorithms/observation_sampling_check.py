"""Check sampling-based partition recovery on exact and perturbed histograms."""

from fractions import Fraction
from itertools import permutations, product
from math import isqrt, log, prod

from boundary_network import equilibria
from observation_sampling import (
    PairCounts,
    composite_hard_pair,
    pair_counts,
    prime_context,
    prime_partition,
    prime_passive_budget,
    prime_passive_partition,
    recover_partition,
    sample_budget,
)
from two_port_pinned import realize_pinned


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


def check_composites() -> None:
    """Check order-1/M relative perturbations at the same fixed composite total."""
    for a, b in product(range(2, 16), repeat=2):
        q, p = composite_hard_pair(a, b)
        total = a * b
        assert sum(q) == sum(p) == total
        assert q[0] * q[3] == q[1] * q[2]
        assert p[0] * p[3] - p[1] * p[2] == total
        assert 9 * min(q) >= total
        assert realize_pinned(p) is not None and realize_pinned(q) is not None
        assert tuple(y - x for x, y in zip(q, p, strict=True)) == (1, -1, -1, 1)
        _classify(q, total, True, True)
        _classify(p, total, False, True)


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


def check_prime_passive() -> None:
    """Replay the prime-total lower bound pair and verify its exact passive separation."""
    assert prime_passive_partition([(1, 0, 1, 1), (1, 1, 1, 0)], 4) == ((0,), (1, 3), (2,))
    display = ((0, 0), (1, 1))
    for total in (2, 3, 5, 11, 31):
        independent = realize_pinned((0, 0, 0, total))
        dependent = realize_pinned((1, 0, 0, total - 1))
        assert independent is not None and dependent is not None
        histories = [tuple(state[:2] for state in equilibria(network))
                     for network in (independent, dependent)]
        assert [len(history) for history in histories] == [total, total]
        assert histories[0].count(display[1]) == total
        assert histories[1].count(display[0]) == 1
        assert histories[1].count(display[1]) == total - 1
        assert prime_passive_partition(histories[0], 2) == ((0,), (1,))
        assert prime_passive_partition(histories[1], 2) == ((0, 1),)
        counts = (1, total - 1)
        correct = sum(prod(counts[i] for i in indices)
                      for indices in product(range(2), repeat=3)
                      if prime_passive_partition((display[i] for i in indices), 2) == ((0, 1),))
        same = Fraction(total - 1, total)
        assert Fraction(correct, total ** 3) == 1 - same ** 3
        # An all-top transcript is possible under either law.
        assert 1 - same ** ((total - 1) // 3) < Fraction(1, 3)
        budget = prime_passive_budget(total, 1 / 3)
        assert same ** budget < Fraction(1, 3)


if __name__ == "__main__":
    check_prime()
    check_prime_passive()
    check_small()
    check_hard_pairs()
    check_composites()
    check_blocks_and_budget()
