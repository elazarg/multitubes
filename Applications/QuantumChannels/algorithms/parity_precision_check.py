"""Recover exact parity profiles from adversarially perturbed capacity answers."""

from fractions import Fraction
from itertools import combinations
from random import Random

from parity_profile import ParityProfile, profile
from parity_recovery import _subsets, recover_approx
from ppt_boundary import _signed_sums


def check(instance):
    """Run both extreme error signs at the exact input height."""
    k = instance.terminal_count
    ratios = tuple(instance.ratio(mask) for mask in range(1 << k))
    height = max(max(r.numerator, r.denominator) for r in ratios)
    calls = 0
    for sign in (-1, 1):
        queries = []

        def capacity(i, levels, bits):
            active = sum(1 << j for j, level in enumerate(levels) if level)
            assert active < 1 << i
            degree = active.bit_count()
            denominator = 4 * max(1, degree) * height
            assert all(level == Fraction(1, denominator) for level in levels if level)
            assert bits == (256 * height**4 * denominator**degree - 1).bit_length()
            queries.append(degree)
            error = Fraction(sign, 1 << bits)
            if instance.forced_zero & (1 << i):
                return error

            # Intersect every affine inequality of the active restriction.
            local = instance.restrict(active | (1 << i))
            values = tuple(level for level in levels if level)
            terms = [a * b for a, b in zip(_signed_sums(values + (Fraction(1),),
                                                       local.terminal_edges),
                                          local.ratios, strict=True)]
            offset = 1 << degree
            exact = Fraction(1)
            for mask in range(offset):
                base = sum(terms[a] for a in _subsets(mask))
                slope = sum(terms[a | offset] for a in _subsets(mask))
                assert base >= Fraction(1, 2) and abs(slope) <= 2 * height
                if slope < 0:
                    exact = min(exact, -base / slope)
            assert exact >= Fraction(1, 4 * height)
            assert local.accepts(values + (exact,))
            return exact + error

        recovered = recover_approx(k, instance.terminal_edges, height, capacity)
        assert recovered.forced_zero == instance.forced_zero
        assert tuple(recovered.ratio(mask) for mask in range(1 << k)) == ratios
        assert len(queries) <= k * (len(instance.factors) + 1)
        assert max(queries, default=0) < (len(instance.factors) + 1).bit_length()
        calls += len(queries)
    return calls


def hard_pair(k, m):
    """Represent the star ratios at a common power to avoid irrational arithmetic."""
    full = (1 << k) - 1
    power = 1 << (k - 2)
    limits = []
    for parity in (0, 1):
        bases = {s: Fraction(2) for s in range(1, full + 1) if s.bit_count() % 2 == parity}
        bases[full] = bases.get(full, Fraction(1)) * m**power
        instance = ParityProfile(k, (), 0, power, tuple(sorted(bases.items())))
        for s in range(1, full):
            assert instance.ratio(s) == (2 * m if s.bit_count() % 2 else 2)
        assert instance.ratio(full) == (4 if parity else 1)
        check(instance)
        # Find the capacity by intersecting every subset constraint independently.
        x = Fraction(1, 4 * k * m)
        high = 1 << (k - 1)
        limit = Fraction(1)
        for mask in range(high):
            base, slope = Fraction(0), Fraction(0)
            for a in _subsets(mask):
                weight = (-x)**a.bit_count()
                base += weight * instance.ratio(a)
                slope -= weight * instance.ratio(a | high)
            assert base > 0 and slope < 0
            limit = min(limit, -base / slope)
        limits.append(limit)
    assert 0 < limits[1] - limits[0] <= Fraction(3, m * (2 * (m - 1) * (k - 1))**(k - 1))


def main():
    """Check exact reconstruction with tight heights and noncommon denominators."""
    cases = [
        ParityProfile(0, (), 0, 1, ()),
        ParityProfile(4, ((0, 1), (1, 2)), 5, 1, ()),
        ParityProfile(4, (), 2, 1, ((1, Fraction(2**80 + 1, 2**80)), (13, Fraction(11, 9)))),
        ParityProfile(6, (), 8, 1, ((1, Fraction(11, 7)), (18, Fraction(19, 17)),
                                   (32, Fraction(13, 8)), (53, Fraction(907, 883)))),
        ParityProfile(5, (), 0, 1,
                      tuple((mask, Fraction(mask + 2, mask + 1)) for mask in range(1, 32))),
    ]
    rng = Random(518030)
    for _ in range(140):
        k, m = rng.randrange(8), rng.randrange(8)
        colors = [rng.randrange(2) for _ in range(k + m)]
        edges = [(a, b) for a, b in combinations(range(k + m), 2)
                 if colors[a] != colors[b] and rng.randrange(3) == 0]
        levels = [rng.choice((0, 1, Fraction(1, 5), Fraction(2, 17))) for _ in range(m)]
        instance = profile(k, levels, edges)
        if instance is not None:
            cases.append(instance)
    calls = sum(check(instance) for instance in cases)
    print(f"Verified {len(cases)} profiles with both error signs in {calls} queries.")
    for k in (2, 4, 6):
        for m in (3, 17, 2**32):
            hard_pair(k, m)
    print("Verified 9 hard pairs, including the capacity gap and exact recovery.")


if __name__ == "__main__":
    main()
