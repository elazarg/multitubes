"""Exercise adaptive profile recovery with exact rational capacity oracles."""

from fractions import Fraction
from itertools import combinations
from math import prod
from random import Random

from parity_profile import profile
from parity_recovery import _invert, _queries, _subsets, recover
from ppt_boundary import _signed_sums


def check(instance):
    k = instance.terminal_count
    sizes = []

    def capacity(i, levels):
        active = sum(1 << j for j, t in enumerate(levels) if t)
        assert not levels[i] and active < 1 << i
        sizes.append(1 + active.bit_count())
        if instance.forced_zero & (1 << i):
            return Fraction(0)
        # Independently intersect all the affine inequalities for the
        # active terminals, including the singleton at the queried site.
        small = instance.restrict(active | (1 << i))
        values = tuple(t for t in levels if t) + (Fraction(1),)
        signs = _signed_sums(values, small.terminal_edges)
        poly = [a * b for a, b in zip(signs, small.ratios, strict=True)]
        half = len(poly) // 2
        cap = Fraction(1)
        for subset in range(half):
            base = sum(poly[a] for a in _subsets(subset))
            slope = sum(poly[a + half] for a in _subsets(subset))
            assert base > 0
            if slope < 0:
                cap = min(cap, -base / slope)
        assert small.accepts(values[:-1] + (cap,))
        return cap

    found = recover(k, instance.terminal_edges, capacity)
    assert found.distinguish(instance) is None
    assert len(sizes) <= k * (1 + len(instance.factors))
    assert max(sizes, default=0) <= (1 + len(instance.factors)).bit_length()
    return len(sizes), max(sizes, default=0)


def main():
    for mask in range(1, 1 << 12):
        points = {i for i in range(12) if mask & (1 << i)}
        values = {i: Fraction(i + 3, i + 2) for i in points}
        readings = {a: prod(v ** ((-1) ** (i & a).bit_count()) for i, v in values.items())
                    for a in _queries(points)}
        assert _invert(points, readings) == values
    print("Verified all 4095 nonempty interpolation problems on twelve candidate masks.")
    rng = Random(300219)
    for k in range(1, 9):
        for _ in range(40):
            points = {m for m in range(1 << k) if not rng.randrange(4)}
            rows = _queries(points)
            assert len(rows) == len(points)
            assert all(set(_subsets(d)) <= rows for d in rows)
    passing = 0
    for _ in range(300):
        k, m = rng.randrange(7), rng.randrange(8)
        colors = [rng.randrange(2) for _ in range(k + m)]
        edges = [(a, b) for a, b in combinations(range(k + m), 2)
                 if colors[a] != colors[b] and rng.randrange(3) == 0]
        levels = [rng.choice((0, 1, Fraction(1, 4), Fraction(1, 8))) for _ in range(m)]
        instance = profile(k, levels, edges)
        if instance:
            check(instance)
            passing += 1
    print(f"Verified 320 interpolation families and {passing} feasible random inputs.")

    for k, masks in ((5, list(range(1, 32))),
                     (72, [rng.getrandbits(72) for _ in range(6)])):
        edges = [(j, k + i) for i, mask in enumerate(masks) for j in range(k) if mask & (1 << j)]
        instance = profile(k, [Fraction(1, 3)] * len(masks), edges)
        calls, width = check(instance)
        print(f"Recovered {len(masks)} stars on {k} terminals in {calls} calls of width {width}.")


if __name__ == "__main__":
    main()
