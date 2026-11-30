#!/usr/bin/env python3
"""Compare the concave window index against direct replay and stepwise inverses."""

from fractions import Fraction as F
from itertools import product
from random import Random
from sys import argv
from time import perf_counter

from concave_windows import (FAMILIES, Boundary, Cut, Mobius, MobiusFamily, StorageFamily,
                             WindowIndex, ZERO_CUT)


NO = Boundary.IMPOSSIBLE
ALL = Boundary.UNBOUNDED


def physical(kind, record, value):
    """One step of the log, written from the model rather than from composed maps."""
    if kind == "beverton-holt":
        growth, capacity, stocking = (None if v is None else F(v) for v in record)
        crowding = 1 if capacity is None else 1 + value / capacity
        return growth * value / crowding + stocking
    if kind == "mobius":
        a, b, c, d = (F(v) for v in record)
        return (a * value + b) / (c * value + d)
    retention, inflow, capacity = record
    raw = F(retention) * value + F(inflow)
    return raw if capacity is None else min(F(capacity), raw)


def preimage(kind, record, threshold):
    """Largest prior whose one-step image is at most threshold, or a Boundary."""
    if kind == "beverton-holt":
        growth, capacity, stocking = (None if v is None else F(v) for v in record)
        room = threshold - stocking
        if room < 0:
            return NO
        if growth == 0:
            return ALL
        if capacity is None:
            return room / growth
        excess = growth - room / capacity
        return ALL if excess <= 0 else room / excess
    if kind == "mobius":
        a, b, c, d = (F(v) for v in record)
        if threshold * d < b:
            return NO
        if a <= threshold * c:
            return ALL
        return (threshold * d - b) / (a - threshold * c)
    retention, inflow, capacity = (None if v is None else F(v) for v in record)
    if capacity is not None and capacity <= threshold:
        return ALL
    if inflow > threshold:
        return NO
    return ALL if retention == 0 else (threshold - inflow) / retention


def replay(kind, steps, profile, left, right, initial, cap):
    current = F(initial)
    values = []
    for time in range(left + 1, right + 1):
        current = physical(kind, steps[time - 1], current)
        values.append(current / profile[time])
    peak = max(values, default=None)
    peak_time = left + 1 + values.index(peak) if values else None
    first = next((t for t, value in enumerate(values, start=left + 1) if value > cap), None)
    return current, peak, peak_time, first


def backward(kind, steps, profile, left, right, cap):
    upper = ALL
    for time in range(right, left, -1):
        threshold = cap * profile[time]
        if upper is not ALL:
            threshold = min(threshold, upper)
        upper = preimage(kind, steps[time - 1], threshold)
        if upper is NO:
            return NO
    return upper


def check_query(kind, index, steps, profile, left, right, initial, cap):
    reference = replay(kind, steps, profile, left, right, initial, cap)
    report = index.analyze(left, right, initial, cap)
    output = (report.final_value, report.peak_ratio, report.peak_time, report.first_excess)
    assert output == reference, (kind, steps, profile, left, right, initial, cap, output,
                                 reference)
    bound = index.safe_initial(left, right, cap)
    baseline = backward(kind, steps, profile, left, right, cap)
    assert bound == baseline, (kind, steps, profile, left, right, cap, bound, baseline)
    meets = bound is ALL or (bound is not NO and initial <= bound)
    assert meets == (report.first_excess is None)


def check_crossings(family, maps, random):
    """Every prefix pair: the sampled strict-dominance set matches the reported cut."""
    prefixes, prefix = [], family.identity
    for mapping in maps:
        prefix = family.after(mapping, prefix)
        prefixes.append(prefix)
    for i, earlier in enumerate(prefixes):
        for later in prefixes[i + 1:]:
            cut = family.dominance_cut(earlier, later)
            points = {F(random.randrange(1, 400), random.randrange(1, 40)) for _ in range(12)}
            if cut is not None and cut != ZERO_CUT:
                approx = F(cut.base) + F(round(float(cut.radicand) ** 0.5 * 10**6), 10**6)
                points |= {approx + F(k, 10**4) for k in range(-3, 4) if approx + F(k, 10**4) > 0}
                if cut.radicand == 0:
                    points.add(cut.base)
            seen_false = False
            for x in sorted(points):
                wins = family.apply(later, x) > family.apply(earlier, x)
                predicted = cut is None or Cut(x).compare(cut) < 0
                assert wins == predicted, (earlier, later, cut, x)
                assert not (wins and seen_false), (earlier, later, x)
                seen_false |= not wins


def test_examples():
    bh = MobiusFamily("beverton-holt")
    # The stocked Beverton-Holt matrix.
    assert bh.step([3, 40, 2]) == Mobius(122, 80, 1, 40)  # ((R + q/M), q; 1/M, 1) scaled by 40
    m = bh.step(["5/2", 30, 3])
    for x in (F(0), F(7, 3), F(100)):
        assert bh.apply(m, x) == physical("beverton-holt", ["5/2", 30, 3], x)
    # A genuinely irrational crossing between two stocked Beverton-Holt prefixes.
    steps = [[2, None, 0], [1, 1, 1]]
    index = WindowIndex(bh, steps)
    cut = index.root.envelope.pieces[1].cut
    assert cut.radicand != 0 and Cut(cut.base, cut.radicand) == cut
    # P1(x) = 2x and P2(x) = 2x/(1+2x) + 1 cross where 4x^2 - 2x - 1 = 0, at (1 + sqrt(5))/4.
    assert cut == Cut(F(1, 4), F(5, 16))
    assert index.analyze(0, 2, F(80, 100)).peak_time == 2
    assert index.analyze(0, 2, F(81, 100)).peak_time == 1
    assert index.safe_initial(0, 2, F(3, 2)) == F(1, 2)
    # Storage: a crossing at a knee, a crossing past it, and an unattained bound.
    storage = StorageFamily()
    index = WindowIndex(storage, [[2, 0, 4], [1, 3, 5]])
    # P1 = min(4, 2x), P2 = min(5, min(4, 2x) + 3); P2 > P1 everywhere.
    assert index.root.envelope.pieces[0].time == 2 and len(index.root.envelope.pieces) == 1
    index = WindowIndex(storage, [[3, 0, None], [F(1, 2), 1, 4]])
    # P1 = 3x, P2 = min(4, 3x/2 + 1): cut at x = 2/3.
    assert index.root.envelope.pieces[1].cut == Cut(F(2, 3))
    assert index.analyze(0, 2, F(1, 2)).peak_time == 2
    assert index.analyze(0, 2, F(2, 3)).peak_time == 1
    assert index.safe_initial(0, 1, 4) == F(4, 3)
    assert WindowIndex(storage, [[1, 1, 3]]).safe_initial(0, 1, 3) is ALL
    assert WindowIndex(storage, [[1, 4, 3]]).safe_initial(0, 1, 2) is NO
    # A full-size envelope for both families: every prefix is the unique peak somewhere.
    count = 48
    affine = [(count, 0)]
    intercept = 0
    for time in range(1, count):
        gain = F(count - time, count - time + 1)
        nxt = intercept + count - time
        affine.append((gain, nxt - gain * intercept))
        intercept = nxt
    for family, steps in ((storage, [[g, q, None] for g, q in affine]),
                          (bh, [[g, None, q] for g, q in affine])):
        index = WindowIndex(family, steps)
        assert len(index.root.envelope.pieces) == count
        assert [index.analyze(0, count, F(2 * i + 1, 2)).peak_time
                for i in range(count)] == list(range(count, 0, -1))


def test_lower_clamp_counterexample():
    """max(l, a*x + b) is convex: P1(x) = x and P2(x) = max(1, 2x - 2) cross twice."""
    def p2(x):
        return max(F(1), 2 * x - 2)
    signs = [(x, p2(x) > x) for x in (F(1, 2), F(1), F(3, 2), F(2), F(5, 2), F(3))]
    assert signs == [(F(1, 2), True), (F(1), False), (F(3, 2), False), (F(2), False),
                     (F(5, 2), True), (F(3), True)]
    # With every slope at most one, G(y) - y = max(L - y, (A - 1) y + B) is nonincreasing,
    # so lower clamps alone cross once; the failure above needs a slope above one.
    random = Random(8807)
    points = [F(k, 8) for k in range(1, 120)]
    for _ in range(400):
        steps = [(F(random.randint(0, 3), 2), F(random.randint(0, 8), 4),
                  F(random.randint(0, 4), 4)) for _ in range(random.randint(2, 6))]
        steps = [(l, b - 1, min(a, F(1))) for l, b, a in steps]
        rows = []
        for x in points:
            row, y = [], x
            for floor, shift, slope in steps:
                y = max(floor, slope * y + shift)
                row.append(y)
            rows.append(row)
        for i in range(len(steps)):
            for j in range(i + 1, len(steps)):
                wins = [row[j] > row[i] for row in rows]
                assert wins == sorted(wins, reverse=True), (steps, i, j)


PALETTES = {
    "mobius": ((0, 0, 0, 1), (1, 0, 0, 1), (2, 1, 1, 3), (3, 0, 1, 1), (1, 2, 0, 1),
               (4, 2, 2, 1)),
    "beverton-holt": ((0, None, 1), (2, 3, 0), (3, 1, 1), (1, None, 2), ("1/2", 4, 1),
                      (4, 2, 0)),
    "storage": ((0, 1, None), (1, 0, 2), (2, 1, 3), ("1/2", 2, None), (1, 1, 0),
                (3, 0, 5)),
}


def random_record(kind, random):
    if kind == "beverton-holt":
        return (F(random.randint(0, 7), random.randint(1, 3)),
                random.choice([None, F(random.randint(1, 30), random.randint(1, 3))]),
                F(random.randint(0, 6), random.randint(1, 4)))
    if kind == "mobius":
        while True:
            a, b, c, d = (F(random.randint(0, 6), random.randint(1, 3)) for _ in range(4))
            if d > 0 and a * d >= b * c:
                return (a, b, c, d)
    return (F(random.randint(0, 6), random.randint(1, 4)),
            F(random.randint(0, 9), random.randint(1, 3)),
            random.choice([None, F(random.randint(0, 25), random.randint(1, 2))]))


def main():
    test_examples()
    test_lower_clamp_counterexample()
    queries = 0
    for kind, palette in PALETTES.items():
        family = FAMILIES[kind]()
        for length in range(5):
            for steps in product(palette, repeat=length):
                profile = (F(1), F(2), F(3, 2), F(1, 2), F(4))[:length + 1]
                index = WindowIndex(family, steps, profile)
                for left in range(length + 1):
                    for right in range(left, length + 1):
                        for initial, cap in product((F(0), F(2, 3), F(5)),
                                                    (F(0), F(1), F(2), F(5))):
                            check_query(kind, index, steps, profile, left, right, initial, cap)
                            queries += 1
    random = Random(52203)
    chains = 0
    for kind in PALETTES:
        family = FAMILIES[kind]()
        for length in (15, 31, 64, 127):
            for _ in range(6):
                profile = [F(random.randint(1, 5), random.randint(1, 3))
                           for _ in range(length + 1)]
                steps = [random_record(kind, random) for _ in range(length)]
                index = WindowIndex(family, steps, profile)
                for _ in range(120):
                    left = random.randrange(length + 1)
                    right = random.randrange(left, length + 1)
                    initial, cap = (F(random.randrange(150), random.randint(1, 31))
                                    for _ in range(2))
                    check_query(kind, index, steps, profile, left, right, initial, cap)
                    queries += 1
        for _ in range(300):
            maps = [family.step(random_record(kind, random))
                    for _ in range(random.randint(2, 7))]
            check_crossings(family, maps, random)
            chains += 1
    print(f"Verified {queries:,} exact report/bound pairs, {chains} crossing chains, "
          "and targeted boundary cases.")


def benchmark():
    random = Random(52967)
    count, queries = 2048, 400
    for kind in ("beverton-holt", "storage"):
        family = FAMILIES[kind]()
        if kind == "beverton-holt":
            steps = [(F(random.randint(5, 13), 4), F(random.randint(20, 40)),
                      F(random.randint(0, 3), 2) if i % 9 else F(0)) for i in range(count)]
        else:
            steps = [(F(random.randint(15, 19), 20), F(random.randint(0, 6)),
                      F(random.randint(10, 20))) for i in range(count)]
        profile = [F(20 + i % 7, 1) for i in range(count + 1)]
        start = perf_counter()
        index = WindowIndex(family, steps, profile)
        print(f"{kind}: build ({count} steps) {perf_counter() - start:.3f} s")
        for label, shortest, longest in (("short", 1, 4), ("long", 512, 1536)):
            workload = []
            for _ in range(queries):
                length = random.randint(shortest, longest)
                left = random.randint(0, count - length)
                workload.append((left, left + length, F(random.randrange(80)),
                                 F(random.randrange(10, 30), 20)))
            start = perf_counter()
            direct = [(replay(kind, steps, profile, left, right, prior, cap),
                       backward(kind, steps, profile, left, right, cap))
                      for left, right, prior, cap in workload]
            direct_time = perf_counter() - start
            start = perf_counter()
            indexed = []
            for left, right, prior, cap in workload:
                report = index.analyze(left, right, prior, cap)
                indexed.append(((report.final_value, report.peak_ratio, report.peak_time,
                                 report.first_excess), index.safe_initial(left, right, cap)))
            indexed_time = perf_counter() - start
            assert indexed == direct
            print(f"{kind}: {queries} {label} windows: direct {direct_time:.3f} s, "
                  f"index {indexed_time:.3f} s")


if __name__ == "__main__":
    if argv[1:] == ["--benchmark"]:
        benchmark()
    else:
        main()
