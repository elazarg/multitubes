#!/usr/bin/env python3
"""Exact replay of every window against the two-clamp storage window index.

Each step is evaluated from its record, min(cap, max(floor, retention * p + inflow)). Level,
reserve and ratio queries are compared with forward replay on every window of random and
exhaustive logs. Safe initial levels are compared with a backward pass that inverts one step
at a time and probed on both sides. Every pair of running composites of random chains is
tested against its reported crossing. The script also measures how often single crossing fails
once retentions may exceed one, and requires three mutants to be caught: the index with the
retention test removed, the ratio form with a profile that amplifies slopes, and a crossing
primitive that ignores floors. It exits with status 1 on any mismatch or surviving mutant.
"""

from __future__ import annotations

from fractions import Fraction as F
from itertools import product
from random import Random
import sys
from time import perf_counter

from storage_windows import (
    Band, Boundary, LevelWindows, RetentionFamily, ReserveWindows, ZERO_CUT, band, demo,
    ratio_index,
)
from reflection_impulses import Stage

NO, ALL = Boundary.IMPOSSIBLE, Boundary.UNBOUNDED
failures: list[str] = []


def check(condition: bool, message: str) -> None:
    if not condition:
        failures.append(message)


def physical(record, p: F) -> F:
    a, b, lo, hi = record
    value = max(F(lo), F(a) * p + F(b))
    return value if hi is None else min(F(hi), value)


def replay(records, left: int, right: int, initial: F) -> list[F]:
    levels, p = [], initial
    for t in range(left + 1, right + 1):
        p = physical(records[t - 1], p)
        levels.append(p)
    return levels


def peak(scores: list[F], left: int):
    if not scores:
        return None, None
    best = max(scores)
    return best, left + 1 + scores.index(best)


def upper_preimage(record, bound):
    """Largest p >= 0 with step(p) <= bound, written from the record."""
    if bound is ALL:
        return ALL
    a, b, lo, hi = (None if v is None else F(v) for v in record)
    if hi is not None and hi <= bound:
        return ALL
    if lo > bound:
        return NO
    if a == 0:
        return ALL if b <= bound else NO
    x = (bound - b) / a
    return x if x >= 0 else NO


def lower_preimage(record, need: F):
    """Least p >= 0 with step(p) >= need, or NO."""
    a, b, lo, hi = (None if v is None else F(v) for v in record)
    if lo >= need:
        return F(0)
    if hi is not None and hi < need:
        return NO
    if a == 0:
        return F(0) if b >= need else NO
    return max(F(0), (need - b) / a)


def safe_upper(records, caps, left, right, margin):
    bound = ALL
    for t in range(right, left, -1):
        limit = caps[t] + margin
        bound = limit if bound is ALL else min(bound, limit)
        bound = upper_preimage(records[t - 1], bound)
        if bound is NO:
            return NO
    return bound


def safe_lower(records, reserves, left, right, margin, capacity):
    need = F(0)
    for t in range(right, left, -1):
        need = max(need, reserves[t] - margin)
        need = lower_preimage(records[t - 1], need)
        if need is NO:
            return NO
    return need if need <= capacity else NO


def probe_upper(records, caps, left, right, margin, bound) -> None:
    def meets(x):
        return all(p <= caps[t] + margin
                   for t, p in enumerate(replay(records, left, right, x), left + 1))
    if bound is ALL:
        check(meets(F(10) ** 6), "unbounded safe set fails far out")
    elif bound is NO:
        check(left == right or not meets(F(0)), "impossible safe set met at zero")
    else:
        check(meets(bound) and not meets(bound + F(1, 10 ** 9)), "safe bound not tight")


def level_case(records, caps, family=None) -> int:
    windows = LevelWindows(records, caps, family)
    n, count = len(records), 0
    for left in range(n + 1):
        for right in range(left, n + 1):
            for initial in (F(0), F(1, 3), F(2), F(7, 2), F(9)):
                levels = replay(records, left, right, initial)
                scores = [p - caps[t] for t, p in enumerate(levels, left + 1)]
                margin = F(1, 2) if (left + right) % 2 else F(0)
                report = windows.analyze(left, right, initial, margin)
                breach = next((left + 1 + k for k, s in enumerate(scores) if s > margin), None)
                expect = (levels[-1] if levels else initial, *peak(scores, left), breach)
                got = (report.final_level, report.peak_excess, report.peak_time,
                       report.first_breach)
                check(got == expect, f"level report {left},{right},{initial}: {got} {expect}")
                count += 1
            for margin in (F(0), F(1, 2), F(-1)):
                bound = windows.safe_initial(left, right, margin)
                expect = safe_upper(records, caps, left, right, margin)
                check(bound == expect, f"level safe {left},{right}: {bound} {expect}")
                probe_upper(records, caps, left, right, margin, bound)
                count += 1
    return count


def reserve_case(records, capacity, reserves) -> int:
    windows = ReserveWindows(records, capacity, reserves)
    n, count = len(records), 0
    for left in range(n + 1):
        for right in range(left, n + 1):
            for initial in (F(0), F(1, 2), capacity / 3, capacity):
                levels = replay(records, left, right, initial)
                short = [reserves[t] - p for t, p in enumerate(levels, left + 1)]
                margin = F(1, 4) if (left + right) % 2 else F(0)
                report = windows.analyze(left, right, initial, margin)
                breach = next((left + 1 + k for k, s in enumerate(short) if s > margin), None)
                expect = (levels[-1] if levels else initial, *peak(short, left), breach)
                got = (report.final_level, report.worst_shortfall, report.shortfall_time,
                       report.first_breach)
                check(got == expect, f"reserve report {left},{right},{initial}")
                count += 1
            for margin in (F(0), F(1, 2)):
                low = windows.lowest_safe_initial(left, right, margin)
                expect = F(0) if left == right else safe_lower(
                    records, reserves, left, right, margin, capacity)
                check(low == expect, f"reserve safe {left},{right}: {low} {expect}")
                if isinstance(low, F):
                    ok = all(p >= reserves[t] - margin for t, p in
                             enumerate(replay(records, left, right, low), left + 1))
                    check(ok, "reserve bound fails")
                    if low > 0:
                        below = low - F(1, 10 ** 9)
                        check(not all(p >= reserves[t] - margin for t, p in enumerate(
                            replay(records, left, right, below), left + 1)), "reserve not tight")
                count += 1
    return count


def ratio_case(records, profile) -> int:
    index = ratio_index(records, profile)
    n, count = len(records), 0
    for left in range(n + 1):
        for right in range(left, n + 1):
            for initial in (F(0), F(1), F(5, 2)):
                levels = replay(records, left, right, initial)
                ratios = [p / profile[t] for t, p in enumerate(levels, left + 1)]
                report = index.analyze(left, right, initial, 1)
                breach = next((left + 1 + k for k, r in enumerate(ratios) if r > 1), None)
                expect = (levels[-1] if levels else initial, *peak(ratios, left), breach)
                got = (report.final_value, report.peak_ratio, report.peak_time,
                       report.first_excess)
                check(got == expect, "ratio report")
                count += 1
    return count


# Generators -----------------------------------------------------------------------------------

SLOPES = (F(0), F(1, 4), F(1, 2), F(3, 4), F(1), F(1))


def random_record(rng: Random, slopes=SLOPES, capped: bool | None = None):
    a = rng.choice(slopes)
    b = F(rng.randrange(-8, 9), rng.randrange(1, 3))
    lo = F(rng.choice((0, 0, 0, 1, 2)), rng.randrange(1, 3))
    if capped is None:
        capped = rng.randrange(4) > 0
    hi = lo + F(rng.randrange(0, 12), 2) if capped else None
    return (a, b, lo, hi)


def random_log(rng: Random, length: int, slopes=SLOPES):
    return [random_record(rng, slopes) for _ in range(length)]


def random_caps(rng: Random, n: int):
    return [F(rng.randrange(-2, 12), rng.randrange(1, 3)) for _ in range(n + 1)]


PALETTE = [(F(1), F(2), F(0), F(5)), (F(1, 2), F(-1), F(1), F(4)), (F(1), F(-3), F(1), None),
           (F(3, 4), F(3), F(0), F(3)), (F(0), F(2), F(1), F(6)), (F(1), F(0), F(2), F(2))]


# Crossing chains and sharpness ----------------------------------------------------------------

def gaps_lower_set(earlier: Band, later: Band) -> bool:
    """Whether {x >= 0 : later(x) > earlier(x)} is an initial segment, exactly."""
    points = sorted({F(0), *earlier.knees(), *later.knees()})
    values = [later(x) - earlier(x) for x in points]
    tail = (later(points[-1] + 1) - earlier(points[-1] + 1)) - values[-1]
    positive = [v > 0 for v in values]
    if any(positive[k + 1] and not positive[k] for k in range(len(points) - 1)):
        return False
    return all(positive) or not (tail > 0 or tail == 0 and values[-1] > 0)


def composites(family: RetentionFamily, records):
    prefix, out = family.identity, []
    for record in records:
        prefix = family.after(family.step(record), prefix)
        out.append(prefix)
    return out


def crossing_chains(rng: Random, chains: int) -> int:
    family, tested = RetentionFamily(), 0
    for _ in range(chains):
        records = random_log(rng, rng.randrange(2, 9))
        maps = composites(family, records)
        for x in (F(0), F(1, 3), F(5, 2), F(11)):
            p = x
            for record, composite in zip(records, maps):
                p = physical(record, p)
                check(composite(x) == p, "composition law")
        for i, j in ((i, j) for i in range(len(maps)) for j in range(i + 1, len(maps))):
            earlier, later = maps[i], maps[j]
            cut = family.dominance_cut(earlier, later)
            knees = sorted({*earlier.knees(), *later.knees()})
            samples = {F(1, 10 ** 4), *knees, *(k + F(1, 7) for k in knees), F(10 ** 4)}
            if cut is not None and cut != ZERO_CUT:
                tau = cut.base
                samples |= {tau, tau - F(1, 10 ** 6), tau + F(1, 10 ** 6), tau / 2}
            for x in (s for s in samples if s > 0):
                above = later(x) > earlier(x)
                expect = cut is None or (cut != ZERO_CUT and x < cut.base)
                check(above == expect, "crossing cut")
            check((later(F(0)) > earlier(F(0))) == (cut != ZERO_CUT), "dominance at zero")
            tested += 1
    return tested


def sharpness(rng: Random, chains: int, slopes) -> int:
    family, failed = RetentionFamily(max_slope=None), 0
    for _ in range(chains):
        maps = composites(family, random_log(rng, rng.randrange(2, 7), slopes))
        failed += any(not gaps_lower_set(maps[i], maps[j])
                      for i in range(len(maps)) for j in range(i + 1, len(maps)))
    return failed


def explicit_failures() -> None:
    """For every slope A > 1, max(1, A (y - 2) + 2) after the identity crosses twice."""
    for slope in (F(101, 100), F(3, 2), F(2), F(3)):
        for hi in (None, F(50)):
            g = band(slope, 2 - 2 * slope, 1, hi)
            check(not gaps_lower_set(Band(F(1), F(0), F(0), None), g), f"slope {slope} fails")
            check([g(y) > y for y in (F(1, 2), F(3, 2), F(5, 2))] == [True, False, True],
                  "pattern (0,1), (2, ...)")
    lossless = band(1, 0, 1, 3)
    check([lossless(y) > y for y in (F(1, 2), F(2), F(4))] == [True, False, False],
          "slope one keeps the lower set")


# Mutants --------------------------------------------------------------------------------------

def index_mismatch(windows: LevelWindows, records, caps) -> bool:
    n = len(records)
    for left in range(n + 1):
        for right in range(left + 1, n + 1):
            for initial in (F(0), F(1, 2), F(2), F(5)):
                levels = replay(records, left, right, initial)
                scores = [p - caps[t] for t, p in enumerate(levels, left + 1)]
                report = windows.analyze(left, right, initial, 0)
                breach = next((left + 1 + k for k, s in enumerate(scores) if s > 0), None)
                if ((report.peak_excess, report.peak_time) != peak(scores, left)
                        or report.first_breach != breach):
                    return True
            if windows.safe_initial(left, right) != safe_upper(records, caps, left, right, 0):
                return True
    return False


class FloorBlind(RetentionFamily):
    """Crossings computed as if the floors were absent, as for spill-only storage."""

    def dominance_cut(self, earlier, later):
        def strip(m):
            return m if m.slope == 0 else Band(m.slope, m.shift, F(-10 ** 9), m.cap)
        return super().dominance_cut(strip(earlier), strip(later))


def mutants(rng: Random) -> dict[str, tuple[int, int]]:
    results = {}
    steep = (F(0), F(1, 2), F(1), F(3, 2), F(2), F(3))
    caught = 0
    for _ in range(150):
        records = random_log(rng, rng.randrange(2, 8), steep)
        caps = random_caps(rng, len(records))
        caught += index_mismatch(LevelWindows(records, caps, RetentionFamily(None)),
                                 records, caps)
    results["retention test removed"] = (caught, 150)
    caught = 0
    for _ in range(150):
        records = random_log(rng, rng.randrange(2, 8))
        profile = [F(rng.randrange(1, 9), 2) for _ in range(len(records) + 1)]
        index = ratio_index(records, profile, RetentionFamily(None))
        n, wrong = len(records), False
        for left, right in ((l, r) for l in range(n + 1) for r in range(l + 1, n + 1)):
            for initial in (F(0), F(1), F(3)):
                levels = replay(records, left, right, initial)
                ratios = [p / profile[t] for t, p in enumerate(levels, left + 1)]
                report = index.analyze(left, right, initial, 1)
                breach = next((left + 1 + k for k, r in enumerate(ratios) if r > 1), None)
                wrong |= ((report.peak_ratio, report.peak_time) != peak(ratios, left)
                          or report.first_excess != breach)
        caught += wrong
    results["amplifying ratio profile"] = (caught, 150)
    caught = 0
    for _ in range(150):
        records = random_log(rng, rng.randrange(2, 8))
        caps = random_caps(rng, len(records))
        caught += index_mismatch(LevelWindows(records, caps, FloorBlind()), records, caps)
    results["floor-blind crossing"] = (caught, 150)
    # The two-step logs of the note: the identity, then max(1, 2y - 2), directly or as the
    # normalized form of max(1/2, y - 1) against the profile 1, 1, 1/2. From 3/2 the peak
    # is at time 1, while a stack that trusts single crossing reports time 2.
    steep = [(F(1), F(0), F(0), None), (F(2), F(-2), F(1), None)]
    report = LevelWindows(steep, None, RetentionFamily(None)).analyze(0, 2, F(3, 2))
    check((report.peak_excess, report.peak_time) == (F(1), 2), "steep mutant output")
    check(peak(replay(steep, 0, 2, F(3, 2)), 0) == (F(3, 2), 1), "steep truth")
    ratio = [(F(1), F(0), F(0), None), (F(1), F(-1), F(1, 2), None)]
    report = ratio_index(ratio, [1, 1, F(1, 2)], RetentionFamily(None)).analyze(0, 2, F(3, 2))
    check((report.peak_ratio, report.peak_time) == (F(1), 2), "ratio mutant output")
    for name, (count, _) in results.items():
        check(count > 0, f"mutant survived: {name}")
    return results


def refusals() -> None:
    attempts = (
        lambda: LevelWindows([(F(3, 2), 0, 0, None)]),
        lambda: ratio_index([(F(1), 0, 0, None)], [2, 1]),
        lambda: ReserveWindows([(F(1), 0, 0, None)], 4),
        lambda: ReserveWindows([(F(1), 0, 0, 5)], 4),
        lambda: band(1, 0, 2, 1),
        lambda: band(-1, 0, 0, None),
    )
    for attempt in attempts:
        try:
            attempt()
            check(False, "accepted an invalid log")
        except ValueError:
            pass


def demo_values() -> None:
    out = demo()
    reserve = [(r["first_breach"], r["lowest_safe_initial"]) for r in out["reserve"]]
    check(reserve == [(21, F(1507, 250)), (47, F(6931, 1000)), (69, F(5601, 1000))],
          "demo reserve")
    head = [(r["peak_time"], r["first_breach"], r["safe_initial"]) for r in out["headroom"]]
    check(head == [(10, None, F(159, 25)), (34, 34, NO), (60, 59, NO), (85, 82, NO)],
          "demo headroom")
    stage = LevelWindows([Stage(F(1, 2), 1, 0, 4), (F(1, 2), 1, 0, 4)])
    check(stage.analyze(0, 2, 4).final_level == F(5, 2), "reflection stage input")


def main() -> None:
    started = perf_counter()
    rng = Random(1500255)
    comparisons = 0
    for length in range(4):
        for records in product(PALETTE, repeat=length):
            records = list(records)
            for caps in ([F(3)] * (length + 1), [F(2 + (t % 3)) for t in range(length + 1)]):
                comparisons += level_case(records, caps)
            if all(r[3] is not None and r[3] <= 6 for r in records):
                comparisons += reserve_case(records, F(6), [F(1 + t % 2)
                                                            for t in range(length + 1)])
    logs = 0
    for _ in range(300):
        records = random_log(rng, rng.randrange(1, 11))
        comparisons += level_case(records, random_caps(rng, len(records)))
        capacity = F(rng.randrange(4, 12))
        capped = [(a, b, min(lo, capacity), capacity if hi is None else min(hi, capacity))
                  for a, b, lo, hi in records]
        comparisons += reserve_case(capped, capacity, [F(rng.randrange(0, 8), 2)
                                                       for _ in range(len(records) + 1)])
        profile = [F(1)] * (len(records) + 1)
        for t, record in enumerate(records, 1):
            profile[t] = profile[t - 1] * max(record[0], F(1, 2)) + F(rng.randrange(0, 3), 2)
        comparisons += ratio_case(records, profile)
        logs += 1
    pairs = crossing_chains(rng, 900)
    tame = sharpness(rng, 1500, (F(0), F(1, 4), F(1, 2), F(3, 4), F(1)))
    wild = sharpness(rng, 1500, tuple(F(k, 4) for k in range(13)))
    check(tame == 0, "single crossing failed with retention at most one")
    check(wild > 0, "no failure with retention up to three")
    explicit_failures()
    caught = mutants(rng)
    refusals()
    demo_values()
    elapsed = perf_counter() - started
    if failures:
        print(f"{len(failures)} mismatches; first: {failures[:5]}")
        sys.exit(1)
    print(f"{comparisons} exact window comparisons on palette logs and {logs} random logs, "
          f"{pairs} crossing pairs, demo and refusals passed in {elapsed:.1f} s.")
    print(f"Single crossing failed on {tame}/1500 chains with retention at most one and on "
          f"{wild}/1500 with retention up to three.")
    print("Mutants caught: " + ", ".join(f"{name} {c}/{t}" for name, (c, t) in caught.items())
          + ".")


if __name__ == "__main__":
    main()
