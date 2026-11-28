#!/usr/bin/env python3
"""Exact window queries for storage logs with two clamps and retention at most one.

Each step is x -> min(cap, max(floor, retention * x + inflow)) with 0 <= retention <= 1,
a floor >= 0 and an optional cap; the inflow is the net inflow and may be negative. Along such
a log the running composites cross at most once, in time order, because every intervening
composite G has slope at most one and so G(y) - y is nonincreasing. The window index of the
concave note therefore runs unchanged on this family. On top of it this module answers
level queries against an additive cap profile and, through the headroom x -> C - x,
reserve queries against a lower profile.
"""

from __future__ import annotations

import csv
import json
import sys
from collections.abc import Iterable, Sequence
from dataclasses import asdict, dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any

_WINDOWS = Path(__file__).resolve().parents[2] / "RiccatiFiltering" / "algorithms"
if str(_WINDOWS) not in sys.path:
    sys.path.append(str(_WINDOWS))

from concave_windows import (  # noqa: E402
    Bound, Boundary, Cut, Rational, WindowIndex, ZERO_CUT, nonnegative,
)


def rational(value: Rational) -> Fraction:
    if not isinstance(value, (int, str, Fraction)):
        raise TypeError("use an integer, rational string, or Fraction")
    return Fraction(value)


@dataclass(frozen=True, slots=True)
class Band:
    """min(cap, max(floor, slope * x + shift)) on [0, oo); `cap` None means no upper clamp.

    Normal form: 0 <= floor <= cap, and a map that is constant on [0, oo) has slope 0 and
    shift, floor and cap all equal to its value.
    """

    slope: Fraction
    shift: Fraction
    floor: Fraction
    cap: Fraction | None

    @classmethod
    def make(cls, slope: Fraction, shift: Fraction, floor: Fraction,
             cap: Fraction | None) -> Band:
        if slope < 0 or floor < 0 or (cap is not None and cap < floor):
            raise ValueError("a band needs slope >= 0 and 0 <= floor <= cap")
        if slope == 0 or (cap is not None and (cap == floor or shift >= cap)):
            value = max(floor, shift)
            value = value if cap is None else min(cap, value)
            return cls(Fraction(0), value, value, value)
        return cls(slope, shift, floor, cap)

    def __call__(self, x: Fraction) -> Fraction:
        value = max(self.floor, self.slope * x + self.shift)
        return value if self.cap is None else min(self.cap, value)

    def knees(self) -> list[Fraction]:
        """The positive inputs at which a clamp starts or stops binding."""
        if self.slope == 0:
            return []
        points = [(self.floor - self.shift) / self.slope]
        if self.cap is not None:
            points.append((self.cap - self.shift) / self.slope)
        return [point for point in points if point > 0]


IDENTITY = Band(Fraction(1), Fraction(0), Fraction(0), None)


def band(retention: Rational, inflow: Rational, floor: Rational = 0,
         cap: Rational | None = None) -> Band:
    """The storage step x -> min(cap, max(floor, retention * x + inflow))."""
    return Band.make(nonnegative(retention), rational(inflow), nonnegative(floor),
                     None if cap is None else rational(cap))


class RetentionFamily:
    """Two-clamp storage steps for the window index of `concave_windows`.

    `max_slope` is the bound on normalized slopes that single crossing needs; None disables
    the test and is used only to exhibit failures.
    """

    name = "retention"
    identity = IDENTITY

    def __init__(self, max_slope: Fraction | None = Fraction(1)):
        self.max_slope = max_slope

    def step(self, record: Any) -> Band:
        """A `Band`, a `reflection_impulses.Stage`, or [retention, inflow, floor, cap]."""
        if isinstance(record, Band):
            return record
        if hasattr(record, "retention"):
            return band(record.retention, record.shift, record.lo, record.hi)
        return band(*record)

    def rescale(self, mapping: Band, before: Fraction, after: Fraction) -> Band:
        scaled = Band.make(mapping.slope * before / after, mapping.shift / after,
                           mapping.floor / after,
                           None if mapping.cap is None else mapping.cap / after)
        if self.max_slope is not None and scaled.slope > self.max_slope:
            raise ValueError("single crossing needs retention * w[t-1] <= w[t] at every step")
        return scaled

    def after(self, later: Band, earlier: Band) -> Band:
        if later.slope == 0:
            return later
        if earlier.slope == 0:
            value = later(earlier.shift)
            return Band(Fraction(0), value, value, value)
        return Band.make(later.slope * earlier.slope, later.slope * earlier.shift + later.shift,
                         later(earlier.floor),
                         later.cap if earlier.cap is None else later(earlier.cap))

    def apply(self, mapping: Band, prior: Fraction) -> Fraction:
        return mapping(prior)

    def dominance_cut(self, earlier: Band, later: Band) -> Cut | None:
        """For x >= 0, later(x) > earlier(x) exactly when x is below this cut.

        The difference is continuous and affine between knees, and by single crossing its
        positive set is an initial segment of [0, oo), so it is empty if the difference is
        not positive at zero.
        """
        def gap(x: Fraction) -> Fraction:
            return later(x) - earlier(x)

        low, low_gap = Fraction(0), gap(Fraction(0))
        if low_gap <= 0:
            return ZERO_CUT
        points = sorted(set(earlier.knees()) | set(later.knees()))
        last = points[-1] if points else Fraction(0)
        tail = gap(last + 1) - gap(last)
        if tail > 0 or tail == 0 and gap(last) > 0:
            return None
        for high in points:
            high_gap = gap(high)
            if high_gap <= 0:
                return Cut(low + low_gap * (high - low) / (low_gap - high_gap))
            low, low_gap = high, high_gap
        return Cut(low - low_gap / tail)

    def at_most(self, mapping: Band, cap: Bound) -> Bound:
        if isinstance(cap, Boundary):
            return cap
        if mapping.cap is not None and mapping.cap <= cap:
            return Boundary.UNBOUNDED
        if mapping.floor > cap or mapping.shift > cap:
            return Boundary.IMPOSSIBLE
        if mapping.slope == 0:
            return Boundary.UNBOUNDED
        return (cap - mapping.shift) / mapping.slope

    def exceeds_at(self, mapping: Band, cap: Fraction, point: Cut) -> bool:
        if point.radicand != 0:
            raise ValueError("storage crossings are rational")
        return mapping(point.base) > cap


def ratio_index(steps: Iterable[Any], profile: Iterable[Rational] | None = None,
                family: RetentionFamily | None = None) -> WindowIndex:
    """The concave note's index against a positive profile, peak of p_t / w_t.

    Single crossing of the normalized composites needs retention * w[t-1] <= w[t].
    """
    return WindowIndex(family or RetentionFamily(), steps, profile)


@dataclass(frozen=True, slots=True)
class LevelReport:
    final_level: Fraction
    peak_excess: Fraction | None
    peak_time: int | None
    first_breach: int | None


class LevelWindows:
    """Window queries against an additive cap profile c_0, ..., c_n.

    A query from level p at time `left` replays p_t for left < t <= right and reports the
    terminal level, the largest excess p_t - c_t with its earliest time, and the first time
    with p_t > c_t + margin. The inverse returns the largest initial level meeting every
    c_t + margin, or a Boundary. Any profile works: the shift x = p - c_t + M with
    M = max c keeps every slope, so only retention <= 1 is needed.
    """

    def __init__(self, steps: Iterable[Any], caps: Iterable[Rational] | None = None,
                 family: RetentionFamily | None = None):
        self.family = family or RetentionFamily()
        bands = [self.family.step(record) for record in steps]
        self.n = len(bands)
        self.caps = ([Fraction(0)] * (self.n + 1) if caps is None else
                     [rational(cap) for cap in caps])
        if len(self.caps) != self.n + 1:
            raise ValueError("caps must contain n+1 values")
        self.offset = max(self.caps)
        shifted = [self._shift(item, self.caps[t - 1], self.caps[t])
                   for t, item in enumerate(bands, start=1)]
        self.index = WindowIndex(self.family, shifted)

    def _shift(self, item: Band, before: Fraction, after: Fraction) -> Band:
        lift = self.offset - after
        return Band.make(item.slope, item.slope * (before - self.offset) + item.shift + lift,
                         item.floor + lift, None if item.cap is None else item.cap + lift)

    def analyze(self, left: int, right: int, initial: Rational,
                margin: Rational | None = None) -> LevelReport:
        prior = nonnegative(initial) - self.caps[left] + self.offset
        level = None if margin is None else rational(margin) + self.offset
        if level is not None and level < 0:
            # Every level is at least zero, so every time breaches.
            report = self.index.analyze(left, right, prior)
            breach = left + 1 if left < right else None
        else:
            report = self.index.analyze(left, right, prior, level)
            breach = report.first_excess
        peak = None if report.peak_ratio is None else report.peak_ratio - self.offset
        return LevelReport(report.final_value - self.offset + self.caps[right], peak,
                           report.peak_time, breach)

    def safe_initial(self, left: int, right: int, margin: Rational = 0) -> Bound:
        """Largest initial level with p_t <= c_t + margin throughout, or a Boundary."""
        if not 0 <= left <= right <= self.n:
            raise IndexError("expected 0 <= left <= right <= number of steps")
        if left == right:
            return Boundary.UNBOUNDED
        level = rational(margin) + self.offset
        if level < 0:
            return Boundary.IMPOSSIBLE
        bound = self.index.safe_initial(left, right, level)
        if isinstance(bound, Boundary):
            return bound
        initial = bound - self.offset + self.caps[left]
        return initial if initial >= 0 else Boundary.IMPOSSIBLE


@dataclass(frozen=True, slots=True)
class ReserveReport:
    final_level: Fraction
    worst_shortfall: Fraction | None
    shortfall_time: int | None
    first_breach: int | None


class ReserveWindows:
    """Window queries against a lower reserve profile r_0, ..., r_n, below a capacity C.

    The headroom z = C - p turns each step into C - f(C - z), a band with the same retention,
    floor C - cap and cap C - floor, and the reserve r_t into the cap C - r_t. Every step
    needs a finite cap at most C. The report gives the terminal level, the largest shortfall
    r_t - p_t with its earliest time, and the first time with p_t < r_t - margin. The inverse
    returns the least initial level in [0, C] meeting every r_t - margin.
    """

    def __init__(self, steps: Iterable[Any], capacity: Rational,
                 reserves: Iterable[Rational] | None = None,
                 family: RetentionFamily | None = None):
        family = family or RetentionFamily()
        self.capacity = nonnegative(capacity)
        bands = [family.step(record) for record in steps]
        if any(item.cap is None or item.cap > self.capacity for item in bands):
            raise ValueError("reserve queries need every cap finite and at most the capacity")
        reserves = ([Fraction(0)] * (len(bands) + 1) if reserves is None else
                    [rational(value) for value in reserves])
        headroom = [self._conjugate(item) for item in bands]
        self.levels = LevelWindows(headroom, [self.capacity - value for value in reserves],
                                   family)

    def _conjugate(self, item: Band) -> Band:
        c = self.capacity
        assert item.cap is not None
        return Band.make(item.slope, c * (1 - item.slope) - item.shift, c - item.cap,
                         c - item.floor)

    def analyze(self, left: int, right: int, initial: Rational,
                margin: Rational | None = None) -> ReserveReport:
        level = nonnegative(initial)
        if level > self.capacity:
            raise ValueError("the initial level exceeds the capacity")
        report = self.levels.analyze(left, right, self.capacity - level, margin)
        return ReserveReport(self.capacity - report.final_level, report.peak_excess,
                             report.peak_time, report.first_breach)

    def lowest_safe_initial(self, left: int, right: int,
                            margin: Rational = 0) -> Fraction | Boundary:
        """Least initial level with p_t >= r_t - margin throughout, or IMPOSSIBLE."""
        headroom = self.levels.safe_initial(left, right, margin)
        if headroom is Boundary.IMPOSSIBLE:
            return headroom
        if headroom is Boundary.UNBOUNDED:
            return Fraction(0)
        return max(Fraction(0), self.capacity - headroom)


# Metered example -----------------------------------------------------------------------------

METER = Path(__file__).resolve().with_name("opsd_residential3_may2017.csv")


def metered_steps(capacity: Rational = 4, retention: Rational = 1,
                  path: Path = METER) -> list[Band]:
    """Hourly steps of an ideal store fed by measured PV and drained by inferred load."""
    with path.open(newline="", encoding="utf-8") as source:
        rows = list(csv.DictReader(source))
    return [band(retention, Fraction(row["pv_kwh"]) - Fraction(row["load_kwh"]), 0, capacity)
            for row in rows]


def demo() -> dict[str, list[dict[str, Any]]]:
    """An ideal 8 kWh store on the metered trace: an overnight 1 kWh reserve from 18:00 to
    06:00 starting at 4 kWh, and 2 kWh of headroom (level at most 6) at 10:00 to 15:00 for
    windows from 06:00 to 16:00 starting at 2 kWh. Times count hours from May 1, 00:00 UTC.
    """
    capacity = Fraction(8)
    steps = metered_steps(capacity)
    reserve = ReserveWindows(steps, capacity, [Fraction(1)] * (len(steps) + 1))
    caps = [capacity] * (len(steps) + 1)
    for day in range(4):
        for hour in range(10, 16):
            caps[24 * day + hour] = capacity - 2
    level = LevelWindows(steps, caps)
    out: dict[str, list[dict[str, Any]]] = {"reserve": [], "headroom": []}
    for day in range(3):
        left, right = 24 * day + 18, 24 * day + 30
        out["reserve"].append({"left": left, "right": right, "initial": "4",
                               **asdict(reserve.analyze(left, right, 4, 0)),
                               "lowest_safe_initial": reserve.lowest_safe_initial(left, right)})
    for day in range(4):
        left, right = 24 * day + 6, 24 * day + 16
        out["headroom"].append({"left": left, "right": right, "initial": "2",
                                **asdict(level.analyze(left, right, 2, 0)),
                                "safe_initial": level.safe_initial(left, right)})
    return out


def encode(value: Any) -> str:
    return value.value if isinstance(value, Boundary) else str(value)


def run(request: dict[str, Any]) -> list[dict[str, Any]]:
    kind = request.get("kind", "level")
    steps: Sequence[Any] = request["steps"]
    results = []
    if kind == "level":
        windows = LevelWindows(steps, request.get("caps"))
        for query in request["queries"]:
            result = asdict(windows.analyze(**query))
            result["safe_initial"] = windows.safe_initial(query["left"], query["right"],
                                                          query.get("margin") or 0)
            results.append(result)
    elif kind == "reserve":
        windows = ReserveWindows(steps, request["capacity"], request.get("reserves"))
        for query in request["queries"]:
            result = asdict(windows.analyze(**query))
            result["lowest_safe_initial"] = windows.lowest_safe_initial(
                query["left"], query["right"], query.get("margin") or 0)
            results.append(result)
    else:
        raise ValueError("kind is 'level' or 'reserve'")
    return results


def main() -> None:
    if len(sys.argv) > 2 or sys.argv[1:] == ["--help"]:
        print("usage: python3 storage_windows.py [request.json | -]")
        return
    if len(sys.argv) == 1:
        for name, results in demo().items():
            print(f"# {name}")
            for result in results:
                print(json.dumps(result, default=encode))
        return
    request = (json.load(sys.stdin) if sys.argv[1] == "-" else
               json.loads(Path(sys.argv[1]).read_text()))
    for result in run(request):
        print(json.dumps(result, default=encode))


if __name__ == "__main__":
    main()
