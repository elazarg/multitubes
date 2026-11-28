#!/usr/bin/env python3
"""Exact window diagnostics for logs of concave nondecreasing maps.

Two families are implemented: nonnegative Mobius maps (including stocked
Beverton-Holt steps) and upper-clamped affine maps min(c, a*x + b).
"""

from __future__ import annotations

import json
import sys
from collections.abc import Iterable, Iterator, Sequence
from dataclasses import asdict, dataclass
from enum import Enum
from fractions import Fraction
from math import lcm
from pathlib import Path
from typing import Any, Protocol


Rational = int | str | Fraction


def nonnegative(value: Rational) -> Fraction:
    if not isinstance(value, (int, str, Fraction)):
        raise TypeError("use an integer, rational string, or Fraction")
    value = Fraction(value)
    if value < 0:
        raise ValueError("expected a nonnegative rational")
    return value


def positive(value: Rational) -> Fraction:
    value = nonnegative(value)
    if value == 0:
        raise ValueError("expected a positive rational")
    return value


def compare(first: int | Fraction, second: int | Fraction) -> int:
    return (first > second) - (first < second)


@dataclass(frozen=True, slots=True)
class Cut:
    """The real number base + sqrt(radicand), with rational components."""

    base: Fraction
    radicand: Fraction = Fraction(0)

    def compare(self, other: Cut) -> int:
        offset = self.base - other.base
        if offset < 0:
            return -other.compare(self)
        if offset == 0:
            return compare(self.radicand, other.radicand)
        # Compare offset + sqrt(self.radicand) with sqrt(other.radicand).
        residual = offset * offset + self.radicand - other.radicand
        if residual >= 0:
            return 1 if residual or self.radicand else 0
        return compare(4 * offset * offset * self.radicand, residual * residual)


ZERO_CUT = Cut(Fraction(0))


class Boundary(Enum):
    IMPOSSIBLE = "impossible"
    UNBOUNDED = "unbounded"


Bound = Fraction | Boundary


class Family(Protocol):
    """A composition-closed family of concave nondecreasing self-maps of [0, oo)."""

    name: str
    identity: Any

    def step(self, record: Sequence[Any]) -> Any: ...

    def rescale(self, mapping: Any, before: Fraction, after: Fraction) -> Any: ...

    def after(self, later: Any, earlier: Any) -> Any: ...

    def apply(self, mapping: Any, prior: Fraction) -> Fraction: ...

    def dominance_cut(self, earlier: Any, later: Any) -> Cut | None: ...

    def at_most(self, mapping: Any, cap: Bound) -> Bound: ...

    def exceeds_at(self, mapping: Any, cap: Fraction, point: Cut) -> bool: ...


# Nonnegative Mobius maps -------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class Mobius:
    """(a*x + b)/(c*x + d), with nonnegative integer coefficients and d > 0."""

    a: int
    b: int
    c: int
    d: int

    @classmethod
    def from_rationals(cls, a: Fraction, b: Fraction, c: Fraction, d: Fraction) -> Mobius:
        if a == c == 0:
            constant = b / d
            return cls(0, constant.numerator, 0, constant.denominator)
        coefficients = (a, b, c, d)
        denominator = lcm(*(value.denominator for value in coefficients))
        return cls(*(value.numerator * (denominator // value.denominator)
                     for value in coefficients))


class MobiusFamily:
    """Steps given as [a, b, c, d] or, for kind 'beverton-holt', as [R, M or null, q]."""

    identity = Mobius(1, 0, 0, 1)

    def __init__(self, kind: str = "mobius"):
        if kind not in ("mobius", "beverton-holt"):
            raise ValueError(f"unknown Mobius step kind {kind!r}")
        self.name = kind

    def step(self, record: Sequence[Any]) -> Mobius:
        if self.name == "beverton-holt":
            growth, capacity, stocking = record
            growth, stocking = nonnegative(growth), nonnegative(stocking)
            if capacity is None:
                return Mobius.from_rationals(growth, stocking, Fraction(0), Fraction(1))
            capacity = positive(capacity)
            return Mobius.from_rationals(growth + stocking / capacity, stocking,
                                         1 / capacity, Fraction(1))
        a, b, c, d = (nonnegative(value) for value in record)
        if d == 0 or a * d < b * c:
            raise ValueError("a Mobius step needs d > 0 and a*d - b*c >= 0")
        return Mobius.from_rationals(a, b, c, d)

    def rescale(self, mapping: Mobius, before: Fraction, after: Fraction) -> Mobius:
        a, b, c, d = (Fraction(value) for value in
                      (mapping.a, mapping.b, mapping.c, mapping.d))
        return Mobius.from_rationals(a * before, b, c * before * after, d * after)

    def after(self, later: Mobius, earlier: Mobius) -> Mobius:
        if later.a == later.c == 0:
            return later
        if earlier.a == earlier.c == 0:
            constant = self.apply(later, Fraction(earlier.b, earlier.d))
            return Mobius(0, constant.numerator, 0, constant.denominator)
        return Mobius(later.a * earlier.a + later.b * earlier.c,
                      later.a * earlier.b + later.b * earlier.d,
                      later.c * earlier.a + later.d * earlier.c,
                      later.c * earlier.b + later.d * earlier.d)

    def apply(self, mapping: Mobius, prior: Fraction) -> Fraction:
        numerator, denominator = prior.as_integer_ratio()
        return Fraction(mapping.a * numerator + mapping.b * denominator,
                        mapping.c * numerator + mapping.d * denominator)

    def dominance_cut(self, earlier: Mobius, later: Mobius) -> Cut | None:
        """For positive x, later(x) > earlier(x) exactly when x is below this cut."""
        constant = later.b * earlier.d - earlier.b * later.d
        linear = (later.a * earlier.d + later.b * earlier.c
                  - earlier.a * later.d - earlier.b * later.c)
        quadratic = later.a * earlier.c - earlier.a * later.c
        near_zero = constant or linear or quadratic
        if near_zero <= 0:
            return ZERO_CUT
        at_infinity = quadratic or linear or constant
        if at_infinity > 0:
            return None  # Every positive x.
        if quadratic == 0:
            return Cut(Fraction(-constant, linear))
        discriminant = linear * linear - 4 * quadratic * constant
        return Cut(Fraction(-linear, 2 * quadratic),
                   Fraction(discriminant, 4 * quadratic * quadratic))

    def at_most(self, mapping: Mobius, cap: Bound) -> Bound:
        if isinstance(cap, Boundary):
            return cap
        allowance = cap * mapping.d - mapping.b
        if allowance < 0:
            return Boundary.IMPOSSIBLE
        slope = mapping.a - cap * mapping.c
        if slope <= 0:
            return Boundary.UNBOUNDED
        return allowance / slope

    def exceeds_at(self, mapping: Mobius, cap: Fraction, point: Cut) -> bool:
        coefficient = mapping.a - cap * mapping.c
        allowance = cap * mapping.d - mapping.b
        if coefficient == 0:
            return allowance < 0
        order = point.compare(Cut(allowance / coefficient))
        return order * coefficient > 0


# Upper-clamped affine maps -----------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class Clamp:
    """min(cap, slope*x + shift) on [0, oo); cap None means no clamp.

    Normal form: a zero slope has no cap, and a finite cap exceeds the shift.
    """

    cap: Fraction | None
    slope: Fraction
    shift: Fraction

    @classmethod
    def make(cls, cap: Fraction | None, slope: Fraction, shift: Fraction) -> Clamp:
        if cap is not None and shift >= cap:
            return cls(None, Fraction(0), cap)
        if slope == 0:
            return cls(None, Fraction(0), shift)
        return cls(cap, slope, shift)

    def knee(self) -> Fraction | None:
        """The positive input at which the clamp starts to bind, if any."""
        if self.cap is None:
            return None
        return (self.cap - self.shift) / self.slope


class StorageFamily:
    """Steps [retention, inflow, capacity or null]: x -> min(capacity, retention*x + inflow)."""

    name = "storage"
    identity = Clamp(None, Fraction(1), Fraction(0))

    def step(self, record: Sequence[Any]) -> Clamp:
        retention, inflow, capacity = record
        cap = None if capacity is None else nonnegative(capacity)
        return Clamp.make(cap, nonnegative(retention), nonnegative(inflow))

    def rescale(self, mapping: Clamp, before: Fraction, after: Fraction) -> Clamp:
        cap = None if mapping.cap is None else mapping.cap / after
        return Clamp.make(cap, mapping.slope * before / after, mapping.shift / after)

    def after(self, later: Clamp, earlier: Clamp) -> Clamp:
        if later.slope == 0:
            return later
        caps = [cap for cap in (later.cap, None if earlier.cap is None else
                                later.slope * earlier.cap + later.shift) if cap is not None]
        return Clamp.make(min(caps) if caps else None, later.slope * earlier.slope,
                          later.slope * earlier.shift + later.shift)

    def apply(self, mapping: Clamp, prior: Fraction) -> Fraction:
        value = mapping.slope * prior + mapping.shift
        return value if mapping.cap is None else min(mapping.cap, value)

    @staticmethod
    def _piece(mapping: Clamp, low: Fraction, high: Fraction | None) -> tuple[Fraction, Fraction]:
        """Slope and intercept of the mapping on [low, high], which contains no knee inside."""
        probe = low + 1 if high is None else (low + high) / 2
        if mapping.cap is not None and mapping.slope * probe + mapping.shift > mapping.cap:
            return Fraction(0), mapping.cap
        return mapping.slope, mapping.shift

    def dominance_cut(self, earlier: Clamp, later: Clamp) -> Cut | None:
        knees = sorted({knee for knee in (earlier.knee(), later.knee())
                        if knee is not None and knee > 0})
        points = [Fraction(0), *knees]
        segments = [(low, high) for low, high in zip(points, points[1:])]
        segments.append((points[-1], None))

        def difference(low: Fraction, high: Fraction | None) -> tuple[Fraction, Fraction]:
            (s2, b2), (s1, b1) = self._piece(later, low, high), self._piece(earlier, low, high)
            return s2 - s1, b2 - b1

        slope, intercept = difference(*segments[-1])
        if slope > 0 or slope == 0 and intercept > 0:
            return None
        slope, intercept = difference(*segments[0])
        if not (intercept > 0 or intercept == 0 and slope > 0):
            return ZERO_CUT
        for low, high in segments:
            slope, intercept = difference(low, high)
            if high is None or slope * high + intercept <= 0:
                return Cut(-intercept / slope)
        raise AssertionError("unreachable: the last segment is open")

    def at_most(self, mapping: Clamp, cap: Bound) -> Bound:
        if isinstance(cap, Boundary):
            return cap
        if mapping.cap is not None and mapping.cap <= cap:
            return Boundary.UNBOUNDED
        if mapping.shift > cap:
            return Boundary.IMPOSSIBLE
        if mapping.slope == 0:
            return Boundary.UNBOUNDED
        return (cap - mapping.shift) / mapping.slope

    def exceeds_at(self, mapping: Clamp, cap: Fraction, point: Cut) -> bool:
        if point.radicand != 0:
            raise ValueError("storage crossings are rational")
        return self.apply(mapping, point.base) > cap


FAMILIES = {
    "mobius": lambda: MobiusFamily("mobius"),
    "beverton-holt": lambda: MobiusFamily("beverton-holt"),
    "storage": StorageFamily,
}


# The generic window index ------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class Piece:
    time: int
    mapping: Any
    cut: Cut | None  # The highest-prior piece has no finite cut.


@dataclass(slots=True)
class Envelope:
    family: Family
    pieces: list[Piece]
    zero_peak: Fraction
    zero_time: int

    def peak(self, prior: Fraction) -> tuple[Fraction, int]:
        if prior == 0:
            return self.zero_peak, self.zero_time
        low, high = 1, len(self.pieces)
        point = Cut(prior)
        while low < high:
            middle = (low + high) // 2
            cut = self.pieces[middle].cut
            assert cut is not None
            if point.compare(cut) < 0:
                low = middle + 1
            else:
                high = middle
        piece = self.pieces[low - 1]
        return self.family.apply(piece.mapping, prior), piece.time

    def safe_initial(self, cap: Fraction) -> Bound:
        family = self.family
        if self.zero_peak > cap:
            return Boundary.IMPOSSIBLE
        if family.at_most(self.pieces[0].mapping, cap) is Boundary.UNBOUNDED:
            return Boundary.UNBOUNDED
        low, high = 1, len(self.pieces)
        while low < high:
            middle = (low + high) // 2
            piece = self.pieces[middle]
            assert piece.cut is not None
            if family.exceeds_at(piece.mapping, cap, piece.cut):
                low = middle + 1
            else:
                high = middle
        return family.at_most(self.pieces[low - 1].mapping, cap)


def summarize(family: Family, maps: list[Any], left: int, right: int) -> tuple[Any, Envelope]:
    prefix = family.identity
    pieces: list[Piece] = []
    zero_peak, zero_time = Fraction(-1), left
    for time in range(left + 1, right + 1):
        prefix = family.after(maps[time - 1], prefix)
        at_zero = family.apply(prefix, Fraction(0))
        if at_zero > zero_peak:
            zero_peak, zero_time = at_zero, time

        cut = None
        while pieces:
            cut = family.dominance_cut(pieces[-1].mapping, prefix)
            if cut == ZERO_CUT:
                break
            previous = pieces[-1].cut
            if cut is not None and (previous is None or cut.compare(previous) < 0):
                break
            pieces.pop()
        if cut != ZERO_CUT:
            pieces.append(Piece(time, prefix, cut))
    return prefix, Envelope(family, pieces, zero_peak, zero_time)


@dataclass(slots=True)
class Node:
    left: int
    right: int
    end_map: Any
    envelope: Envelope
    children: tuple[Node, Node] | tuple[()]

    @classmethod
    def build(cls, family: Family, maps: list[Any], left: int, right: int) -> Node:
        end_map, envelope = summarize(family, maps, left, right)
        children: tuple[Node, Node] | tuple[()] = ()
        if left + 1 < right:
            middle = (left + right) // 2
            children = (cls.build(family, maps, left, middle),
                        cls.build(family, maps, middle, right))
        return cls(left, right, end_map, envelope, children)

    def cover(self, left: int, right: int) -> Iterator[Node]:
        if right <= self.left or self.right <= left:
            return
        if left <= self.left and self.right <= right:
            yield self
            return
        for child in self.children:
            yield from child.cover(left, right)

    def first_excess(self, prior: Fraction, cap: Fraction) -> int:
        """The caller has established a strict violation somewhere in this node."""
        if not self.children:
            return self.right
        first, second = self.children
        if first.envelope.peak(prior)[0] > cap:
            return first.first_excess(prior, cap)
        return second.first_excess(first.envelope.family.apply(first.end_map, prior), cap)


@dataclass(frozen=True, slots=True)
class Report:
    final_value: Fraction
    peak_ratio: Fraction | None
    peak_time: int | None
    first_excess: int | None


class WindowIndex:
    """Index a log of steps of one family against a positive profile w_0, ..., w_n."""

    def __init__(self, family: Family, steps: Iterable[Sequence[Any]],
                 profile: Iterable[Rational] | None = None):
        self.family = family
        steps = list(steps)
        self.n = len(steps)
        self.profile = ([Fraction(1)] * (self.n + 1) if profile is None else
                        [nonnegative(weight) for weight in profile])
        if len(self.profile) != self.n + 1 or not all(self.profile):
            raise ValueError("profile must contain n+1 positive values")
        maps = [family.rescale(family.step(record), self.profile[time - 1], self.profile[time])
                for time, record in enumerate(steps, start=1)]
        self.root = Node.build(family, maps, 0, self.n) if maps else None

    def _cover(self, left: int, right: int) -> list[Node]:
        if not 0 <= left <= right <= self.n:
            raise IndexError("expected 0 <= left <= right <= number of steps")
        if self.root is None or left == right:
            return []
        return list(self.root.cover(left, right))

    def analyze(self, left: int, right: int, initial: Rational,
                cap: Rational | None = None) -> Report:
        """Start from the initial value at time left and inspect left+1, ..., right."""
        blocks = self._cover(left, right)
        multiplier = nonnegative(cap) if cap is not None else None
        prior = nonnegative(initial) / self.profile[left]
        peak_ratio, peak_time, first_excess = None, None, None
        for block in blocks:
            block_peak, block_time = block.envelope.peak(prior)
            if peak_ratio is None or block_peak > peak_ratio:
                peak_ratio, peak_time = block_peak, block_time
            if multiplier is not None and first_excess is None and block_peak > multiplier:
                first_excess = block.first_excess(prior, multiplier)
            prior = self.family.apply(block.end_map, prior)
        return Report(prior * self.profile[right], peak_ratio, peak_time, first_excess)

    def safe_initial(self, left: int, right: int, cap: Rational) -> Bound:
        """Largest initial value meeting every inclusive profile cap, or a Boundary."""
        blocks = self._cover(left, right)
        multiplier = nonnegative(cap)
        bound: Bound = Boundary.UNBOUNDED
        for block in reversed(blocks):
            through_end = self.family.at_most(block.end_map, bound)
            within = block.envelope.safe_initial(multiplier)
            if Boundary.IMPOSSIBLE in (through_end, within):
                return Boundary.IMPOSSIBLE
            finite = [value for value in (through_end, within) if isinstance(value, Fraction)]
            bound = min(finite) if finite else Boundary.UNBOUNDED
        return bound * self.profile[left] if isinstance(bound, Fraction) else bound


# Command line ------------------------------------------------------------------------------


DEMOS = {
    "beverton-holt": {
        "family": "beverton-holt",
        "steps": [["3/2", 30, 4], [2, 30, 0], [2, 30, 0], ["5/4", 24, 0], ["6/5", 24, 3],
                  ["6/5", 24, 0], ["3/2", 24, 0], [2, 30, 0], ["9/4", 32, 0], [2, 28, 2],
                  [2, 30, 0], ["3/2", 30, 0]],
        "profile": [30, 30, 30, 30, 22, 22, 22, 22, 30, 30, 30, 30, 30],
        "queries": [{"left": 0, "right": 12, "initial": 40, "cap": 1},
                    {"left": 0, "right": 12, "initial": 50, "cap": 1},
                    {"left": 8, "right": 12, "initial": 40, "cap": 1},
                    {"left": 0, "right": 12, "initial": 8, "cap": "3/4"}],
    },
    "storage": {
        "family": "storage",
        "steps": [["9/10", 2, 20], ["9/10", 4, 20], ["9/10", 5, 20], ["19/20", 0, 20],
                  ["4/5", 0, 12], ["9/10", 1, 12], ["9/10", 2, 12], ["19/20", 3, 20]],
        "profile": [16, 16, 16, 16, 16, 11, 11, 11, 16],
        "queries": [{"left": 0, "right": 8, "initial": 4, "cap": 1},
                    {"left": 0, "right": 8, "initial": 10, "cap": 1},
                    {"left": 4, "right": 8, "initial": 15, "cap": 1},
                    {"left": 4, "right": 8, "initial": 15, "cap": "12/11"}],
    },
}


def run(request: dict[str, Any]) -> list[dict[str, Any]]:
    family = FAMILIES[request.get("family", "mobius")]()
    index = WindowIndex(family, request["steps"], request.get("profile"))
    results = []
    for query in request["queries"]:
        result: dict[str, Any] = asdict(index.analyze(**query))
        if query.get("cap") is not None:
            result["safe_initial"] = index.safe_initial(query["left"], query["right"],
                                                        query["cap"])
        results.append(result)
    return results


def encode(value: Any) -> str:
    return value.value if isinstance(value, Boundary) else str(value)


def main() -> None:
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    if len(sys.argv) > 2 or sys.argv[1:] == ["--help"]:
        print("usage: python3 concave_windows.py [request.json | -]")
        return
    if len(sys.argv) == 1:
        for name, request in DEMOS.items():
            print(f"# {name}")
            for result in run(request):
                print(json.dumps(result, default=encode))
        return
    request = (json.load(sys.stdin) if sys.argv[1] == "-" else
               json.loads(Path(sys.argv[1]).read_text()))
    for result in run(request):
        print(json.dumps(result, default=encode))


if __name__ == "__main__":
    main()
