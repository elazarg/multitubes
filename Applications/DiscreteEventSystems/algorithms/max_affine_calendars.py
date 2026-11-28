"""Exact finite-horizon deadline stress for max-affine labels under shared calendars.

Every dependency carries a max-affine label x -> max_i(slope_i * x + shift_i) with
nonnegative slopes, optionally followed by a cap x -> min(cap, x), and a second label
used when its group is selected. Event dates merge by maximum. The arc order, calendar
scopes and frontier come from `delay_calendars`; only the label algebra changes.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
import json
from pathlib import Path

from delay_calendars import (
    Deadline, Outcome, Rational, _compile, _fraction, _Label, _Link, _Scan,
)


@dataclass(frozen=True, slots=True)
class MaxAffine:
    """The map x -> min(cap, max_i(slope_i * x + shift_i)); no cap when `cap` is None.

    Pieces are (slope, shift) pairs with nonnegative slopes. A slope-zero piece is a floor.
    The label acts on reached dates only; an unreached date stays unreached.
    """

    pieces: tuple[tuple[Fraction, Fraction], ...]
    cap: Fraction | None = None

    def __post_init__(self) -> None:
        object.__setattr__(self, "pieces", tuple(self.pieces))
        if not self.pieces:
            raise ValueError("A max-affine label needs at least one piece.")
        if any(slope < 0 for slope, _ in self.pieces):
            raise ValueError("Max-affine slopes must be nonnegative.")

    def __call__(self, x: Fraction) -> Fraction:
        value = max(slope * x + shift for slope, shift in self.pieces)
        return value if self.cap is None else min(self.cap, value)


def label(slope: Rational | str = 1, shift: Rational | str = 0,
          floor: Rational | str | None = None, cap: Rational | str | None = None) -> MaxAffine:
    """The label x -> min(cap, max(floor, shift + slope * x)), omitting absent clamps."""
    pieces = [(_fraction(slope), _fraction(shift))]
    if floor is not None:
        pieces.append((Fraction(0), _fraction(floor)))
    return MaxAffine(tuple(pieces), None if cap is None else _fraction(cap))


@dataclass(frozen=True, slots=True)
class Dependency:
    """A dependency occurrence; `delayed` replaces `label` when `group` is selected."""

    tail: int
    head: int
    label: MaxAffine
    group: str | None = None
    delayed: MaxAffine | None = None


@dataclass(frozen=True, slots=True)
class LabelProblem:
    initial: tuple[Rational | None, ...]
    layers: tuple[tuple[Dependency, ...], ...]
    deadlines: tuple[Deadline, ...]


@dataclass(frozen=True, slots=True)
class LabelReport:
    best_by_budget: tuple[Outcome | None, ...]
    avoided: dict[str, Outcome | None]
    required: dict[str, Outcome | None]
    calendar_width: int
    event_width: int
    envelope_size: int
    method: str


@dataclass(frozen=True, slots=True)
class _Arc:
    tail: int
    head: int
    off: MaxAffine
    on: MaxAffine
    group: str | None
    kind: str
    layer: int
    index: int

    def apply(self, selected: bool, x: Fraction) -> Fraction:
        return (self.on if selected else self.off)(x)


def _arcs(problem: LabelProblem, cluster: bool) -> tuple[list[_Arc], int, int]:
    width = len(problem.initial)
    horizon = len(problem.layers)
    if not width:
        raise ValueError("Supply at least one event.")
    source = width * (horizon + 1)
    sink = source + 1
    arcs = []
    for vertex, value in enumerate(problem.initial):
        if value is not None:
            release = MaxAffine(((Fraction(0), _fraction(value)),))
            arcs.append(_Arc(source, vertex, release, release, None, "release", 0, vertex))
    observations: list[list[_Arc]] = [[] for _ in range(horizon + 1)]
    for index, deadline in enumerate(problem.deadlines):
        if not (0 <= deadline.layer <= horizon and 0 <= deadline.vertex < width):
            raise ValueError("Deadline outside the timing layers.")
        check = MaxAffine(((Fraction(1), -_fraction(deadline.due)),))
        observations[deadline.layer].append(_Arc(
            width * deadline.layer + deadline.vertex, sink, check, check, None,
            "deadline", deadline.layer, index,
        ))
    arcs.extend(observations[0])
    for layer, dependencies in enumerate(problem.layers, 1):
        buckets: dict[str | int | None, list[_Arc]] = {}
        for index, dep in enumerate(dependencies):
            if not (0 <= dep.tail < width and 0 <= dep.head < width):
                raise ValueError("Dependency endpoint outside the event set.")
            if dep.group is not None and not isinstance(dep.group, str):
                raise ValueError("Group names must be strings.")
            if dep.group is None and dep.delayed is not None:
                raise ValueError("A delayed label requires a named group.")
            on = dep.label if dep.delayed is None else dep.delayed
            arc = _Arc(width * (layer - 1) + dep.tail, width * layer + dep.head,
                       dep.label, on, dep.group, "dependency", layer, index)
            buckets.setdefault(dep.group if cluster else index, []).append(arc)
        for bucket in buckets.values():
            arcs.extend(bucket)
        arcs.extend(observations[layer])
    return arcs, source, sink


Table = dict[tuple[int, int], _Label]
Frontier = dict[int, Table]


def _put(table: Table, key: tuple[int, int], value: Fraction, trace: _Link | None) -> None:
    current = table.get(key)
    if current is None or value > current.score:
        table[key] = _Label(value, trace)


def _forward(scans: list[_Scan], source: int, sink: int, budget: int,
             force: tuple[str, bool] | None = None,
             snapshots: dict[str, Frontier] | None = None) -> Table:
    """Frontier labels hold the largest current date, not a path weight.

    With `force`, the opening of that group keeps only the off or only the on branch.
    """
    frontier: Frontier = {source: {(0, 0): _Label(Fraction(0))}}
    for scan in scans:
        arc = scan.arc
        if scan.open_bit:
            group = arc.group
            assert group is not None
            before = frontier
            if snapshots is not None:
                snapshots[group] = before
            keep_off = force is None or force[0] != group or not force[1]
            keep_on = force is None or force[0] != group or force[1]
            frontier = {vertex: (labels.copy() if keep_off else {})
                        for vertex, labels in before.items()}
            if keep_on:
                for vertex, labels in before.items():
                    for (mask, used), lab in labels.items():
                        if used < budget:
                            _put(frontier[vertex], (mask | scan.open_bit, used + 1),
                                 lab.score, _Link(group, lab.trace))
        if scan.keep_head and arc.tail in frontier:
            labels = frontier.setdefault(arc.head, {})
            for (mask, used), lab in frontier[arc.tail].items():
                value = arc.apply(bool(mask & scan.group_bit), lab.score)
                _put(labels, (mask, used), value, _Link(arc, lab.trace))
        if scan.last_out_of_tail:
            frontier.pop(arc.tail, None)
        if scan.close_bit:
            merged: Frontier = {}
            for vertex, labels in frontier.items():
                target = merged.setdefault(vertex, {})
                for (mask, used), lab in labels.items():
                    _put(target, (mask & ~scan.close_bit, used), lab.score, lab.trace)
            frontier = merged
    return frontier.get(sink, {})


def _best(exact: Table, cap: int) -> Outcome | None:
    best: _Label | None = None
    for used in range(cap + 1):
        lab = exact.get((0, used))
        if lab is not None and (best is None or lab.score > best.score):
            best = lab
    return None if best is None else Outcome(best.score, best.trace)


# A suffix summary is an upper envelope of lines (slope, shift, trace): a convex,
# nondecreasing piecewise-affine map from the date at a cut to the best final excess.
Line = tuple[Fraction, Fraction, _Link | None]
Envelope = tuple[Line, ...]


def _envelope(lines: list[Line]) -> Envelope:
    """Upper envelope over the whole line; keeps the pointwise maximum exactly."""
    lines.sort(key=lambda line: (line[0], line[1]))
    distinct: list[Line] = []
    for line in lines:
        if distinct and distinct[-1][0] == line[0]:
            distinct[-1] = line
        else:
            distinct.append(line)
    hull: list[Line] = []
    for s3, b3, t3 in distinct:
        while len(hull) >= 2:
            (s1, b1, _), (s2, b2, _) = hull[-2], hull[-1]
            if (b2 - b1) * (s3 - s1) <= (s2 - s1) * (b3 - b1):
                hull.pop()
            else:
                break
        hull.append((s3, b3, t3))
    return tuple(hull)


def _merge(table: dict[tuple[int, int], Envelope], key: tuple[int, int],
           lines: list[Line]) -> int:
    table[key] = _envelope([*table.get(key, ()), *lines])
    return len(table[key])


def _evaluate(env: Envelope, x: Fraction) -> tuple[Fraction, _Link | None]:
    return max(((slope * x + shift, trace) for slope, shift, trace in env),
               key=lambda pair: pair[0])


def _backward(scans: list[_Scan], sink: int, budget: int,
              snapshots: dict[str, Frontier]):
    suffix: dict[int, dict[tuple[int, int], Envelope]] = {
        sink: {(0, used): ((Fraction(1), Fraction(0), None),) for used in range(budget + 1)}
    }
    avoided: dict[str, Outcome | None] = {}
    required: dict[str, Outcome | None] = {}
    size = 1
    for scan in reversed(scans):
        arc = scan.arc
        if scan.close_bit:
            suffix = {
                vertex: {(mask | bit, used): env for (mask, used), env in table.items()
                         for bit in (0, scan.close_bit)}
                for vertex, table in suffix.items()
            }
        if scan.keep_tail and arc.head in suffix:
            target = suffix.setdefault(arc.tail, {})
            for (mask, used), env in suffix[arc.head].items():
                pieces = (arc.on if mask & scan.group_bit else arc.off).pieces
                lines = [(c * a, c * b + d, _Link(arc, trace))
                         for a, b in pieces for c, d, trace in env]
                size = max(size, _merge(target, (mask, used), lines))
        if scan.first_into_head:
            suffix.pop(arc.head, None)
        if scan.open_bit:
            group = arc.group
            assert group is not None
            prefix = snapshots.pop(group)
            next_suffix: dict[int, dict[tuple[int, int], Envelope]] = {}
            conditioned: list[Outcome | None] = [None, None]
            for vertex, table in suffix.items():
                target = next_suffix.setdefault(vertex, {})
                starts = prefix.get(vertex, {})
                for (mask, used), env in table.items():
                    selected = bool(mask & scan.open_bit)
                    if used < selected:
                        continue
                    key = (mask & ~scan.open_bit, used - selected)
                    lines = [(s, b, _Link(group, t)) if selected else (s, b, t)
                             for s, b, t in env]
                    size = max(size, _merge(target, key, lines))
                    before = starts.get(key)
                    if before is not None:
                        score, trace = _evaluate(env, before.score)
                        current = conditioned[selected]
                        if current is None or score > current.excess:
                            conditioned[selected] = Outcome(
                                score, before.trace, trace, group if selected else None)
            avoided[group], required[group] = conditioned
            suffix = next_suffix
    return avoided, required, size


def analyze(problem: LabelProblem, budget: int, *, cluster: bool = True,
            method: str = "auto") -> LabelReport:
    """Best excess for each budget, and all one-group restrictions at the given cap.

    `method` chooses how the one-group table is computed: "envelope" runs one backward
    pass over convex suffix summaries and rejects capped labels, "forced" reruns the
    forward pass with each group's opening forced off and on, and "auto" uses the
    envelope pass unless some label has a cap. None marks an unreachable observation or
    an infeasible restriction. A positive excess is a missed deadline.
    """
    if not isinstance(budget, int) or budget < 0:
        raise ValueError("Budget must be a nonnegative integer.")
    if method not in ("auto", "envelope", "forced"):
        raise ValueError("Unknown method.")
    arcs, source, sink = _arcs(problem, cluster)
    scans, calendar_width, event_width = _compile(arcs, source, sink)
    budget = min(budget, sum(bool(scan.open_bit) for scan in scans))
    capped = any(arc.off.cap is not None or arc.on.cap is not None for arc in arcs)
    if method == "auto":
        method = "forced" if capped else "envelope"
    if method == "envelope" and capped:
        raise ValueError("Capped labels have nonconvex suffix summaries; use 'forced'.")
    snapshots: dict[str, Frontier] = {}
    exact = _forward(scans, source, sink, budget,
                     snapshots=snapshots if method == "envelope" else None)
    bests = tuple(_best(exact, cap) for cap in range(budget + 1))
    if method == "envelope":
        avoided, required, size = _backward(scans, sink, budget, snapshots)
    else:
        groups = [scan.arc.group for scan in scans if scan.open_bit]
        avoided = {g: _best(_forward(scans, source, sink, budget, (g, False)), budget)
                   for g in groups}
        required = {g: _best(_forward(scans, source, sink, budget, (g, True)), budget)
                    for g in groups}
        size = 0
    return LabelReport(bests, avoided, required, calendar_width, event_width, size, method)


def example() -> LabelProblem:
    """Two backlogs that keep half their level per firing, serve one unit, and stay nonnegative.

    The `upstream` outage adds `4` at firing one and the `crew` outage adds `12` at firing
    three on the first line. The `power` outage adds `8` at firings two and three on the
    second line, which feeds the first line's monitored backlog at firing four.
    """
    half = Fraction(1, 2)

    def stage(tail: int, head: int, group: str | None = None, extra: int = 0) -> Dependency:
        delayed = None if group is None else label(half, extra - 1, floor=0)
        return Dependency(tail, head, label(half, -1, floor=0), group, delayed)

    return LabelProblem(
        (0, 0),
        (
            (stage(0, 0, "upstream", 4), stage(1, 1)),
            (stage(0, 0), stage(1, 1, "power", 8)),
            (stage(0, 0, "crew", 12), stage(1, 1, "power", 8)),
            (stage(0, 0), stage(1, 0)),
        ),
        (Deadline(4, 0, 4),),
    )


def _load_label(data) -> MaxAffine:
    cap = data.get("cap")
    return MaxAffine(tuple((_fraction(s), _fraction(b)) for s, b in data["pieces"]),
                     None if cap is None else _fraction(cap))


def _load(path: Path) -> LabelProblem:
    data = json.loads(path.read_text())
    layers = tuple(
        tuple(
            Dependency(dep["tail"], dep["head"], _load_label(dep["label"]), dep.get("group"),
                       None if dep.get("delayed") is None else _load_label(dep["delayed"]))
            for dep in layer
        )
        for layer in data["layers"]
    )
    return LabelProblem(
        tuple(None if value is None else _fraction(value) for value in data["initial"]),
        layers,
        tuple(Deadline(**deadline) for deadline in data["deadlines"]),
    )


def _show(outcome: Outcome | None) -> dict | None:
    if outcome is None:
        return None
    witness = outcome.witness()
    return {
        "excess": str(outcome.excess),
        "release_vertex": witness.release_vertex,
        "dependencies": witness.dependencies,
        "deadline_index": witness.deadline_index,
        "groups": sorted(witness.groups),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, help="JSON label problem, or use the built-in demo.")
    parser.add_argument("--budget", type=int, default=2)
    parser.add_argument("--method", choices=("auto", "envelope", "forced"), default="auto")
    args = parser.parse_args()
    try:
        problem = example() if args.input is None else _load(args.input)
        report = analyze(problem, args.budget, method=args.method)
    except (KeyError, OSError, TypeError, ValueError, ZeroDivisionError) as error:
        parser.error(str(error))
    print(json.dumps({
        "method": report.method,
        "calendar_width": report.calendar_width,
        "event_width": report.event_width,
        "envelope_size": report.envelope_size,
        "best_by_budget": [_show(outcome) for outcome in report.best_by_budget],
        "avoided": {group: _show(outcome) for group, outcome in report.avoided.items()},
        "required": {group: _show(outcome) for group, outcome in report.required.items()},
    }, indent=2))


if __name__ == "__main__":
    main()
