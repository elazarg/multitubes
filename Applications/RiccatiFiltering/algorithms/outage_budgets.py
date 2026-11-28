#!/usr/bin/env python3
"""Worst covariance under a budget of shared outage causes.

A scalar Kalman filter, or a fusion network whose variance bound covers every route, runs over
a finite horizon. Each scan carries a prediction-update map and, when it belongs to a cause such
as a jammer or a relay, a prediction-only map used while that cause is active. Selecting a cause
switches all of its scans at once. For every budget up to K the script returns the largest
excess of a checkpoint variance over its cap, with the causes and the walk that attain it, and
at budget K the largest excess with each cause ruled out and with each cause required.

The arc order, calendar scopes and forward frontier sweep come unchanged from the shared delay
calendars of the discrete-event dossier. That sweep is exact for any nondecreasing labels merged
by maxima, so it runs here on Mobius labels. Its envelope backward pass is not: it represents
suffixes by maxima of lines, and a strictly concave label is not one. The one-cause tables are
therefore computed by forced reruns of the forward sweep, one per cause.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
import json
from pathlib import Path
import sys

_CALENDARS = Path(__file__).resolve().parents[2] / "DiscreteEventSystems" / "algorithms"
if str(_CALENDARS) not in sys.path:
    sys.path.append(str(_CALENDARS))

from delay_calendars import Deadline, Outcome, _compile, _fraction  # noqa: E402
from max_affine_calendars import (  # noqa: E402
    Dependency, LabelProblem, _arcs, _best, _forward,
)

Rational = int | str | Fraction


@dataclass(frozen=True, slots=True)
class Mobius:
    """The variance map x -> (a*x + b)/(c*x + d) with a, b, c >= 0, d > 0 and a*d >= b*c.

    It is nondecreasing on [0, oo), strictly increasing when a*d > b*c and constant otherwise.
    """

    a: Fraction
    b: Fraction
    c: Fraction
    d: Fraction

    def __post_init__(self) -> None:
        for name in ("a", "b", "c", "d"):
            object.__setattr__(self, name, _fraction(getattr(self, name)))
        if min(self.a, self.b, self.c) < 0 or self.d <= 0 or self.a * self.d < self.b * self.c:
            raise ValueError("A Mobius label needs a, b, c >= 0, d > 0 and a*d - b*c >= 0.")

    def __call__(self, x: Fraction) -> Fraction:
        return (self.a * x + self.b) / (self.c * x + self.d)


def update(gain: Rational, noise: Rational, observation: Rational) -> Mobius:
    """Prediction p -> g p + q followed by a scalar update with observation noise r.

    The composite is p -> r (g p + q) / (g p + q + r). A perfect observation (r = 0) gives the
    constant map 0.
    """
    g, q, r = (_fraction(value) for value in (gain, noise, observation))
    if min(g, q, r) < 0:
        raise ValueError("Gain, process noise and observation noise must be nonnegative.")
    if r == 0:
        return Mobius(0, 0, 0, 1)
    return Mobius(r * g, r * q, g, q + r)


def outage(gain: Rational, noise: Rational) -> Mobius:
    """Prediction only, p -> g p + q: the scan's observation is lost."""
    g, q = _fraction(gain), _fraction(noise)
    if min(g, q) < 0:
        raise ValueError("Gain and process noise must be nonnegative.")
    return Mobius(g, q, 0, 1)


def reset(variance: Rational) -> Mobius:
    """The constant map to `variance`: a delivered estimate whose error variance is known."""
    return Mobius(0, variance, 0, 1)


def scan(tail: int, head: int, off: Mobius, on: Mobius | None = None,
         cause: str | None = None) -> Dependency:
    """One scan occurrence; `on` replaces `off` while `cause` is active."""
    if cause is None and on is not None:
        raise ValueError("An outage label requires a named cause.")
    return Dependency(tail, head, off, cause, on)


def checkpoint(layer: int, vertex: int, cap: Rational) -> Deadline:
    """The variance at `vertex` after `layer` scans is compared with `cap`."""
    return Deadline(layer, vertex, _fraction(cap))


@dataclass(frozen=True, slots=True)
class OutageReport:
    """Worst excess for each budget, the one-cause tables at the largest budget, and costs.

    `passes` counts forward sweeps: one for the profile and one per cause for the tables.
    """

    best_by_budget: tuple[Outcome | None, ...]
    avoided: dict[str, Outcome | None]
    required: dict[str, Outcome | None]
    passes: int
    calendar_width: int
    event_width: int


def _validate(problem: LabelProblem) -> None:
    for value in problem.initial:
        if value is not None and _fraction(value) < 0:
            raise ValueError("Initial variances must be nonnegative.")
    for layer in problem.layers:
        for dep in layer:
            for label in (dep.label, dep.delayed):
                if label is not None and not isinstance(label, Mobius):
                    raise ValueError("Scan labels must be Mobius maps.")


def analyze(problem: LabelProblem, budget: int, *, cluster: bool = True) -> OutageReport:
    """Exact worst excess for every budget up to `budget`, and the one-cause tables at it.

    The tables need one forced sweep per cause. A cause in the scenario attaining the
    unconditioned optimum is required there, so only its ruled-out value needs a sweep;
    a cause outside it is ruled out there, so only its required value needs one.
    None marks an unreachable checkpoint set or an infeasible restriction.
    """
    if not isinstance(budget, int) or budget < 0:
        raise ValueError("Budget must be a nonnegative integer.")
    _validate(problem)
    arcs, source, sink = _arcs(problem, cluster)
    scans, calendar_width, event_width = _compile(arcs, source, sink)
    causes = [scan.arc.group for scan in scans if scan.open_bit]
    budget = min(budget, len(causes))
    exact = _forward(scans, source, sink, budget)
    bests = tuple(_best(exact, cap) for cap in range(budget + 1))
    top = bests[-1]
    avoided: dict[str, Outcome | None] = {}
    required: dict[str, Outcome | None] = {}
    passes = 1
    chosen = frozenset() if top is None else top.witness().groups
    for cause in causes:
        if top is None:
            avoided[cause] = required[cause] = None
            continue
        forced = _best(_forward(scans, source, sink, budget, (cause, cause not in chosen)),
                       budget)
        passes += 1
        if cause in chosen:
            avoided[cause], required[cause] = forced, top
        else:
            avoided[cause], required[cause] = top, forced
    return OutageReport(bests, avoided, required, passes, calendar_width, event_width)


def example() -> LabelProblem:
    """A fusion center tracking a random walk over two radio routes for eight scans.

    Each scan reaches the center over route A (observation noise 1) or route B (noise 2), and
    the routing is not controlled, so the variance bound takes the worse route. A jammer near
    A is active at scans 2 to 4, the relay on B fails at scans 4, 7 and 8, and a storm hits
    both routes at scan 6. The bound starts at its nominal value 1 and must stay at most 3
    after scan 4 and at most 5/2 after scan 8.
    """
    causes = {
        "A": {2: "jammer", 3: "jammer", 4: "jammer", 6: "storm"},
        "B": {4: "relay", 6: "storm", 7: "relay", 8: "relay"},
    }
    noise = {"A": 1, "B": 2}
    layers = []
    for time in range(1, 9):
        layer = []
        for route in ("A", "B"):
            cause = causes[route].get(time)
            layer.append(scan(0, 0, update(1, 1, noise[route]),
                              None if cause is None else outage(1, 1), cause))
        layers.append(tuple(layer))
    return LabelProblem((Fraction(1),), tuple(layers),
                        (checkpoint(4, 0, 3), checkpoint(8, 0, Fraction(5, 2))))


def _label(data) -> Mobius:
    if "update" in data:
        return update(*data["update"])
    if "outage" in data:
        return outage(*data["outage"])
    if "reset" in data:
        return reset(data["reset"])
    if "mobius" in data:
        return Mobius(*data["mobius"])
    raise ValueError("A label is one of update, outage, reset or mobius.")


def _load(path: Path) -> LabelProblem:
    data = json.loads(path.read_text())
    layers = []
    for layer in data["layers"]:
        scans = []
        for item in layer:
            off = _label(item["off"])
            cause = item.get("cause")
            on = None
            if item.get("on") is not None:
                on = _label(item["on"])
            elif cause is not None and "update" in item["off"]:
                gain, noise, _ = item["off"]["update"]
                on = outage(gain, noise)
            scans.append(scan(item["tail"], item["head"], off, on, cause))
        layers.append(tuple(scans))
    return LabelProblem(
        tuple(None if value is None else _fraction(value) for value in data["initial"]),
        tuple(layers),
        tuple(checkpoint(c["layer"], c["vertex"], c["cap"]) for c in data["checkpoints"]),
    )


def _show(problem: LabelProblem, outcome: Outcome | None) -> dict | None:
    if outcome is None:
        return None
    witness = outcome.witness()
    cap = problem.deadlines[witness.deadline_index].due
    return {
        "excess": str(outcome.excess),
        "variance": str(outcome.excess + cap),
        "checkpoint": witness.deadline_index,
        "initial_vertex": witness.release_vertex,
        "walk": [index for _, index in witness.dependencies],
        "causes": sorted(witness.groups),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--input", type=Path, help="JSON outage problem, or use the demo.")
    parser.add_argument("--budget", type=int, default=2)
    args = parser.parse_args()
    try:
        problem = example() if args.input is None else _load(args.input)
        report = analyze(problem, args.budget)
    except (KeyError, OSError, TypeError, ValueError, ZeroDivisionError) as error:
        parser.error(str(error))
    print(json.dumps({
        "forward_passes": report.passes,
        "calendar_width": report.calendar_width,
        "event_width": report.event_width,
        "best_by_budget": [_show(problem, o) for o in report.best_by_budget],
        "ruled_out": {c: _show(problem, o) for c, o in report.avoided.items()},
        "required": {c: _show(problem, o) for c, o in report.required.items()},
    }, indent=2))


if __name__ == "__main__":
    main()
