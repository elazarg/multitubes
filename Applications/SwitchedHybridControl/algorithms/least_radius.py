#!/usr/bin/env python3
"""Exact least invariant error radii of an affine switching comparison, with certificates.

Each mode v carries an error radius r_v >= floor_v. A transition e: u -> v demands
r_v >= min(cap_e, gain_e * r_u + offset_e) with gain, offset >= 0 and an optional saturation
cap_e (a mode whose state set has diameter D_v caps every transition into it at D_v). The least
invariant radius r* is the least family meeting every demand, the supremum of the error bounds of
all finite executions started at a floor. It is computed by the strongly polynomial parametric
search of strongly_polynomial_networks.py, so values may be infinite.

Every mode also receives a worst-case execution certificate: a seed (a floor, a zero-gain reset,
a contracting or saturating periodic switching cycle with seed min(M_C, b_C / (1 - a_C)), or an
amplifying cycle with seed infinity), and a switching path from the seed along which the error
bound is carried exactly to r*_v. Since r* is invariant, the certificate proves it least. The
contraction verdict decides whether a positive gauge with normalized rate below one exists (the
hypothesis of LeastRadius.lean), and returns such a gauge or a cycle of gain product at least 1.
"""

from __future__ import annotations

import json
import sys
from collections import deque
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any

RICCATI = Path(__file__).resolve().parents[2] / "RiccatiFiltering" / "algorithms"
if str(RICCATI) not in sys.path:
    sys.path.insert(0, str(RICCATI))

import strongly_polynomial_networks as spn  # noqa: E402
from max_coupled_networks import INF, Mobius, find_cycle, strong_components  # noqa: E402

Value = Any  # Fraction or INF


def rational(value: Any) -> Fraction:
    if isinstance(value, bool) or not isinstance(value, (int, str, Fraction)):
        raise TypeError("use an integer, a rational string such as '3/2', or a Fraction")
    return Fraction(value)


def nonnegative(value: Any) -> Fraction:
    result = rational(value)
    if result < 0:
        raise ValueError("gains, offsets, floors and caps must be nonnegative")
    return result


def at_most(first: Value, second: Value) -> bool:
    return second is INF or (first is not INF and first <= second)


def smaller(first: Value, second: Value) -> Value:
    return first if at_most(first, second) else second


# ----------------------------------------------------------------------------------- the model

@dataclass(frozen=True, slots=True)
class Law:
    """The demand r_target >= min(cap, gain * r_source + offset) of one transition."""

    source: int
    target: int
    gain: Fraction
    offset: Fraction
    cap: Fraction | None  # None: no saturation.
    name: str

    def __call__(self, radius: Value) -> Value:
        if radius is INF:
            value: Value = self.offset if self.gain == 0 else INF
        else:
            value = self.gain * radius + self.offset
        return value if self.cap is None else smaller(self.cap, value)

    def at_zero(self) -> Fraction:
        return self.offset if self.cap is None else min(self.cap, self.offset)


class Comparison:
    """Modes, floors and transition laws of an affine error comparison."""

    def __init__(self, modes: Sequence[str], floors: Sequence[Fraction], laws: Sequence[Law]):
        self.modes = list(modes)
        self.floors = list(floors)
        self.laws = list(laws)
        self.incoming: list[list[int]] = [[] for _ in self.modes]
        self.outgoing: list[list[int]] = [[] for _ in self.modes]
        for index, law in enumerate(self.laws):
            self.incoming[law.target].append(index)
            self.outgoing[law.source].append(index)

    @classmethod
    def from_json(cls, request: Mapping[str, Any]) -> Comparison:
        names = list(request.get("modes", []))
        for law in request.get("transitions", []):
            for end in (law["source"], law["target"]):
                if end not in names:
                    names.append(end)
        position = {name: index for index, name in enumerate(names)}
        floors = [Fraction(0)] * len(names)
        for name, value in request.get("floors", {}).items():
            floors[position[name]] = nonnegative(value)
        saturation = {position[name]: nonnegative(value)
                      for name, value in request.get("saturation", {}).items()}
        laws = []
        for index, law in enumerate(request.get("transitions", [])):
            target = position[law["target"]]
            cap = None if law.get("cap") in (None, "infinity") else nonnegative(law["cap"])
            if target in saturation:
                cap = saturation[target] if cap is None else min(cap, saturation[target])
            laws.append(Law(position[law["source"]], target, nonnegative(law.get("gain", 0)),
                            nonnegative(law.get("offset", 0)), cap,
                            str(law.get("id", f"{law['source']}->{law['target']}#{index}"))))
        return cls(names, floors, laws)

    def network(self) -> spn.Network:
        """The same constraints as a max-coupled network of clamped affine (Mobius) maps."""
        edges = [spn.Edge(law.source, law.target, Mobius.make(law.gain, law.offset, 0, 1),
                          law.name, Fraction(0), law.cap) for law in self.laws]
        return spn.Network(self.modes, edges, self.floors)

    def bellman(self, radius: Sequence[Value]) -> list[Value]:
        result: list[Value] = []
        for vertex, incoming in enumerate(self.incoming):
            best: Value = self.floors[vertex]
            for index in incoming:
                candidate = self.laws[index](radius[self.laws[index].source])
                if not at_most(candidate, best):
                    best = candidate
            result.append(best)
        return result

    def walk_value(self, walk: Sequence[int], start: Value) -> Value:
        value = start
        for index in walk:
            value = self.laws[index](value)
        return value


def least_radius(comparison: Comparison) -> list[Value]:
    """r* by the positivity reduction, residual oracle and parametric search (exact)."""
    values = spn.solve(comparison.network()).values
    result: list[Value] = []
    for value in values:
        if value is INF:
            result.append(INF)
        else:
            assert value.q == 0, "affine data give rational radii"
            result.append(value.p)
    return result


# ------------------------------------------------------------------- composites and thresholds

def composite(comparison: Comparison, walk: Sequence[int]) -> tuple[Fraction, Fraction, Value]:
    """(A, B, M) with walk map y -> min(M, A y + B); M is INF when no law saturates."""
    slope, shift, cap = Fraction(1), Fraction(0), INF
    for index in walk:
        law = comparison.laws[index]
        through = law.offset if law.gain == 0 else (INF if cap is INF else law.gain * cap
                                                    + law.offset)
        cap = smaller(through, INF if law.cap is None else law.cap)
        slope, shift = law.gain * slope, law.gain * shift + law.offset
    return slope, shift, cap


def threshold(slope: Fraction, shift: Fraction, cap: Value) -> Value:
    """pi(h) = inf{t > 0 : h(t) <= t} for h(y) = min(cap, slope y + shift)."""
    if slope < 1:
        free: Value = shift / (1 - slope)
    elif shift == 0 and slope == 1:
        free = Fraction(0)
    else:
        free = INF
    return smaller(cap, free)


# ---------------------------------------------------------------------- contraction verdict

@dataclass(slots=True)
class Contraction:
    """A gauge with normalized rate below one, or a cycle of gain product at least one."""

    holds: bool
    gauge: list[Fraction] | None = None
    rate: Fraction | None = None
    cycle: list[int] | None = None
    cycle_gain: Fraction | None = None


def predecessor_cycle(comparison: Comparison, pred: Sequence[int | None], start: int) -> list[int]:
    vertex = start
    for _ in range(len(comparison.modes)):
        vertex = comparison.laws[pred[vertex]].source  # type: ignore[index]
    cycle, current = [], vertex
    while True:
        index = pred[current]
        assert index is not None
        cycle.append(index)
        current = comparison.laws[index].source
        if current == vertex:
            return cycle[::-1]


def gain_product(comparison: Comparison, walk: Sequence[int]) -> Fraction:
    product = Fraction(1)
    for index in walk:
        product *= comparison.laws[index].gain
    return product


def contraction(comparison: Comparison, *, perturb: bool = True) -> Contraction:
    """Decide whether every closed walk has gain product below one, with a certificate.

    Multiplicative Bellman-Ford gives a cycle of product above one, or the greatest potential
    g >= 1 with gain * g_source <= g_target. A product-one cycle uses only edges where this holds
    with equality, so it exists iff those edges contain a cycle. Otherwise they form a DAG, and
    g_v * t**depth(v), with depth the longest such path ending at v and t slightly above one, has
    every normalized gain below one. perturb=False skips that step (a deliberately wrong variant
    for the checker).
    """
    n = len(comparison.modes)
    arcs = [i for i, law in enumerate(comparison.laws) if law.gain > 0]
    potential = [Fraction(1)] * n
    pred: list[int | None] = [None] * n
    relaxed = -1
    for _ in range(n + 1):
        relaxed = -1
        for index in arcs:
            law = comparison.laws[index]
            candidate = potential[law.source] * law.gain
            if candidate > potential[law.target]:
                potential[law.target], pred[law.target], relaxed = candidate, index, law.target
        if relaxed < 0:
            break
    if relaxed >= 0:
        cycle = predecessor_cycle(comparison, pred, relaxed)
        product = gain_product(comparison, cycle)
        assert product > 1, "a predecessor cycle after n rounds has product above one"
        return Contraction(False, cycle=cycle, cycle_gain=product)
    tight = [(comparison.laws[i].source, comparison.laws[i].target, i) for i in arcs
             if potential[comparison.laws[i].source] * comparison.laws[i].gain
             == potential[comparison.laws[i].target]]
    cycle = find_cycle(range(n), tight)
    if cycle is not None:
        return Contraction(False, cycle=cycle, cycle_gain=gain_product(comparison, cycle))
    depth = [0] * n
    indegree = [0] * n
    out: list[list[int]] = [[] for _ in range(n)]
    for source, target, _ in tight:
        out[source].append(target)
        indegree[target] += 1
    queue = deque(v for v in range(n) if indegree[v] == 0)
    while queue:
        vertex = queue.popleft()
        for target in out[vertex]:
            depth[target] = max(depth[target], depth[vertex] + 1)
            indegree[target] -= 1
            if indegree[target] == 0:
                queue.append(target)
    tight_set = {i for _, _, i in tight}
    loose = [comparison.laws[i].gain * potential[comparison.laws[i].source]
             / potential[comparison.laws[i].target] for i in arcs if i not in tight_set]
    worst = max(loose, default=Fraction(0))
    step = 1 + (1 - worst) / (2 * max(n, 1)) if perturb else Fraction(1)
    gauge = [potential[v] * step ** depth[v] for v in range(n)]
    rate = max((comparison.laws[i].gain * gauge[comparison.laws[i].source]
                / gauge[comparison.laws[i].target] for i in arcs), default=Fraction(0))
    if perturb:
        assert rate < 1, "(1 + x/(2n))**n * r < 1 whenever r < 1 and x = 1 - r"
    return Contraction(True, gauge=gauge, rate=rate)


# ---------------------------------------------------------------- worst-case executions

@dataclass(slots=True)
class Certificate:
    """A seed acting at `root` and a switching path from `root` to `mode`.

    kind is "floor" (an execution starting at root with error floor_root), "reset" (a zero-gain
    transition `reset` into root fixes the error), "cycle" (a periodic switching cycle at root
    whose seed is its threshold min(M, B / (1 - A)); `entry` is a walk from a positive source
    that activates a cycle with B = 0), "unbounded" (an uncapped cycle whose threshold is
    infinite) or "via unbounded" (root is an unbounded mode, see its own certificate).
    """

    mode: int
    kind: str
    root: int
    seed: Value
    path: list[int]
    cycle: list[int] | None = None
    composite: tuple[Fraction, Fraction, Value] | None = None
    entry: list[int] | None = None
    reset: int | None = None
    laps: int | None = None


def positive_entries(comparison: Comparison) -> dict[int, list[int]]:
    """For each mode where every invariant radius is positive, a walk from a positive source.

    A walk starts at a mode with positive floor, or with a transition positive at zero.
    """
    walks: dict[int, list[int]] = {}
    queue: deque[int] = deque()
    for vertex, floor in enumerate(comparison.floors):
        if floor > 0:
            walks[vertex] = []
            queue.append(vertex)
    for index, law in enumerate(comparison.laws):
        if law.at_zero() > 0 and law.target not in walks:
            walks[law.target] = [index]
            queue.append(law.target)
    while queue:
        vertex = queue.popleft()
        for index in comparison.outgoing[vertex]:
            law = comparison.laws[index]
            positive = (law.cap is None or law.cap > 0) and (law.gain > 0 or law.offset > 0)
            if positive and law.target not in walks:
                walks[law.target] = walks[vertex] + [index]
                queue.append(law.target)
    return walks


def entry_value(comparison: Comparison, entry: Sequence[int]) -> Value:
    if not entry:
        return Fraction(0)
    first = comparison.laws[entry[0]]
    start = comparison.floors[first.source]
    return comparison.walk_value(entry, start)


def rotate(comparison: Comparison, cycle: Sequence[int], base: int) -> list[int]:
    for shift, index in enumerate(cycle):
        if comparison.laws[index].source == base:
            return list(cycle[shift:]) + list(cycle[:shift])
    raise ValueError("base is not on the cycle")


def tight_path(comparison: Comparison, arcs: Sequence[int], start: int, goal: int) -> list[int]:
    """Law indices of a shortest walk start -> goal through the given arcs (BFS)."""
    if start == goal:
        return []
    out: dict[int, list[int]] = {}
    for index in arcs:
        out.setdefault(comparison.laws[index].source, []).append(index)
    pred: dict[int, int | None] = {start: None}
    queue = deque([start])
    while queue and goal not in pred:
        vertex = queue.popleft()
        for index in out.get(vertex, []):
            target = comparison.laws[index].target
            if target not in pred:
                pred[target] = index
                queue.append(target)
    assert goal in pred, "the arcs must connect start to goal"
    walk, vertex = [], goal
    while vertex != start:
        index = pred[vertex]
        assert index is not None
        walk.append(index)
        vertex = comparison.laws[index].source
    return walk[::-1]


def cycle_through(comparison: Comparison, arcs: Sequence[int], index: int) -> list[int]:
    """A simple cycle made of `index` followed by a shortest arc walk back to its source."""
    law = comparison.laws[index]
    if law.source == law.target:
        return [index]
    return [index] + tight_path(comparison, arcs, law.target, law.source)


def potentials(comparison: Comparison, members: set[int], arcs: Sequence[int]
               ) -> tuple[dict[int, Fraction], int | None, list[int | None]]:
    """Greatest products g >= 1 along arcs inside members; a vertex still relaxing at round n."""
    value = {v: Fraction(1) for v in members}
    pred: list[int | None] = [None] * len(comparison.modes)
    relaxed = None
    for _ in range(len(members) + 1):
        relaxed = None
        for index in arcs:
            law = comparison.laws[index]
            candidate = value[law.source] * law.gain
            if candidate > value[law.target]:
                value[law.target], pred[law.target], relaxed = candidate, index, law.target
        if relaxed is None:
            break
    return value, relaxed, pred


def amplifying_cycle(comparison: Comparison, members: set[int], arcs: Sequence[int]
                     ) -> list[int] | None:
    """A cycle with gain product above one, or equal to one with a positive offset."""
    value, relaxed, pred = potentials(comparison, members, arcs)
    if relaxed is not None:
        return predecessor_cycle(comparison, pred, relaxed)
    level = [i for i in arcs if value[comparison.laws[i].source] * comparison.laws[i].gain
             == value[comparison.laws[i].target]]
    component = {}
    triples = [(comparison.laws[i].source, comparison.laws[i].target, i) for i in level]
    for number, members_of in enumerate(strong_components(sorted(members), triples)):
        for vertex in members_of:
            component[vertex] = number
    for index in level:  # A product-one cycle through a positive offset.
        law = comparison.laws[index]
        if law.offset > 0 and component[law.source] == component[law.target]:
            return cycle_through(comparison, level, index)
    return None


def certificates(comparison: Comparison, radius: Sequence[Value], *,
                 naive: bool = False) -> list[Certificate]:
    """A worst-case execution for every mode; naive=True is a deliberately wrong tracer.

    The naive tracer follows any tight transition backwards and closes the first tight cycle,
    which fails on tight cycles of gain product one and zero offsets (neutral cycles).
    """
    n = len(comparison.modes)
    laws = comparison.laws
    unbounded = {v for v in range(n) if radius[v] is INF}
    entries = positive_entries(comparison)
    roots: dict[int, Certificate] = {}

    def cycle_root(cycle: list[int], base: int) -> Certificate:
        walk = rotate(comparison, cycle, base)
        slope, shift, cap = composite(comparison, walk)
        seed = threshold(slope, shift, cap)
        entry = None
        start: Value = comparison.floors[base]
        if shift == 0 and (seed is INF or seed > 0):  # Activation: needs r_base > 0.
            entry = entries[base]
            start = entry_value(comparison, entry)
        laps = None
        free = threshold(slope, shift, INF)
        if seed is not INF and seed == cap and not at_most(free, cap):
            # Saturation below the free threshold is reached after finitely many laps.
            value: Value = start
            for lap in range(1, 10_001):
                value = comparison.walk_value(walk, value)
                if value == seed:
                    laps = lap
                    break
        kind = "unbounded" if seed is INF else "cycle"
        return Certificate(base, kind, base, seed, [], walk, (slope, shift, cap), entry, None,
                           laps)

    # Unbounded modes: uncapped positive-gain arcs inside the infinite set.
    infinite_arcs = [i for i, law in enumerate(laws) if law.source in unbounded
                     and law.target in unbounded and law.gain > 0 and law.cap is None]
    arc_triples = [(laws[i].source, laws[i].target, i) for i in infinite_arcs]
    for component in strong_components(sorted(unbounded), arc_triples):
        members = set(component)
        inside = [i for i in infinite_arcs if laws[i].source in members
                  and laws[i].target in members]
        if not inside:
            continue
        cycle = amplifying_cycle(comparison, members, inside)
        if cycle is None:
            continue
        for index in cycle:
            base = laws[index].source
            if base not in roots:
                roots[base] = cycle_root(cycle, base)
    # Finite modes: tight transitions and their seeds.
    finite = [v for v in range(n) if radius[v] is not INF]
    tight = [i for i, law in enumerate(laws) if law.target not in unbounded
             and law(radius[law.source]) == radius[law.target]]

    def constant_at(index: int) -> bool:
        law = laws[index]
        x = radius[law.source]
        return law.gain == 0 or law.cap is not None and (x is INF or law.gain * x + law.offset
                                                         > law.cap)

    for vertex in finite:
        if vertex not in roots and comparison.floors[vertex] == radius[vertex]:
            roots[vertex] = Certificate(vertex, "floor", vertex, comparison.floors[vertex], [])
    for index in tight:
        law = laws[index]
        if law.gain == 0 and law.target not in roots:
            roots[law.target] = Certificate(law.target, "reset", law.target, law.at_zero(), [],
                                            reset=index)
    finite_tight = [i for i in tight if laws[i].source not in unbounded]
    # Modes with radius 0 are floor-seeded; tight cycles among them may have any gain.
    positive = [v for v in finite if radius[v] > 0]
    positive_tight = [i for i in finite_tight
                      if radius[laws[i].source] > 0 and radius[laws[i].target] > 0]
    if naive:
        for vertex in finite:
            walk, current, visited = [], vertex, {vertex: 0}
            while current not in roots:
                options = [i for i in finite_tight if laws[i].target == current]
                if not options:
                    break
                walk.append(options[0])
                current = laws[options[0]].source
                if current in visited:
                    cycle = walk[visited[current]:][::-1]
                    roots[current] = cycle_root(cycle, current)
                    break
                visited[current] = len(walk)
    else:
        triples = [(laws[i].source, laws[i].target, i) for i in positive_tight]
        for component in strong_components(positive, triples):
            members = set(component)
            inside = [i for i in positive_tight if laws[i].source in members
                      and laws[i].target in members]
            if not inside:
                continue
            chosen = None
            for index in inside:  # A saturating or zero-gain arc closes a seeding cycle.
                if constant_at(index):
                    chosen = cycle_through(comparison, inside, index)
                    base = laws[index].target
                    break
            if chosen is None:
                value, relaxed, _ = potentials(comparison, members, inside)
                assert relaxed is None, "tight cycles of affine arcs have gain product <= 1"
                for index in inside:
                    law = laws[index]
                    if value[law.source] * law.gain < value[law.target]:
                        chosen = cycle_through(comparison, inside, index)
                        base = law.target
                        break
            if chosen is None:
                continue  # Every cycle here is neutral; the component is seeded from outside.
            certificate = cycle_root(chosen, base)
            assert certificate.seed == radius[base], "a contracting tight cycle seeds its base"
            if base not in roots:
                roots[base] = certificate
    # Breadth-first search from all seeds: unbounded modes along infinite arcs first.
    pred: dict[int, int | None] = {v: None for v in roots}
    queue = deque(v for v in roots if v in unbounded)
    while queue:
        vertex = queue.popleft()
        for index in comparison.outgoing[vertex]:
            if index in infinite_arcs and laws[index].target not in pred:
                pred[laws[index].target] = index
                queue.append(laws[index].target)
    queue = deque(sorted(pred))
    tight_set = set(tight)
    while queue:
        vertex = queue.popleft()
        for index in comparison.outgoing[vertex]:
            target = laws[index].target
            if index in tight_set and target not in pred:
                pred[target] = index
                queue.append(target)
    missing = [comparison.modes[v] for v in range(n) if v not in pred]
    if missing:
        raise AssertionError(f"no worst-case execution found for {missing}")
    result = []
    for vertex in range(n):
        path, current = [], vertex
        while pred[current] is not None:
            index = pred[current]
            path.append(index)
            current = laws[index].source  # type: ignore[index]
        path.reverse()
        root = roots[current]
        if current in unbounded and vertex not in unbounded:
            result.append(Certificate(vertex, "via unbounded", current, INF, path))
        else:
            result.append(Certificate(vertex, root.kind, current, root.seed, path, root.cycle,
                                      root.composite, root.entry, root.reset, root.laps))
    return result


# ------------------------------------------------------------- the feedback-margin adapter

def feedback_baseline(comparison: Comparison, radius: Sequence[Value], gauge: Sequence[Fraction],
                      budgets: Sequence[Fraction]):
    """The normalized region of feedback_margins.py: x = (r - r*) / g, 0 <= x <= budget."""
    from feedback_margins import Arc, Baseline, normalized_arc
    if any(law.cap is not None for law in comparison.laws):
        raise ValueError("feedback margins take uncapped affine transitions")
    if any(value is INF for value in radius):
        raise ValueError("the least radius must be finite")
    arcs = [normalized_arc(Arc(law.source, law.target, law.gain, law.offset), radius, gauge)
            for law in comparison.laws]
    return Baseline([(c - r) / g for c, r, g in zip(budgets, radius, gauge)], arcs)


# ------------------------------------------------------------------------------- reporting

def show(value: Value) -> str:
    return "infinity" if value is INF else str(value)


def describe(comparison: Comparison, certificate: Certificate) -> dict[str, Any]:
    names = [law.name for law in comparison.laws]
    out: dict[str, Any] = {"kind": certificate.kind, "seed_mode": comparison.modes[
        certificate.root], "seed": show(certificate.seed),
        "path": [names[i] for i in certificate.path]}
    if certificate.cycle is not None:
        slope, shift, cap = certificate.composite  # type: ignore[misc]
        out["cycle"] = [names[i] for i in certificate.cycle]
        out["cycle_law"] = {"gain": str(slope), "offset": str(shift), "cap": show(cap)}
    if certificate.entry is not None:
        out["activating_entry"] = [names[i] for i in certificate.entry]
    if certificate.reset is not None:
        out["reset"] = names[certificate.reset]
    if certificate.laps is not None:
        out["laps_to_seed"] = certificate.laps
    return out


def analyze(comparison: Comparison) -> dict[str, Any]:
    radius = least_radius(comparison)
    proofs = certificates(comparison, radius)
    verdict = contraction(comparison)
    names = [law.name for law in comparison.laws]
    out: dict[str, Any] = {"modes": {
        name: {"radius": show(radius[v]), "approx": "inf" if radius[v] is INF else
               f"{float(radius[v]):.12g}", "worst_case_execution": describe(comparison,
                                                                            proofs[v])}
        for v, name in enumerate(comparison.modes)}}
    if verdict.holds:
        out["contraction"] = {"holds": True, "rate": str(verdict.rate),
                              "gauge": {name: str(g) for name, g in
                                        zip(comparison.modes, verdict.gauge or [])}}
    else:
        out["contraction"] = {"holds": False, "cycle": [names[i] for i in verdict.cycle or []],
                              "cycle_gain": str(verdict.cycle_gain)}
    return out


DEMOS: dict[str, dict[str, Any]] = {
    "weighted two-mode comparison": {
        "modes": ["A", "B"],
        "transitions": [
            {"id": "A->B", "source": "A", "target": "B", "gain": 2, "offset": 1},
            {"id": "B->A", "source": "B", "target": "A", "gain": "1/8", "offset": 1},
        ],
    },
    "saturating recovery mode": {
        "modes": ["A", "B", "R", "S"],
        "floors": {"S": 1},
        "saturation": {"R": 6},
        "transitions": [
            {"id": "A->B", "source": "A", "target": "B", "gain": 2, "offset": 1},
            {"id": "B->A", "source": "B", "target": "A", "gain": "1/8", "offset": 1},
            {"id": "B->R", "source": "B", "target": "R", "gain": "1/2"},
            {"id": "R->R", "source": "R", "target": "R", "gain": 2, "offset": 1},
            {"id": "R->A", "source": "R", "target": "A", "gain": "1/4", "offset": "1/2"},
            {"id": "S->T", "source": "S", "target": "T", "gain": 1},
            {"id": "T->S", "source": "T", "target": "S", "gain": 1},
            {"id": "T->U", "source": "T", "target": "U", "gain": 3},
            {"id": "U->U", "source": "U", "target": "U", "gain": "3/2"},
        ],
    },
}


def main() -> None:
    arguments = sys.argv[1:]
    if len(arguments) > 1 or arguments == ["--help"]:
        print("usage: python3 least_radius.py [instance.json | -]")
        return
    if not arguments:
        for name, request in DEMOS.items():
            print(f"# {name}")
            print(json.dumps(analyze(Comparison.from_json(request)), indent=1))
        return
    request = (json.load(sys.stdin) if arguments[0] == "-" else
               json.loads(Path(arguments[0]).read_text()))
    print(json.dumps(analyze(Comparison.from_json(request)), indent=2))


if __name__ == "__main__":
    main()
