#!/usr/bin/env python3
"""Exact scenario enumeration against the outage-budget sweep.

Every scenario with at most K causes is replayed through the layered recurrence, written from
the filter equations, with exact rationals. Budget profiles, both one-cause tables and every
returned witness are compared in two arc orders. Three mutants must be caught: the envelope
backward pass handed Mobius labels, the sweep with minima at merges, and a budget charged per
outage occurrence instead of per cause. The script exits with status 1 on any mismatch or on a
mutant that survives.
"""

from __future__ import annotations

from contextlib import contextmanager
from fractions import Fraction as F
from itertools import combinations
from random import Random
import sys
from time import perf_counter

# Importing outage_budgets first puts the discrete-event calendars on the module path.
from outage_budgets import (
    Mobius, analyze, checkpoint, example, outage, reset, scan, update,
)
import max_affine_calendars as mac  # noqa: E402
from delay_calendars import _compile  # noqa: E402
from max_affine_calendars import (  # noqa: E402
    LabelProblem, MaxAffine, _arcs, _backward, _best, _forward,
)

failures: list[str] = []


def check(condition: bool, message: str) -> None:
    if not condition:
        failures.append(message)


# Models are kept as plain tuples and evaluated from the filter equations. -----------------

def evaluate(model: tuple, p: F) -> F:
    kind, *args = model
    if kind == "update":
        g, q, r = args
        prior = g * p + q
        return F(0) if r == 0 else r * prior / (prior + r)
    if kind == "outage":
        g, q = args
        return g * p + q
    if kind == "reset":
        return args[0]
    a, b, c, d = args
    return (a * p + b) / (c * p + d)


def build(model: tuple) -> Mobius:
    kind, *args = model
    return {"update": update, "outage": outage, "reset": reset, "mobius": Mobius}[kind](*args)


class Instance:
    """A layered horizon of scans (tail, head, off model, on model, cause) with checkpoints."""

    def __init__(self, initial, layers, checks):
        self.initial = tuple(initial)
        self.layers = tuple(tuple(layer) for layer in layers)
        self.checks = tuple(checks)
        self.causes = tuple(sorted({s[4] for layer in self.layers for s in layer
                                    if s[4] is not None}))

    def problem(self, rename=None) -> LabelProblem:
        def cause(s, t, i):
            return s[4] if rename is None or s[4] is None else rename(s[4], t, i)
        return LabelProblem(self.initial, tuple(
            tuple(scan(s[0], s[1], build(s[2]), None if s[4] is None else build(s[3]),
                       cause(s, t, i))
                  for i, s in enumerate(layer))
            for t, layer in enumerate(self.layers, 1)),
            tuple(checkpoint(*c) for c in self.checks))

    def model(self, s, selected) -> tuple:
        return s[3] if s[4] is not None and s[4] in selected else s[2]

    def replay(self, selected, merge=max) -> F | None:
        row = list(self.initial)
        states = [row]
        for layer in self.layers:
            nxt: list[F | None] = [None] * len(row)
            for s in layer:
                if states[-1][s[0]] is None:
                    continue
                value = evaluate(self.model(s, selected), states[-1][s[0]])
                nxt[s[1]] = value if nxt[s[1]] is None else merge(nxt[s[1]], value)
            states.append(nxt)
        values = [states[t][v] - cap for t, v, cap in self.checks
                  if states[t][v] is not None]
        return max(values, default=None)

    def brute(self, budget: int, merge=max):
        budget = min(budget, len(self.causes))
        best, running = [], None
        split = {g: [None, None] for g in self.causes}
        for used in range(budget + 1):
            for subset in combinations(self.causes, used):
                value = self.replay(set(subset), merge)
                if value is None:
                    continue
                running = value if running is None else max(running, value)
                for g in self.causes:
                    old = split[g][g in subset]
                    split[g][g in subset] = value if old is None else max(old, value)
            best.append(running)
        return best, {g: tuple(pair) for g, pair in split.items()}


def excess(outcome):
    return None if outcome is None else outcome.excess


def verify_witness(inst: Instance, cap: int, outcome, restriction=None) -> None:
    w = outcome.witness()
    check(w.groups <= set(inst.causes) and len(w.groups) <= cap, "witness budget")
    if restriction is not None:
        check((restriction[0] in w.groups) == restriction[1], "witness restriction")
    vertex, value = w.release_vertex, inst.initial[w.release_vertex]
    for step, (layer, index) in enumerate(w.dependencies, 1):
        s = inst.layers[layer - 1][index]
        check(step == layer and vertex == s[0], "witness chain")
        vertex, value = s[1], evaluate(inst.model(s, w.groups), value)
    t, v, cap_value = inst.checks[w.deadline_index]
    check((len(w.dependencies), vertex) == (t, v), "witness end")
    check(value - cap_value == outcome.excess, "witness value")
    check(inst.replay(w.groups) == outcome.excess, "witness scenario value")


def compare(inst: Instance, budget: int) -> int:
    values, split = inst.brute(budget)
    count = 0
    for cluster in (True, False):
        report = analyze(inst.problem(), budget, cluster=cluster)
        check([excess(o) for o in report.best_by_budget] == values, "budget profile")
        for cap, outcome in enumerate(report.best_by_budget):
            if outcome is not None:
                verify_witness(inst, cap, outcome)
        check(report.avoided.keys() == report.required.keys() == split.keys(), "causes")
        check(report.passes == 1 + (len(inst.causes) if values and values[-1] is not None
                                    else 0), "pass count")
        for g, (off, on) in split.items():
            for flag, expected, outcome in ((False, off, report.avoided.get(g)),
                                            (True, on, report.required.get(g))):
                check(excess(outcome) == expected, f"restriction {g}={flag}")
                if outcome is not None:
                    verify_witness(inst, len(values) - 1, outcome, (g, flag))
        count += len(values) + 2 * len(split)
    return count


# Instance generators -----------------------------------------------------------------------

def rational(rng: Random, low: int, high: int, den: int = 4) -> F:
    return F(rng.randrange(low, high + 1), rng.randrange(1, den + 1))


def random_off(rng: Random) -> tuple:
    roll = rng.randrange(10)
    if roll < 6:
        r = F(0) if rng.randrange(12) == 0 else rational(rng, 1, 8)
        return ("update", rational(rng, 0, 8), rational(rng, 0, 6), r)
    if roll < 8:
        return ("reset", rational(rng, 0, 6))
    while True:
        a, b, c = (rational(rng, 0, 6) for _ in range(3))
        d = rational(rng, 1, 6)
        if a * d >= b * c:
            return ("mobius", a, b, c, d)


def random_on(rng: Random, off: tuple) -> tuple:
    if off[0] == "update" and rng.randrange(4):
        return ("outage", off[1], off[2])
    return ("outage", rational(rng, 0, 8), rational(rng, 0, 6))


def random_instance(rng: Random, width: int) -> Instance:
    horizon = rng.randrange(1, 8)
    pool = [f"c{i}" for i in range(rng.randrange(1, 7))] + [None]
    layers = []
    for _ in range(horizon):
        layer = []
        for _ in range(rng.randrange(1, 2 * width + 2)):
            off = random_off(rng)
            cause = rng.choice(pool)
            layer.append((rng.randrange(width), rng.randrange(width), off,
                          random_on(rng, off) if cause else None, cause))
        layers.append(layer)
    initial = [None if width > 1 and rng.randrange(4) == 0 else rational(rng, 0, 6)
               for _ in range(width)]
    checks = [(rng.randrange(horizon + 1), rng.randrange(width), rational(rng, 0, 12))
              for _ in range(rng.randrange(1, 4))]
    return Instance(initial, layers, checks)


def kalman_chain(rng: Random) -> Instance:
    """One filter, time-varying parameters, causes recurring at scattered scans."""
    horizon = rng.randrange(3, 9)
    causes = [f"c{i}" for i in range(rng.randrange(1, 6))] + [None]
    layers = []
    for _ in range(horizon):
        g, q, r = rational(rng, 1, 6, 2), rational(rng, 0, 4, 2), rational(rng, 1, 4, 2)
        cause = rng.choice(causes)
        layers.append([(0, 0, ("update", g, q, r), ("outage", g, q) if cause else None,
                        cause)])
    checks = [(t, 0, rational(rng, 0, 8, 2)) for t in sorted(rng.sample(
        range(1, horizon + 1), rng.randrange(1, min(3, horizon) + 1)))]
    return Instance([rational(rng, 0, 4, 2)], layers, checks)


def merge_free(inst: Instance) -> bool:
    return all(len({s[1] for s in layer}) == len(layer) for layer in inst.layers)


# Mutants -------------------------------------------------------------------------------------

def chord(label: Mobius, dates: list[F]) -> MaxAffine:
    """The line through the label's values at the least and greatest visited dates."""
    if not dates:
        return MaxAffine(((F(0), label(F(0))),))
    low, high = min(dates), max(dates)
    if low == high:
        slope = (label.a * label.d - label.b * label.c) / (label.c * low + label.d) ** 2
    else:
        slope = (label(high) - label(low)) / (high - low)
    return MaxAffine(((slope, label(low) - slope * low),))


class Recorder:
    def __init__(self, label: Mobius, log: dict):
        self.label, self.log = label, log

    def __call__(self, x: F) -> F:
        self.log.setdefault(id(self.label), []).append(x)
        return self.label(x)


def envelope_mutant(inst: Instance, budget: int):
    """Exact forward pass, then the envelope backward pass on chord labels."""
    real = inst.problem()
    budget = min(budget, len(inst.causes))
    log: dict = {}

    def relabel(fn) -> LabelProblem:
        return LabelProblem(real.initial, tuple(tuple(
            mac.Dependency(d.tail, d.head, fn(d.label), d.group,
                           None if d.delayed is None else fn(d.delayed))
            for d in layer) for layer in real.layers), real.deadlines)

    recorded = relabel(lambda lab: Recorder(lab, log))
    arcs, source, sink = _arcs(recorded, True)
    scans, _, _ = _compile(arcs, source, sink)
    snapshots: dict = {}
    _forward(scans, source, sink, budget, snapshots=snapshots)
    lines = relabel(lambda lab: chord(lab, log.get(id(lab), [])))
    arcs, source, sink = _arcs(lines, True)
    scans, _, _ = _compile(arcs, source, sink)
    avoided, required, _ = _backward(scans, sink, budget, snapshots)
    return ({g: excess(o) for g, o in avoided.items()},
            {g: excess(o) for g, o in required.items()})


_IN_SCAN = [False]


class Flagged:
    """A label whose evaluation marks the next table update as a merge at a vertex."""

    def __init__(self, label: Mobius):
        self.label = label

    def __call__(self, x: F) -> F:
        _IN_SCAN[0] = True
        return self.label(x)


@contextmanager
def minimum_at_merges():
    original = mac._put

    def put(table, key, value, trace):
        current = table.get(key)
        if _IN_SCAN[0]:
            _IN_SCAN[0] = False
            if current is None or value < current.score:
                table[key] = mac._Label(value, trace)
        elif current is None or value > current.score:
            table[key] = mac._Label(value, trace)

    mac._put = put
    try:
        yield
    finally:
        mac._put = original


def min_merge_mutant(inst: Instance, budget: int) -> list:
    real = inst.problem()
    budget = min(budget, len(inst.causes))
    flagged = LabelProblem(real.initial, tuple(tuple(
        mac.Dependency(d.tail, d.head, Flagged(d.label), d.group,
                       None if d.delayed is None else Flagged(d.delayed))
        for d in layer) for layer in real.layers), real.deadlines)
    arcs, source, sink = _arcs(flagged, True)
    scans, _, _ = _compile(arcs, source, sink)
    with minimum_at_merges():
        exact = _forward(scans, source, sink, budget)
    return [excess(_best(exact, cap)) for cap in range(budget + 1)]


def occurrence_mutant(inst: Instance, budget: int) -> list:
    """Each outage occurrence becomes its own cause."""
    problem = inst.problem(rename=lambda g, t, i: f"{g}@{t}.{i}")
    return [excess(o) for o in analyze(problem, budget).best_by_budget]


# Targeted cases ------------------------------------------------------------------------------

def consecutive_blocks() -> int:
    """Remote estimation with jamming: received packets reset to P, jammed slots predict.

    With one cause per slot, a terminal checkpoint is worst with the last M slots jammed, and
    with a checkpoint at every slot the worst scenarios are exactly the M-slot blocks.
    """
    cases = 0
    for steady, g, q in ((F(1), F(1), F(1)), (F(1, 2), F(2), F(0)), (F(3), F(1, 2), F(2))):
        jam = ("outage", g, q)
        for horizon in range(2, 7):
            layers = [[(0, 0, ("reset", steady), jam, f"s{t}")]
                      for t in range(1, horizon + 1)]
            terminal = Instance([steady], layers, [(horizon, 0, F(0))])
            everywhere = Instance([steady], layers,
                                  [(t, 0, F(0)) for t in range(1, horizon + 1)])
            for jams in range(1, horizon):
                value = steady
                for _ in range(jams):
                    value = evaluate(jam, value)
                outcome = analyze(terminal.problem(), jams).best_by_budget[jams]
                check(outcome.excess == value, "terminal block value")
                check(outcome.witness().groups
                      == {f"s{t}" for t in range(horizon - jams + 1, horizon + 1)},
                      "terminal block is the last slots")
                peak = analyze(everywhere.problem(), jams).best_by_budget[jams]
                check(peak.excess == value, "peak block value")
                winners = {frozenset(s) for s in combinations(everywhere.causes, jams)
                           if everywhere.replay(set(s)) == value}
                blocks = {frozenset(f"s{t}" for t in range(start, start + jams))
                          for start in range(1, horizon - jams + 2)}
                check(winners == blocks, "worst scenarios are the consecutive blocks")
                cases += 1
    return cases


def targeted_mutants() -> None:
    """The smallest failures of the two structural mutants, quoted in the note."""
    # Three scans of p -> 2(p + 1)/(p + 3) from p = 1; outage p -> p + 1 at scan 1 (cause a)
    # or scan 2 (cause b); checkpoint after scan 3. The chord of the third label through its
    # visited dates 1 and 2 passes below its value at 6/5.
    noisy = ("update", F(1), F(1), F(2))
    jam = ("outage", F(1), F(1))
    tiny = Instance([F(1)], [[(0, 0, noisy, jam, "a")], [(0, 0, noisy, jam, "b")],
                             [(0, 0, noisy, None, None)]], [(3, 0, F(0))])
    values, split = tiny.brute(1)
    check(values == [1, F(6, 5)] and split == {"a": (F(6, 5), F(22, 21)),
                                               "b": (F(22, 21), F(6, 5))}, "tiny truth")
    avoided, required = envelope_mutant(tiny, 1)
    check(avoided["b"] == F(26, 25) and required["a"] == F(26, 25), "tiny envelope mutant")
    report = analyze(tiny.problem(), 1)
    check(excess(report.avoided["b"]) == F(22, 21), "tiny forced pass")
    # Two branches from p = 1, each with its own cause, met by a minimum at vertex 2.
    fork = Instance([F(1), F(1), None],
                    [[(0, 0, noisy, jam, "a"), (1, 1, noisy, jam, "b")],
                     [(0, 2, noisy, None, None), (1, 2, noisy, None, None)]],
                    [(2, 2, F(0))])
    truth, _ = fork.brute(1, merge=min)
    check(truth == [1, 1], "fork truth")
    check(min_merge_mutant(fork, 1) == [1, F(6, 5)], "fork minimum mutant")


def demo() -> None:
    report = analyze(example(), 3)
    check([excess(o) for o in report.best_by_budget] == [F(-3, 2), 1, F(17, 10), F(27, 14)],
          "demo profile")
    report = analyze(example(), 2)
    check({g: excess(o) for g, o in report.avoided.items()}
          == {"jammer": F(17, 10), "relay": 1, "storm": 1}, "demo ruled out")
    check({g: excess(o) for g, o in report.required.items()}
          == {"jammer": 1, "relay": F(17, 10), "storm": F(17, 10)}, "demo required")
    check(sorted(report.best_by_budget[1].witness().groups) == ["jammer"], "demo single")
    check(sorted(report.best_by_budget[2].witness().groups) == ["relay", "storm"], "demo pair")


def refusals() -> None:
    for bad in (lambda: Mobius(1, 2, 1, 1), lambda: Mobius(1, 0, 0, 0),
                lambda: Mobius(-1, 0, 0, 1), lambda: update(1, -1, 1)):
        try:
            bad()
            check(False, "accepted an invalid label")
        except ValueError:
            pass
    capped = LabelProblem((F(1),), ((mac.Dependency(0, 0, MaxAffine(((F(1), F(0)),)),),),),
                          (checkpoint(1, 0, 0),))
    try:
        analyze(capped, 1)
        check(False, "accepted a non-Mobius label")
    except ValueError:
        pass


def main() -> None:
    started = perf_counter()
    rng = Random(20151103)
    cases = [(random_instance(rng, 1), rng.randrange(5)) for _ in range(250)]
    cases += [(random_instance(rng, rng.randrange(2, 5)), rng.randrange(5)) for _ in range(300)]
    cases += [(kalman_chain(rng), rng.randrange(1, 5)) for _ in range(150)]
    comparisons = sum(compare(inst, budget) for inst, budget in cases)

    caught = {"envelope": 0, "minimum": 0, "occurrence": 0}
    tried = {"envelope": 0, "minimum": 0, "occurrence": 0}
    for inst, budget in cases:
        if not inst.causes or budget == 0:
            continue
        values, split = inst.brute(budget)
        if values[-1] is not None:
            tried["envelope"] += 1
            avoided, required = envelope_mutant(inst, budget)
            truth_off = {g: pair[0] for g, pair in split.items()}
            truth_on = {g: pair[1] for g, pair in split.items()}
            caught["envelope"] += (avoided, required) != (truth_off, truth_on)
        truth_min, _ = inst.brute(budget, merge=min)
        mutant = min_merge_mutant(inst, budget)
        if merge_free(inst):
            check(mutant == truth_min, "minimum mutant without merges")
        else:
            tried["minimum"] += 1
            caught["minimum"] += mutant != truth_min
        tried["occurrence"] += 1
        caught["occurrence"] += occurrence_mutant(inst, budget) != values
    for name in caught:
        check(caught[name] > 0, f"mutant {name} survived")

    blocks = consecutive_blocks()
    targeted_mutants()
    demo()
    refusals()
    elapsed = perf_counter() - started
    if failures:
        print(f"{len(failures)} mismatches; first: {failures[:5]}")
        sys.exit(1)
    print(f"{len(cases)} enumerated instances, {comparisons} exact value comparisons with "
          f"witnesses, {blocks} consecutive-block cases and the demo passed in {elapsed:.1f} s.")
    print("Mutants caught: " + ", ".join(
        f"{name} {caught[name]}/{tried[name]}" for name in caught) + ".")


if __name__ == "__main__":
    main()
