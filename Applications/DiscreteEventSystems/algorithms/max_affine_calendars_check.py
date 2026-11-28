"""Exact scenario enumeration against the max-affine calendar sweep.

Every allowed scenario is replayed through the synchronous recurrence with exact rationals,
and every returned witness is recomposed along its dependency chain. The script also
replays the three counterexamples of the note. It exits with status 1 on any mismatch.
"""

from __future__ import annotations

from fractions import Fraction
from itertools import combinations
from random import Random
import sys
from time import perf_counter

from delay_calendars import Deadline, TimingProblem
from delay_calendars import analyze as additive_analyze
from delay_calendars_check import random_problem as additive_problem
from max_affine_calendars import (
    Dependency, LabelProblem, MaxAffine, Outcome, analyze, example, label,
)

failures: list[str] = []


def check(condition: bool, message: str) -> None:
    if not condition:
        failures.append(message)


def act(lab: MaxAffine, x: Fraction) -> Fraction:
    """Independent evaluation of a label from its coefficients."""
    value = None
    for slope, shift in lab.pieces:
        candidate = Fraction(slope) * x + Fraction(shift)
        value = candidate if value is None or candidate > value else value
    if lab.cap is not None and value > lab.cap:
        value = Fraction(lab.cap)
    return value


def chosen(edge: Dependency, selected) -> MaxAffine:
    if edge.group in selected and edge.delayed is not None:
        return edge.delayed
    return edge.label


def groups(problem: LabelProblem) -> tuple[str, ...]:
    return tuple(sorted({e.group for layer in problem.layers for e in layer
                         if e.group is not None}))


def replay(problem: LabelProblem, selected) -> Fraction | None:
    """Synchronous recurrence: each date is the maximum over its incoming labels."""
    row = [None if x is None else Fraction(x) for x in problem.initial]
    states = [row]
    for layer in problem.layers:
        nxt: list[Fraction | None] = [None] * len(row)
        for edge in layer:
            incoming = states[-1][edge.tail]
            if incoming is None:
                continue
            value = act(chosen(edge, selected), incoming)
            if nxt[edge.head] is None or value > nxt[edge.head]:
                nxt[edge.head] = value
        states.append(nxt)
    values = [states[d.layer][d.vertex] - Fraction(d.due) for d in problem.deadlines
              if states[d.layer][d.vertex] is not None]
    return max(values, default=None)


def brute(problem: LabelProblem, budget: int):
    names = groups(problem)
    budget = min(budget, len(names))
    best: list[Fraction | None] = []
    split = {g: [None, None] for g in names}
    running = None
    for used in range(budget + 1):
        for subset in combinations(names, used):
            value = replay(problem, set(subset))
            if value is None:
                continue
            if running is None or value > running:
                running = value
            for g in names:
                old = split[g][g in subset]
                if old is None or value > old:
                    split[g][g in subset] = value
        best.append(running)
    return best, {g: tuple(pair) for g, pair in split.items()}


def verify_witness(problem: LabelProblem, cap: int, outcome: Outcome,
                   restriction: tuple[str, bool] | None = None) -> None:
    w = outcome.witness()
    check(w.groups <= set(groups(problem)) and len(w.groups) <= cap, "witness budget")
    if restriction is not None:
        check((restriction[0] in w.groups) == restriction[1], "witness restriction")
    current = w.release_vertex
    value = Fraction(problem.initial[current])
    for step, (layer, index) in enumerate(w.dependencies, 1):
        edge = problem.layers[layer - 1][index]
        check(step == layer and current == edge.tail, "witness chain")
        current = edge.head
        value = act(chosen(edge, w.groups), value)
    deadline = problem.deadlines[w.deadline_index]
    check((len(w.dependencies), current) == (deadline.layer, deadline.vertex), "witness end")
    check(value - Fraction(deadline.due) == outcome.excess, "witness value")
    check(replay(problem, w.groups) == outcome.excess, "witness scenario value")


def excess(outcome: Outcome | None) -> Fraction | None:
    return None if outcome is None else outcome.excess


def compare(problem: LabelProblem, cap: int) -> int:
    values, split = brute(problem, cap)
    capped = any(lab is not None and lab.cap is not None
                 for layer in problem.layers for e in layer for lab in (e.label, e.delayed))
    count = 0
    for method in (("forced",) if capped else ("envelope", "forced")):
        for cluster in (True, False):
            report = analyze(problem, cap, cluster=cluster, method=method)
            check([excess(o) for o in report.best_by_budget] == values,
                  f"budget profile ({method}, cluster={cluster})")
            for budget, outcome in enumerate(report.best_by_budget):
                if outcome is not None:
                    verify_witness(problem, budget, outcome)
            check(report.avoided.keys() == report.required.keys() == split.keys(), "groups")
            for g, (off, on) in split.items():
                for flag, expected, outcome in ((False, off, report.avoided.get(g)),
                                                (True, on, report.required.get(g))):
                    check(excess(outcome) == expected, f"restriction {g}={flag} ({method})")
                    if outcome is not None:
                        verify_witness(problem, len(values) - 1, outcome, (g, flag))
            count += len(values) + 2 * len(split)
    return count


def random_label(rng: Random, caps: bool) -> MaxAffine:
    slopes = (Fraction(0), Fraction(1, 2), Fraction(1), Fraction(1), Fraction(3, 2), Fraction(2))
    pieces = tuple((rng.choice(slopes), Fraction(rng.randrange(-12, 13), rng.randrange(1, 4)))
                   for _ in range(rng.randrange(1, 4)))
    cap = Fraction(rng.randrange(-4, 16), 2) if caps and rng.randrange(3) == 0 else None
    return MaxAffine(pieces, cap)


def random_problem(rng: Random, caps: bool) -> LabelProblem:
    n = rng.randrange(1, 5)
    horizon = rng.randrange(7)
    pool = [str(i) for i in range(rng.randrange(8))] + [None, None]
    layers = []
    for _ in range(horizon):
        edges = []
        for _ in range(rng.randrange(1, 2 * n + 2)):
            group = rng.choice(pool)
            delayed = random_label(rng, caps) if group is not None else None
            edges.append(Dependency(rng.randrange(n), rng.randrange(n),
                                    random_label(rng, caps), group, delayed))
        layers.append(tuple(edges))
    deadlines = tuple(Deadline(rng.randrange(horizon + 1), rng.randrange(n),
                               Fraction(rng.randrange(-10, 20), rng.randrange(1, 4)))
                      for _ in range(rng.randrange(1, 6)))
    initial = tuple(None if rng.randrange(4) == 0 else Fraction(rng.randrange(-4, 8), 2)
                    for _ in range(n))
    return LabelProblem(initial, tuple(layers), deadlines)


def storage_problem(rng: Random, upper: bool) -> LabelProblem:
    """Retention-and-service storage stages x -> max(0, a x + b), optionally capped."""
    n = rng.randrange(1, 4)
    layers = []
    for _ in range(rng.randrange(1, 7)):
        edges = []
        for _ in range(rng.randrange(1, 2 * n + 1)):
            a = Fraction(rng.randrange(0, 5), 4)
            b = Fraction(rng.randrange(-6, 4))
            cap = Fraction(rng.randrange(2, 10)) if upper else None
            group = rng.choice([None, "a", "b", "c", "d", "e"])
            delayed = None if group is None else label(a, b + rng.randrange(1, 8), 0, cap)
            edges.append(Dependency(rng.randrange(n), rng.randrange(n),
                                    label(a, b, 0, cap), group, delayed))
        layers.append(tuple(edges))
    horizon = len(layers)
    deadlines = (Deadline(horizon, rng.randrange(n), Fraction(rng.randrange(0, 6))),
                 Deadline(rng.randrange(horizon + 1), rng.randrange(n), Fraction(2)))
    return LabelProblem(tuple(Fraction(rng.randrange(0, 5)) for _ in range(n)),
                        tuple(layers), deadlines)


def embed(problem: TimingProblem) -> LabelProblem:
    """Unit-slope translations reproduce the additive calendars exactly."""
    return LabelProblem(problem.initial, tuple(
        tuple(Dependency(e.tail, e.head, label(1, e.nominal), e.group,
                         None if e.group is None else label(1, Fraction(e.nominal) + e.extra))
              for e in layer)
        for layer in problem.layers), problem.deadlines)


def unchecked(*pieces) -> MaxAffine:
    """A label that skips the slope test, used only to exhibit the failure."""
    lab = object.__new__(MaxAffine)
    object.__setattr__(lab, "pieces", tuple((Fraction(s), Fraction(b)) for s, b in pieces))
    object.__setattr__(lab, "cap", None)
    return lab


def counterexamples() -> None:
    # Negative slope: both closed groups share the count-one state, which keeps only the
    # larger date 2 although the final map x -> -x prefers the smaller date 1.
    flip = LabelProblem((3,), (
        (Dependency(0, 0, label(), "g1", label(1, -1)),),
        (Dependency(0, 0, label(), "g2", label(1, -2)),),
        (Dependency(0, 0, unchecked((-1, 0))),),
    ), (Deadline(3, 0, 0),))
    truth, _ = brute(flip, 1)
    sweep = analyze(flip, 1, method="forced")
    check(truth == [-3, -1], "negative-slope truth")
    check([excess(o) for o in sweep.best_by_budget] == [-3, -2], "negative-slope sweep")

    # Minimum at a merge: per-branch worst cases at the same count share no scenario.
    def branch(g: str, selected) -> int:
        return 5 if g in selected else 0
    min_truth = max(min(branch("g1", s), branch("g2", s))
                    for s in (set(), {"g1"}, {"g2"}))
    state_rule = min(max(branch("g1", s) for s in ({"g1"}, {"g2"})),
                     max(branch("g2", s) for s in ({"g1"}, {"g2"})))
    check((min_truth, state_rule) == (0, 5), "minimum merge")

    # Caps: the forward sweep stays exact, but the suffix x -> min(5, x) is not convex.
    capped = LabelProblem((0,), (
        (Dependency(0, 0, label(1, 1), "g", label(1, 4)),),
        (Dependency(0, 0, label(1, 0, cap=5), "h", label(1, 3, cap=5)),),
    ), (Deadline(2, 0, 4),))
    check([excess(o) for o in analyze(capped, 2).best_by_budget] == brute(capped, 2)[0],
          "capped profile")
    suffix = label(1, 0, cap=5)
    check(act(suffix, Fraction(5)) > (act(suffix, Fraction(0)) + act(suffix, Fraction(10))) / 2,
          "cap nonconvexity")
    try:
        analyze(capped, 2, method="envelope")
        check(False, "envelope pass accepted a cap")
    except ValueError:
        pass


def main() -> None:
    started = perf_counter()
    rng = Random(40961)
    cases = [(example(), cap) for cap in range(4)]
    cases += [(random_problem(rng, False), rng.randrange(6)) for _ in range(300)]
    cases += [(random_problem(rng, True), rng.randrange(6)) for _ in range(150)]
    cases += [(storage_problem(rng, False), rng.randrange(6)) for _ in range(100)]
    cases += [(storage_problem(rng, True), rng.randrange(6)) for _ in range(100)]
    checks = sum(compare(problem, cap) for problem, cap in cases)

    embedded = 0
    for _ in range(150):
        problem, cap = additive_problem(rng), rng.randrange(6)
        ours = analyze(embed(problem), cap)
        theirs = additive_analyze(problem, cap)
        check([excess(o) for o in ours.best_by_budget]
              == [excess(o) for o in theirs.best_by_budget], "embedding profile")
        check({g: excess(o) for g, o in ours.avoided.items()}
              == {g: excess(o) for g, o in theirs.avoided.items()}, "embedding avoided")
        check({g: excess(o) for g, o in ours.required.items()}
              == {g: excess(o) for g, o in theirs.required.items()}, "embedding required")
        check(ours.envelope_size <= 1, "unit slopes give single-line suffix summaries")
        embedded += 1

    counterexamples()
    elapsed = perf_counter() - started
    if failures:
        print(f"{len(failures)} mismatches; first: {failures[:5]}")
        sys.exit(1)
    print(f"{len(cases)} enumerated instances, {checks} exact value comparisons with witnesses, "
          f"{embedded} additive embeddings and 3 counterexamples passed in {elapsed:.1f} s.")


if __name__ == "__main__":
    main()
