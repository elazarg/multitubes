#!/usr/bin/env python3
"""Independent check of stable_equilibrium.py.

Every finite fixed point of each random network is enumerated through mobius_fixed_levels
(generators and downsets) and confirmed by substitution in 60-digit decimals. Each one is then
classified twice without the solver: by the largest slope product over the simple cycles of
edges tight at it, enumerated in decimals, and by iterating x <- B(x) in 60-digit decimals from
perturbations of size 1e-12. The checker compares both with the solver's exact multiplier test,
checks the multiplier bound on every tight simple cycle through a positive value, checks that no
finite fixed point other than the greatest is stable (or even degenerate), and that the
zero-set test predicts the class of the greatest. Three broken variants of the solver must be
caught. Exits non-zero on any mismatch.
"""

from __future__ import annotations

import random
import sys
import time
from collections import Counter
from decimal import Decimal, getcontext
from fractions import Fraction as F

import max_coupled_networks as mcn
import mobius_fixed_levels as mfl
import stable_equilibrium as se

getcontext().prec = 60
EPSILON = Decimal(10) ** -40
FAILURES: list[str] = []


def fail(message: str) -> None:
    FAILURES.append(message)
    print(f"MISMATCH: {message}")


def dec(value: F) -> Decimal:
    return Decimal(value.numerator) / Decimal(value.denominator)


def value_of(x: mcn.Number) -> Decimal:
    if x is mcn.INF:
        return Decimal("Infinity")
    return dec(x.p) + (dec(x.q) * dec(x.r).sqrt() if x.q else 0)


def coefficients(mapping: mcn.Mobius) -> tuple[Decimal, Decimal, Decimal, Decimal]:
    return dec(mapping.a), dec(mapping.b), dec(mapping.c), dec(mapping.d)


def apply(mapping: mcn.Mobius, x: Decimal) -> Decimal:
    a, b, c, d = coefficients(mapping)
    return (a * x + b) / (c * x + d)


def bellman(net: mfl.Network, x: list[Decimal]) -> list[Decimal]:
    out = []
    for v in range(len(x)):
        best = value_of(net.floors[v])
        for index in net.incoming[v]:
            edge = net.edges[index]
            best = max(best, apply(edge.mapping, x[edge.source]))
        out.append(best)
    return out


def simple_cycles(n: int, arcs: list[tuple]) -> list[list[int]]:
    """Each simple cycle once, as arc positions, rooted at its least vertex."""
    out = []
    for base in range(n):
        stack = [(base, [], {base})]
        while stack:
            v, path, seen = stack.pop()
            for k, (s, t, *_) in enumerate(arcs):
                if s != v:
                    continue
                if t == base:
                    out.append(path + [k])
                elif t not in seen and t > base:
                    stack.append((t, path + [k], seen | {t}))
    return out


def verdict(worst: Decimal) -> str:
    return "stable" if worst < 1 - EPSILON else "unstable" if worst > 1 + EPSILON else \
        "degenerate"


def classify(net: mfl.Network, y: list[Decimal], stats: Counter) -> str:
    """Largest slope product over tight simple cycles, in decimals. Also checks the multiplier
    bound: below one on every simple cycle through a positive value, tight or not (rays being
    excluded), so that the verdict is the same over all edges."""
    arcs = []
    for e in net.edges:
        a, b, c, d = coefficients(e.mapping)
        tight = abs(apply(e.mapping, y[e.source]) - y[e.target]) <= EPSILON * (1 + y[e.target])
        arcs.append((e.source, e.target, (a * d - b * c) / (c * y[e.source] + d) ** 2, tight))
    worst = worst_all = Decimal(0)
    for cycle in simple_cycles(len(y), arcs):
        product = Decimal(1)
        for k in cycle:
            product *= arcs[k][2]
        tight = all(arcs[k][3] for k in cycle)
        worst_all = max(worst_all, product)
        if tight:
            worst = max(worst, product)
        if any(y[arcs[k][0]] > 0 for k in cycle):
            stats[f"{'tight' if tight else 'other'} simple cycles through a positive value"] += 1
            if product > 1 - EPSILON:
                fail(f"multiplier bound: cycle through a positive value with slope product "
                     f"{product:.6g}")
        elif tight:
            stats["tight simple cycles inside the zero set"] += 1
        else:
            fail("a cycle inside the zero set with an edge that is not tight")
    if verdict(worst) != verdict(worst_all):
        fail("the verdict over all edges differs from the verdict over tight edges")
    return verdict(worst)


def simulate(net: mfl.Network, y: list[Decimal], rng: random.Random) -> str:
    """'returns' if every perturbation comes back, 'escapes' if one moves away."""
    n = len(y)
    eps = Decimal(10) ** -12
    for trial in range(6):
        signs = ([1] * n if trial == 0 else [-1] * n if trial == 1 else
                 [rng.choice([-1, 0, 1]) for _ in range(n)])
        x = [max(Decimal(0), y[v] + eps * signs[v]) for v in range(n)]
        for _ in range(3000):
            x = bellman(net, x)
            distance = max(abs(x[v] - y[v]) for v in range(n))
            if distance > Decimal(10) ** -4:
                return "escapes"
            if distance < Decimal(10) ** -30:
                break
        else:
            return "undetermined"
    return "returns"


def random_network(rng: random.Random) -> mfl.Network:
    n = rng.randint(2, 5)
    edges = []
    for i in range(rng.randint(n, n + 4)):
        s, t = rng.randrange(n), rng.randrange(n)
        roll = rng.random()
        if roll < 0.55:  # Zero-preserving: a y / (c y + 1), growing when a > 1.
            mapping = mcn.Mobius.make(F(rng.randint(1, 5), rng.randint(1, 3)), 0,
                                      F(rng.randint(0, 3), rng.randint(1, 3)), 1)
        elif roll < 0.6:  # Gain exactly one at 0.
            mapping = mcn.Mobius.make(1, 0, F(rng.randint(1, 3), rng.randint(1, 3)), 1)
        elif roll < 0.63:
            mapping = mcn.Mobius.make(0, 0, 0, 1)
        else:
            a, b = F(rng.randint(0, 4), rng.randint(1, 3)), F(rng.randint(1, 4), rng.randint(1, 3))
            c = F(rng.randint(0, 3), rng.randint(1, 3))
            if a < b * c:
                a = b * c + F(rng.randint(0, 2), 3)
            mapping = mcn.Mobius.make(a, b, c, 1)
        edges.append(mcn.Edge(s, t, mapping, f"e{i}"))
    floors = [mcn.Surd(F(0)) if rng.random() < 0.7 else mcn.Surd(F(rng.randint(1, 4), 2))
              for _ in range(n)]
    return mfl.Network([f"v{i}" for i in range(n)], edges, floors,
                       [mfl.Frame(F(0), None) for _ in range(n)])


def dormant_loops(rng: random.Random) -> mfl.Network:
    """Several dormant loops of zero-preserving maps, weakly linked, with zero floors: many
    finite fixed points. Some loops lack a capacity (runaway) or have gain exactly one."""
    size, edges = 0, []
    for _ in range(rng.randint(2, 4)):
        members = list(range(size, size + rng.randint(1, 2)))
        size += len(members)
        roll = rng.random()
        for i, v in enumerate(members):
            if roll < 0.08:
                a, c = F(1), F(1, rng.randint(2, 6))  # Gain exactly one, with a capacity.
            else:
                a = F(rng.randint(3, 8), rng.randint(2, 3))
                c = F(0) if roll > 0.9 else F(1, rng.randint(5, 30))
            edges.append(mcn.Edge(v, members[(i + 1) % len(members)],
                                  mcn.Mobius.make(a, 0, c, 1), f"e{len(edges)}"))
    for _ in range(rng.randint(0, 3)):
        edges.append(mcn.Edge(rng.randrange(size), rng.randrange(size),
                              mcn.Mobius.make(F(rng.randint(1, 3), 4), 0, F(1, 10), 1),
                              f"e{len(edges)}"))
    return mfl.Network([f"v{i}" for i in range(size)], edges, [mcn.Surd(F(0))] * size,
                       [mfl.Frame(F(0), None) for _ in range(size)])


def random_beliefs(rng: random.Random) -> tuple[mfl.Network, dict]:
    """Probabilities in [0, 1] with likelihood-ratio updates, forgetting and relays."""
    n = rng.randint(2, 4)
    names = [f"p{i}" for i in range(n)]
    edges = []
    for i in range(rng.randint(n, n + 3)):
        s, t = rng.choice(names), rng.choice(names)
        roll = rng.random()
        spec = ({"bayes": [F(rng.randint(1, 8), rng.randint(1, 4))]} if roll < 0.5 else
                {"map": [F(rng.randint(1, 9), 10), 0, 0, 1]} if roll < 0.8 else
                {"flip": [F(rng.randint(1, 4), 10)]})
        edges.append({"id": f"e{i}", "source": s, "target": t,
                      **{k: [str(x) for x in v] for k, v in spec.items()}})
    request = {"vertices": names, "intervals": {name: [0, 1] for name in names},
               "floors": {name: str(F(rng.randint(1, 3), 10)) for name in names
                          if rng.random() < 0.3},
               "edges": edges}
    return mfl.Network.from_json(request), request


def check(net: mfl.Network, rng: random.Random, stats: Counter,
          request: dict | None = None) -> None:
    structure = mfl.analyze(net)
    result = se.analyze(net)
    if result.status == "no finite fixed point":
        stats["networks without a finite fixed point"] += 1
        if all(v is not mcn.INF for v in structure.least.values):
            fail("finite least fixed point reported as none")
        return
    if result.status == "continuum":
        stats["networks with a continuum (selection not claimed)"] += 1
        return
    points = []
    for downset in structure.downsets():
        p = structure.point_of(downset)
        if all(v is not mcn.INF for v in p):
            points.append(p)
    stats["networks"] += 1
    stats[f"networks with {min(len(points), 4)}{'+' if len(points) >= 4 else ''} finite "
          "fixed points"] += 1
    greatest = points[0]
    for p in points[1:]:
        greatest = mfl.join(greatest, p)
    if not mfl.same(greatest, result.candidate.values):
        fail(f"greatest finite fixed point differs: {[str(v) for v in result.candidate.values]}")
    classes = {}
    for p in points:
        y = [value_of(v) for v in p]
        if max(abs(a - b) for a, b in zip(bellman(net, y), y)) > Decimal(10) ** -50:
            fail(f"listed point is not a fixed point: {[str(v) for v in p]}")
        expected = classify(net, y, stats)
        classes[tuple(map(str, p))] = expected
        stats["finite fixed points"] += 1
        stats[f"finite fixed points: {expected}"] += 1
        found = se.multiplier_test(net, p).status
        if found != expected:
            fail(f"multiplier test {found}, cycles {expected}: {[str(v) for v in p]}")
        if se.zero_set_test(net, p).status != expected:
            fail(f"zero-set test differs from the cycles ({expected}): {[str(v) for v in p]}")
        if expected != "degenerate":
            outcome = simulate(net, y, rng)
            if outcome == "undetermined":
                stats["simulations undetermined"] += 1
            elif (outcome == "returns") != (expected == "stable"):
                fail(f"simulation {outcome} at a {expected} point {[str(v) for v in p]}")
            else:
                stats["simulations agreeing"] += 1
        is_greatest = mfl.same(p, greatest)
        if not is_greatest and expected != "unstable":
            fail(f"a {expected} finite fixed point below the greatest: {[str(v) for v in p]}")
        if se.multiplier_test(net, p, slopes_at_point=False).status != expected:
            stats["mutant caught: slopes at 0"] += 1
        if se.zero_set_test(net, p, degenerate=False).status != expected:
            stats["mutant caught: no degenerate case"] += 1
    top = classes[tuple(map(str, greatest))]
    stats[f"greatest finite fixed point: {top}"] += 1
    if result.selection.status != top or result.candidate.verdict.status != top:
        fail(f"selection test {result.selection.status}, multiplier test "
             f"{result.candidate.verdict.status}, cycles {top}")
    mutant = se.analyze(net, least_candidate=True)
    if not mfl.same(mutant.candidate.values, greatest) or mutant.selection.status != top:
        stats["mutant caught: least candidate"] += 1
    if request is not None:  # Classify rational points given in original coordinates.
        for p in points:
            shown = mfl.vector_report(net, p)
            if all("sqrt" not in entry["exact"] for entry in shown.values()):
                given = dict(request, point={k: v["exact"] for k, v in shown.items()})
                found = se.report(net, result, 0, given["point"])["point"]["class"]
                stats["points classified from original coordinates"] += 1
                if found != classes[tuple(map(str, p))]:
                    fail(f"point given in original coordinates classified {found}")


def targeted(rng: random.Random, stats: Counter) -> None:
    for name, request in se.DEMOS.items():
        check(mfl.Network.from_json(request), rng, stats, request)
    # A tight cycle through a zero value need not consist of zero-preserving edges: the zero map.
    request = {"edges": [{"id": "up", "source": "c", "target": "w", "map": [1, 1, 0, 1]},
                         {"id": "reset", "source": "w", "target": "c", "map": [0, 0, 0, 1]}]}
    net = mfl.Network.from_json(request)
    check(net, rng, stats, request)
    if se.multiplier_test(net, mfl.analyze(net).least.values).status != "stable":
        fail("zero-map cycle")
    # Gain exactly one at 0 with a capacity: degenerate.
    request = {"edges": [{"id": "loop", "source": "u", "target": "u", "map": [1, 0, 1, 1]}]}
    net = mfl.Network.from_json(request)
    if se.analyze(net).candidate.verdict.status != "degenerate":
        fail("y/(y+1) at 0 should be degenerate")
    # A lossless identity cycle with a positive floor: a continuum, no selection claim.
    lossless = se.analyze(mfl.Network.from_json(mfl.DEMOS["lossless"]))
    if lossless.status != "continuum" or lossless.selection is not None:
        fail("lossless demo should be a continuum without a selection verdict")


def main() -> None:
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    rng = random.Random(20261128)
    started = time.perf_counter()
    stats: Counter = Counter()
    targeted(rng, stats)
    quick = "--quick" in sys.argv
    for _ in range(600 if quick else 3000):
        check(random_network(rng), rng, stats)
    for _ in range(300 if quick else 1500):
        check(dormant_loops(rng), rng, stats)
    for _ in range(150 if quick else 600):
        net, request = random_beliefs(rng)
        check(net, rng, stats, request)
    print(f"Checked in {time.perf_counter() - started:.1f}s:")
    for key in sorted(stats):
        print(f"  {key}: {stats[key]}")
    for name in ("slopes at 0", "no degenerate case", "least candidate"):
        if stats[f"mutant caught: {name}"] == 0:
            fail(f"broken variant '{name}' was not caught")
    if FAILURES:
        print(f"{len(FAILURES)} mismatches")
        sys.exit(1)
    print("All checks passed.")


if __name__ == "__main__":
    main()
