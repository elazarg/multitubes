#!/usr/bin/env python3
"""Independent check of least_radius.py.

Ground truth for the least radius is the lasso formula with thresholds, evaluated by brute force:
the positivity support by its own graph search, every simple cycle read from every base with its
clamped affine composite min(M, A y + B) and threshold, and every simple path from a seed. On
uncapped instances the policy iteration of max_coupled_networks gives a second, unrelated solver.
Every radius is substituted into the demands. Every worst-case execution certificate is replayed
from the input data alone: the seed is recomputed and its soundness conditions are checked (a
positive offset or contraction, or an activating entry walk, or an uncapped amplifying cycle),
the switching path is followed law by law, and its value must equal the radius exactly. The
contraction verdict is compared with brute force over simple cycles, and a returned gauge is
checked inequality by inequality. Three broken variants must be caught. Exits non-zero on any
mismatch.
"""

from __future__ import annotations

import random
import sys
import time
from collections import Counter
from fractions import Fraction as F

import least_radius as lr
import max_coupled_networks as mcn
import strongly_polynomial_networks as spn

INF = mcn.INF
FAILURES: list[str] = []
COUNTS: Counter[str] = Counter()


def fail(message: str) -> None:
    FAILURES.append(message)
    print(f"MISMATCH: {message}")


# ------------------------------------------------------------------------ own arithmetic

def le(a, b) -> bool:
    return b is INF or (a is not INF and a <= b)


def mx(a, b):
    return a if le(b, a) else b


def mn(a, b):
    return a if le(a, b) else b


def apply(law, y):
    """law = (source, target, gain, offset, cap) applied to y in [0, oo]."""
    _, _, gain, offset, cap = law
    if y is INF:
        value = offset if gain == 0 else INF
    else:
        value = gain * y + offset
    return value if cap is None else mn(cap, value)


def walk_value(laws, walk, y):
    for index in walk:
        y = apply(laws[index], y)
    return y


def compose(laws, walk):
    """(A, B, M) of a walk by composing clamped affine maps directly."""
    a, b, m = F(1), F(0), INF
    for index in walk:
        _, _, gain, offset, cap = laws[index]
        through = offset if gain == 0 else (INF if m is INF else gain * m + offset)
        m = mn(through, INF if cap is None else cap)
        a, b = gain * a, gain * b + offset
    return a, b, m


def threshold(a, b, m):
    """inf{t > 0 : min(m, a t + b) <= t}, found from the two pieces separately."""
    if a < 1:
        free = b / (1 - a)
    elif b == 0 and a == 1:
        free = F(0)
    else:
        free = INF
    return mn(m, free)


def parse(request):
    modes = list(request.get("modes", []))
    for t in request["transitions"]:
        for end in (t["source"], t["target"]):
            if end not in modes:
                modes.append(end)
    pos = {name: i for i, name in enumerate(modes)}
    floors = [F(0)] * len(modes)
    for name, value in request.get("floors", {}).items():
        floors[pos[name]] = F(value)
    saturation = {pos[k]: F(v) for k, v in request.get("saturation", {}).items()}
    laws = []
    for t in request["transitions"]:
        target = pos[t["target"]]
        cap = None if t.get("cap") is None else F(t["cap"])
        if target in saturation:
            cap = saturation[target] if cap is None else min(cap, saturation[target])
        laws.append((pos[t["source"]], target, F(t.get("gain", 0)), F(t.get("offset", 0)), cap))
    return modes, floors, laws


def simple_paths(n, laws, start):
    """(end, walk) for every walk from start visiting pairwise distinct modes."""
    out = [[] for _ in range(n)]
    for i, (s, _, _, _, _) in enumerate(laws):
        out[s].append(i)
    stack = [(start, [], {start})]
    while stack:
        vertex, walk, seen = stack.pop()
        yield vertex, walk
        for i in out[vertex]:
            target = laws[i][1]
            if target not in seen:
                stack.append((target, walk + [i], seen | {target}))


def simple_cycles(n, laws, base):
    for end, walk in simple_paths(n, laws, base):
        for i, (s, t, _, _, _) in enumerate(laws):
            if s == end and t == base:
                yield walk + [i]


def positive_support(n, floors, laws):
    positive = [f > 0 for f in floors]
    for s, t, gain, offset, cap in laws:
        if apply((s, t, gain, offset, cap), F(0)) > 0:
            positive[t] = True
    changed = True
    while changed:
        changed = False
        for s, t, gain, offset, cap in laws:
            if positive[s] and not positive[t] and apply((s, t, gain, offset, cap), F(1)) > 0:
                positive[t] = changed = True
    return positive


def lasso_radius(n, floors, laws):
    """The lasso formula with thresholds (T3), by brute force."""
    positive = positive_support(n, floors, laws)
    seeds = []
    for u in range(n):
        seed = floors[u]
        if positive[u]:
            for cycle in simple_cycles(n, laws, u):
                seed = mx(seed, threshold(*compose(laws, cycle)))
        seeds.append(seed)
    radius = [F(0)] * n
    for u in range(n):
        for end, walk in simple_paths(n, laws, u):
            radius[end] = mx(radius[end], walk_value(laws, walk, seeds[u]))
    return radius


def bellman(n, floors, laws, x):
    y = list(floors)
    for law in laws:
        y[law[1]] = mx(y[law[1]], apply(law, x[law[0]]))
    return y


def is_walk(laws, walk, start, end):
    vertex = start
    for index in walk:
        if laws[index][0] != vertex:
            return False
        vertex = laws[index][1]
    return vertex == end


# ------------------------------------------------------------------- certificate replay

def check_entry(floors, laws, entry, base) -> tuple[bool, object]:
    """An entry walk forces r_base > 0: it starts positive and keeps positivity."""
    if not entry:
        return floors[base] > 0, floors[base]
    first = laws[entry[0]]
    start = floors[first[0]]
    if not is_walk(laws, entry, first[0], base):
        return False, None
    if start == 0 and apply(first, F(0)) == 0:
        return False, None
    for index in entry[1:]:
        if apply(laws[index], F(1)) == 0:
            return False, None
    value = walk_value(laws, entry, start)
    return value is INF or value > 0, value


def check_certificate(name, modes, floors, laws, radius, certificates, v) -> bool:
    c = certificates[v]
    path_ok = is_walk(laws, c.path, c.root, v)
    visited = [c.root] + [laws[i][1] for i in c.path]
    if not path_ok or len(set(visited)) != len(visited):
        fail(f"{name}: path of {modes[v]} is not a switching path with distinct modes")
        return False
    if c.kind == "floor":
        seed, sound = floors[c.root], True
    elif c.kind == "reset":
        law = laws[c.reset]
        seed = apply(law, F(0))
        sound = law[2] == 0 and law[1] == c.root
    elif c.kind in ("cycle", "unbounded"):
        if not is_walk(laws, c.cycle, c.root, c.root):
            fail(f"{name}: cycle of {modes[v]} is not closed at its seed mode")
            return False
        a, b, m = compose(laws, c.cycle)
        seed = threshold(a, b, m)
        sound = True
        start = floors[c.root]
        if b == 0 and (seed is INF or seed > 0):  # Activation needs a positive radius.
            sound, start = check_entry(floors, laws, c.entry or [], c.root)
            if c.entry is None:
                sound = False
        if c.kind == "unbounded":
            sound = sound and seed is INF and m is INF and all(
                laws[i][2] > 0 and laws[i][4] is None for i in c.path)
        if c.laps is not None and seed is not INF:
            value, reached = start, None
            for lap in range(1, c.laps + 1):
                value = walk_value(laws, c.cycle, value)
                if value == seed:
                    reached = lap
                    break
            if reached != c.laps:
                fail(f"{name}: {modes[v]} cycle does not reach its seed in {c.laps} laps")
                return False
        COUNTS[f"certificates: {c.kind}" + (" (activated)" if c.entry is not None else "")] += 1
    elif c.kind == "via unbounded":
        root = certificates[c.root]
        seed = INF
        sound = radius[c.root] is INF and root.kind == "unbounded" and c.root == root.mode
        sound = sound and check_certificate(name, modes, floors, laws, radius, certificates,
                                            c.root)
    else:
        fail(f"{name}: unknown certificate kind {c.kind}")
        return False
    if c.kind in ("floor", "reset", "via unbounded"):
        COUNTS[f"certificates: {c.kind}"] += 1
    if not sound:
        fail(f"{name}: unsound seed for {modes[v]} ({c.kind})")
        return False
    value = walk_value(laws, c.path, seed)
    if value != radius[v] or (seed is not INF and c.seed != seed) or (
            seed is INF and c.seed is not INF):
        fail(f"{name}: certificate of {modes[v]} gives {value}, radius {radius[v]}")
        return False
    return True


def check_contraction(name, n, laws, verdict) -> bool:
    worst = max((cycle_gain(laws, c) for u in range(n) for c in simple_cycles(n, laws, u)),
                default=F(0))
    if verdict.holds:
        g, rate = verdict.gauge, verdict.rate
        ok = (all(x > 0 for x in g) and rate < 1 and all(
            gain * g[s] <= rate * g[t] for s, t, gain, _, _ in laws))
        if not ok:
            fail(f"{name}: the gauge does not have normalized rate below one")
            return False
        if worst >= 1:
            fail(f"{name}: a gauge was returned but a simple cycle has gain {worst}")
            return False
        COUNTS["contraction holds"] += 1
        return True
    cycle = verdict.cycle
    if not cycle or not is_walk(laws, cycle, laws[cycle[0]][0], laws[cycle[0]][0]) or \
            cycle_gain(laws, cycle) < 1 or cycle_gain(laws, cycle) != verdict.cycle_gain:
        fail(f"{name}: the reported cycle does not have gain product at least one")
        return False
    if worst < 1:
        fail(f"{name}: contraction refused although every simple cycle contracts")
        return False
    COUNTS["contraction fails" + (" (gain exactly 1)" if verdict.cycle_gain == 1 else "")] += 1
    return True


def cycle_gain(laws, cycle):
    product = F(1)
    for index in cycle:
        product *= laws[index][2]
    return product


# ------------------------------------------------------------------------------ instances

GAINS = [F(0), F(1, 4), F(1, 2), F(2, 3), F(1), F(1), F(3, 2), F(2), F(3)]
OFFSETS = [F(0), F(0), F(0), F(1, 2), F(1), F(2)]
CAPS = [F(0), F(1), F(3), F(5), F(15, 2)]


def random_instance(rng: random.Random, n_max=5, m_max=9, contracting=False):
    n = rng.randint(1, n_max)
    modes = [f"m{i}" for i in range(n)]
    transitions = []
    for k in range(rng.randint(1, m_max)):
        gain = rng.choice(GAINS[:6] if contracting else GAINS)
        t = {"id": f"e{k}", "source": rng.choice(modes), "target": rng.choice(modes),
             "gain": str(gain), "offset": str(rng.choice(OFFSETS))}
        if rng.random() < 0.3:
            t["cap"] = str(rng.choice(CAPS))
        transitions.append(t)
    floors = {m: str(rng.choice([F(0), F(1, 2), F(1), F(2)])) for m in modes
              if rng.random() < 0.4}
    request = {"modes": modes, "transitions": transitions, "floors": floors}
    if rng.random() < 0.2:
        request["saturation"] = {rng.choice(modes): str(rng.choice(CAPS[1:]))}
    return request


def neutral_instance(rng: random.Random):
    """Identity transitions around a cycle, entered from a floor: naive tracing fails here."""
    k = rng.randint(2, 4)
    ring = [f"r{i}" for i in range(k)]
    transitions = [{"id": f"id{i}", "source": ring[(i + 1) % k], "target": ring[i], "gain": 1}
                   for i in range(k)]
    transitions.append({"id": "entry", "source": "f", "target": rng.choice(ring),
                        "gain": str(rng.choice([F(1, 2), F(1), F(2)])), "offset": "1"})
    if rng.random() < 0.5:
        transitions.append({"id": "leak", "source": rng.choice(ring), "target": "g",
                            "gain": "1/2", "offset": str(rng.choice(OFFSETS))})
    return {"modes": ring + ["f"], "floors": {"f": str(rng.randint(1, 3))},
            "transitions": transitions}


def run(name, request, mutants: Counter) -> None:
    modes, floors, laws = parse(request)
    n = len(modes)
    comparison = lr.Comparison.from_json(request)
    radius = lr.least_radius(comparison)
    truth = lasso_radius(n, floors, laws)
    if radius != truth:
        fail(f"{name}: radius {radius} but the lasso formula gives {truth}")
        return
    if bellman(n, floors, laws, radius) != radius:
        fail(f"{name}: the radius is not invariant")
        return
    COUNTS["instances"] += 1
    COUNTS["modes"] += n
    COUNTS["unbounded modes"] += sum(r is INF for r in radius)
    if all(law[4] is None for law in laws):
        network = mcn.Network(modes, [mcn.Edge(s, t, mcn.Mobius.make(a, b, 0, 1), str(i))
                                      for i, (s, t, a, b, _) in enumerate(laws)], floors)
        other = [INF if x is INF else x.p for x in mcn.solve(network).values]
        if other != radius:
            fail(f"{name}: policy iteration gives {other}, solver {radius}")
            return
        COUNTS["agree with policy iteration (uncapped)"] += 1
    else:
        COUNTS["capped instances"] += 1
    try:
        certificates = lr.certificates(comparison, radius)
    except (AssertionError, KeyError, ValueError) as error:
        fail(f"{name}: certificate extraction failed: {error}")
        return
    for v in range(n):
        if not check_certificate(name, modes, floors, laws, radius, certificates, v):
            return
    check_contraction(name, n, laws, lr.contraction(comparison))
    # Broken variants.
    try:
        naive = lr.certificates(comparison, radius, naive=True)
        bad = any(walk_value(laws, c.path, c.seed) != radius[c.mode] for c in naive)
    except (AssertionError, KeyError, ValueError):
        bad = True
    mutants["naive tracing"] += bad
    flat = lr.contraction(comparison, perturb=False)
    mutants["gauge without perturbation"] += flat.holds and not flat.rate < 1


def run_fixed() -> None:
    """The demos, with stated values."""
    expected = {"weighted two-mode comparison": {"A": F(3, 2), "B": F(4)},
                "saturating recovery mode": {"A": F(2), "B": F(5), "R": F(6), "S": F(1),
                                             "T": F(1), "U": INF}}
    for name, request in lr.DEMOS.items():
        comparison = lr.Comparison.from_json(request)
        radius = lr.least_radius(comparison)
        got = dict(zip(comparison.modes, radius))
        if got != expected[name]:
            fail(f"demo {name}: {got}")
        run(f"demo {name}", request, Counter())


def main() -> None:
    quick = "--quick" in sys.argv
    rng = random.Random(20261128)
    start = time.time()
    run_fixed()
    mutants: Counter[str] = Counter()
    total = 300 if quick else 1500
    for k in range(total):
        run(f"random {k}", random_instance(rng), mutants)
    for k in range(total // 3):
        run(f"contracting {k}", random_instance(rng, contracting=True), mutants)
    for k in range(total // 5):
        run(f"neutral {k}", neutral_instance(rng), mutants)
    # The broken solver: no positivity reduction, so dormant amplifying cycles seed at zero.
    original = spn.reduce_positive
    spn.reduce_positive = lambda network: (network, list(range(len(network.vertices))))
    try:
        for k in range(200):
            request = random_instance(rng)
            modes, floors, laws = parse(request)
            try:
                radius = lr.least_radius(lr.Comparison.from_json(request))
            except Exception:  # noqa: BLE001 - any crash counts as caught
                radius = None
            mutants["solver without positivity reduction"] += radius != lasso_radius(
                len(modes), floors, laws)
    finally:
        spn.reduce_positive = original
    elapsed = time.time() - start
    # Larger instances: certificates replayed without brute force.
    big_start = time.time()
    for k in range(10 if quick else 40):
        request = random_instance(rng, n_max=14, m_max=34)
        modes, floors, laws = parse(request)
        comparison = lr.Comparison.from_json(request)
        radius = lr.least_radius(comparison)
        if bellman(len(modes), floors, laws, radius) != radius:
            fail(f"large {k}: not invariant")
            continue
        try:
            certificates = lr.certificates(comparison, radius)
        except (AssertionError, KeyError, ValueError) as error:
            fail(f"large {k}: certificate extraction failed: {error}")
            continue
        for v in range(len(modes)):
            check_certificate(f"large {k}", modes, floors, laws, radius, certificates, v)
        COUNTS["large instances (n <= 14, m <= 34)"] += 1
    print(f"Checked in {elapsed:.1f}s, large instances in {time.time() - big_start:.1f}s:")
    for key in sorted(COUNTS):
        print(f"  {key}: {COUNTS[key]}")
    for key in ("naive tracing", "gauge without perturbation",
                "solver without positivity reduction"):
        print(f"  mutant caught: {key}: {mutants[key]}")
        if mutants[key] == 0:
            fail(f"the broken variant '{key}' was never caught")
    if FAILURES:
        print(f"{len(FAILURES)} mismatches")
        sys.exit(1)
    print("All checks passed.")


if __name__ == "__main__":
    main()
