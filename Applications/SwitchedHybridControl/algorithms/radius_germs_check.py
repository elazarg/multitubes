#!/usr/bin/env python3
"""Independent check of radius_germs.py.

Three sources of truth, none of which forms jets of the network, tight subgraphs or the
order-by-order systems:

1. Exact lasso enumeration. On small networks every lasso (a floor seed 0 or floor_s(theta), or
   a simple cycle read from a base with seed b_C(theta) / (1 - a_C(theta)), carried along a
   simple path) is composed as an exact rational function of theta. Its Taylor coefficients at
   theta0 come from exact power-series division, and the germ is the lexicographic maximum on
   the right and the maximum of alternating jets (c0, -c1, c2, ...) on the left. The comparison
   is exact equality.
2. Exact solves at theta0 +- j h, j = 1..6, h = 10^-8, by the strongly polynomial solver, with
   the one-sided coefficients read off a 6 x 6 Vandermonde system in exact arithmetic.
3. The feedback-margin forward pass: with floor theta at a head h, the left slope of the radius
   at u is g_u p_u / g_h, where p is the left slope that feedback_margins.py computes in
   gauge-normalized coordinates.

It also checks condition (C) against brute force over simple cycles, that Yates instances get
the answer of the unmodified equilibrium_sensitivity.analyze, the sharpness construction for
violating cycles, the fixed examples, and that three broken variants are caught. Exits non-zero
on any mismatch.
"""

from __future__ import annotations

import random
import sys
import time
from collections import Counter
from fractions import Fraction as F
from math import comb

import radius_germs as rg
import least_radius as lr
import equilibrium_sensitivity as es
import max_coupled_networks as mcn
from parametric_germs import Edge as PGEdge, Network as PGNetwork, NonTerminationError, \
    RationalMap, germs as pg_germs

INF = mcn.INF
ORDER = 3
SAMPLES = 6
STEP = F(1, 10**8)
TOLERANCE = F(1, 10**9)
FAILURES: list[str] = []
COUNTS: Counter[str] = Counter()


def fail(message: str) -> None:
    FAILURES.append(message)
    print(f"MISMATCH: {message}")


# ------------------------------------------------------------------- polynomials and series

def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def padd(p, q):
    n = max(len(p), len(q))
    return trim([(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)])


def pmul(p, q):
    if not p or not q:
        return []
    out = [F(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return trim(out)


def peval(p, x):
    value = F(0)
    for c in reversed(p):
        value = value * x + c
    return value


def shift(p, by):
    """Coefficients of p(x + by) in powers of x."""
    return [sum((p[j] * comb(j, i) * by ** (j - i) for j in range(i, len(p))), F(0))
            for i in range(len(p))]


def series_quotient(num, den, order):
    """Power series num/den to the given order; den[0] must be nonzero."""
    num = (list(num) + [F(0)] * (order + 1))[:order + 1]
    den = (list(den) + [F(0)] * (order + 1))[:order + 1]
    out = []
    for j in range(order + 1):
        acc = num[j] - sum(out[i] * den[j - i] for i in range(j))
        out.append(acc / den[0])
    return out


def poly(value):
    return trim([F(c) for c in (value if isinstance(value, list) else [value])])


# ------------------------------------------------------------------------- instances

def parse(request):
    modes = list(request.get("modes", []))
    for t in request["transitions"]:
        for end in (t["source"], t["target"]):
            if end not in modes:
                modes.append(end)
    pos = {m: i for i, m in enumerate(modes)}
    floors = [poly(0)] * len(modes)
    for m, value in request.get("floors", {}).items():
        floors[pos[m]] = poly(value)
    laws = [(pos[t["source"]], pos[t["target"]], poly(t.get("gain", 0)), poly(t.get("offset", 0)))
            for t in request["transitions"]]
    return modes, floors, laws, F(request.get("theta0", 0))


def simple_paths(n, laws, start):
    out = [[] for _ in range(n)]
    for i, law in enumerate(laws):
        out[law[0]].append(i)
    stack = [(start, [], {start})]
    while stack:
        vertex, walk, seen = stack.pop()
        yield vertex, walk
        for i in out[vertex]:
            if laws[i][1] not in seen:
                stack.append((laws[i][1], walk + [i], seen | {laws[i][1]}))


def simple_cycles(n, laws, base):
    for end, walk in simple_paths(n, laws, base):
        for i, law in enumerate(laws):
            if law[0] == end and law[1] == base:
                yield walk + [i]


def walk_composite(laws, walk):
    a, b = [F(1)], []
    for i in walk:
        gain, offset = laws[i][2], laws[i][3]
        a, b = pmul(gain, a), padd(pmul(gain, b), offset)
    return a, b


def contracting(n, laws, theta0):
    return all(peval(walk_composite(laws, c)[0], theta0) < 1
               for u in range(n) for c in simple_cycles(n, laws, u))


def lasso_functions(n, floors, laws):
    """Per mode, every lasso value as (numerator, denominator) polynomials in theta."""
    values = [[] for _ in range(n)]
    for s in range(n):
        seeds = [([], [F(1)]), (floors[s], [F(1)])]
        for cycle in simple_cycles(n, laws, s):
            a, b = walk_composite(laws, cycle)
            seeds.append((b, padd([F(1)], [-c for c in a])))
        for end, walk in simple_paths(n, laws, s):
            a, b = walk_composite(laws, walk)
            for num, den in seeds:
                values[end].append((padd(pmul(a, num), pmul(b, den)), den))
    return values


def lasso_germs(n, floors, laws, theta0, order):
    """(value, right coefficients, left coefficients) per mode from the lasso functions."""
    out = []
    for functions in lasso_functions(n, floors, laws):
        jets = [series_quotient(shift(num, theta0), shift(den, theta0), order)
                for num, den in functions]
        right = max(jets)
        left_key = max([c if j % 2 == 0 else -c for j, c in enumerate(jet)] for jet in jets)
        left = [c if j % 2 == 0 else -c for j, c in enumerate(left_key)]
        out.append((right[0], right, left))
    return out


def solve_at(request, theta):
    """The exact least radius at one parameter value, by the strongly polynomial solver."""
    modes, floors, laws, _ = parse(request)
    comparison = lr.Comparison(modes, [max(F(0), peval(f, theta)) for f in floors],
                               [lr.Law(s, t, peval(a, theta), peval(b, theta), None, str(i))
                                for i, (s, t, a, b) in enumerate(laws)])
    return lr.least_radius(comparison)


def vandermonde_fit(samples, steps):
    """Solve sum_j c_j t^j = sample at the given t exactly (Gaussian elimination)."""
    size = len(steps)
    rows = [[t ** j for j in range(size)] + [y] for t, y in zip(steps, samples)]
    for col in range(size):
        pivot = next(i for i in range(col, size) if rows[i][col] != 0)
        rows[col], rows[pivot] = rows[pivot], rows[col]
        for i in range(size):
            if i != col and rows[i][col]:
                factor = rows[i][col] / rows[col][col]
                rows[i] = [x - factor * y for x, y in zip(rows[i], rows[col])]
    return [rows[i][size] / rows[i][i] for i in range(size)]


def to_fraction(num: es.Num) -> F:
    assert all(mask == 0 for mask in num.terms), "affine data give rational coefficients"
    return num.terms.get(0, F(0))


def tool_germs(result):
    right = [[to_fraction(c) for c in row] for row in result.right.coefficients]
    left = [[to_fraction(c) for c in row] for row in result.left.coefficients]
    return right, left


def to_theta(p, theta0):
    """A polynomial given in t = theta - theta0, rewritten in powers of theta."""
    return [str(c) for c in trim(shift(p, -theta0))] or ["0"]


def nonneg_near(p):
    """p(t) >= 0 for small t of both signs (first nonzero coefficient positive, even order)."""
    for j, c in enumerate(p):
        if c:
            return c > 0 and j % 2 == 0
    return True


GAIN0 = [F(0), F(1, 4), F(1, 2), F(2, 3), F(1, 3), F(3, 4)]


def designed_instance(rng: random.Random):
    """Prescribed trajectories with transitions matching them to order 0, 1, 2 or exactly."""
    theta0 = rng.choice([F(0), F(0), F(1, 2), F(-1, 2), F(1)])
    n = rng.randint(1, 4)
    modes = [f"m{i}" for i in range(n)]
    traj = [trim([rng.choice([F(0), F(0), F(1), F(3, 2), F(2)]), F(rng.randint(-1, 2)),
                  F(rng.randint(-1, 1))]) for _ in range(n)]
    transitions, floors = [], {}
    for v in range(n):
        for _ in range(rng.randint(1, 2)):
            u = rng.randrange(n)
            a0 = rng.choice(GAIN0)
            gain = trim([a0, rng.choice([F(0), F(0), F(1, 4)]) if a0 else F(0)])
            dev_order = rng.choice([None, 1, 2, 3])
            deviation = [] if dev_order is None else [F(0)] * dev_order + [
                F(rng.choice([-1, 1]))]
            offset = padd(padd(traj[v], [-c for c in pmul(gain, traj[u])]),
                          [-c for c in deviation])
            if not nonneg_near(offset):
                offset = trim([F(rng.choice([0, 1])), F(0), F(rng.choice([0, 1]))])
            transitions.append({"id": f"e{len(transitions)}", "source": modes[u],
                                "target": modes[v], "gain": to_theta(gain, theta0),
                                "offset": to_theta(offset, theta0)})
        if rng.random() < 0.4:
            floors[modes[v]] = to_theta(traj[v], theta0)
    return {"theta0": str(theta0), "modes": modes, "floors": floors,
            "transitions": transitions}


def zero_offset_instance(rng: random.Random):
    """Contracting cycles whose offsets vanish at theta0, so (Y) fails while (C) holds."""
    theta0 = rng.choice([F(0), F(1, 2), F(-1)])
    k = rng.randint(1, 3)
    ring = [f"r{i}" for i in range(k)]
    transitions = []
    for i in range(k):
        offset = rng.choice([[], [F(0), F(0), F(1)], [F(0), F(0), F(0), F(0), F(2)]])
        transitions.append({"id": f"c{i}", "source": ring[i], "target": ring[(i + 1) % k],
                            "gain": to_theta([rng.choice([F(1, 2), F(2, 3), F(1, 3)])], theta0),
                            "offset": to_theta(offset, theta0)})
    modes = ring + ["out"]
    transitions.append({"id": "exit", "source": rng.choice(ring), "target": "out",
                        "gain": str(rng.choice([1, 2, 4])), "offset": to_theta(
                            rng.choice([[], [F(1), F(-1)], [F(1), F(1)], [F(0), F(0), F(1)]]),
                            theta0)})
    if rng.random() < 0.5:
        transitions.append({"id": "feed", "source": "out", "target": ring[0],
                            "gain": to_theta([F(rng.choice([0, 1, 2])) / 10], theta0)})
    floors = {"out": to_theta([F(rng.choice([0, 1])), F(1)], theta0)} if rng.random() < 0.5 \
        else {}
    return {"theta0": str(theta0), "modes": modes, "floors": floors,
            "transitions": transitions}


def generic_instance(rng: random.Random):
    theta0 = rng.choice([F(0), F(1, 2)])
    n = rng.randint(1, 4)
    modes = [f"m{i}" for i in range(n)]
    transitions = []
    for k in range(rng.randint(1, 6)):
        gain = trim([rng.choice(GAIN0 + [F(1), F(2)]), F(0)])
        offset = trim([F(rng.choice([0, 0, 1, 2])), F(rng.choice([0, 1])), F(1)])
        if not nonneg_near(offset):
            offset = []
        transitions.append({"id": f"e{k}", "source": rng.choice(modes),
                            "target": rng.choice(modes), "gain": to_theta(gain, theta0),
                            "offset": to_theta(offset, theta0)})
    floors = {m: to_theta([F(rng.randint(-1, 2)), F(rng.randint(-1, 1))], theta0)
              for m in modes if rng.random() < 0.5}
    return {"theta0": str(theta0), "modes": modes, "floors": floors,
            "transitions": transitions}


def violating_instance(rng: random.Random):
    """A cycle with gain product >= 1 at theta0 and offsets vanishing there (C fails)."""
    choice = rng.randrange(3)
    gain = [[F(2)], [F(1), F(0), F(-1)], [F(1)]][choice]
    offset = [[F(0), F(0), F(1)], [F(0), F(0), F(1)], [F(0), F(0), F(1)]][choice]
    request = {"theta0": "0", "modes": ["v", "w"], "transitions": [
        {"id": "loop", "source": "v", "target": "v", "gain": [str(c) for c in gain],
         "offset": [str(c) for c in offset]},
        {"id": "out", "source": "v", "target": "w", "gain": "1", "offset": "1"}]}
    if rng.random() < 0.5:
        request["floors"] = {"v": "1"} if choice != 0 else {"w": "1"}
    return request


# --------------------------------------------------------------------------------- checks

def check_instance(name, request, mutants: Counter) -> None:
    modes, floors, laws, theta0 = parse(request)
    n = len(modes)
    network = rg.ContractingNetwork.from_domain(request)
    holds = contracting(n, laws, theta0)
    try:
        result = rg.analyze(network, ORDER)
    except (AssertionError, ArithmeticError, ValueError) as error:
        fail(f"{name}: the tool failed: {error!r}")
        return
    if (result.status == "finite") != holds:
        fail(f"{name}: status {result.status} but brute-force (C) is {holds}")
        return
    if not holds:
        COUNTS["(C) fails, rejected"] += 1
        return
    COUNTS["instances"] += 1
    right, left = tool_germs(result)
    plain = es.ParametricNetwork(network.vertices, network.edges, network.floors, theta0)
    if plain.yates_violation() is None:
        reference = es.analyze(plain, ORDER)
        if tool_germs(reference) != (right, left):
            fail(f"{name}: differs from equilibrium_sensitivity on a Yates instance")
        COUNTS["Yates instances, identical to equilibrium_sensitivity"] += 1
    else:
        COUNTS["(C) holds, (Y) fails"] += 1
    zero_tight = [(network.edges[o.edge].source, v, o.edge) for v in range(n)
                  for o in result.tight[v] if o.kind == "edge" and result.values[v].sign() == 0
                  and result.values[network.edges[o.edge].source].sign() == 0]
    if mcn.find_cycle(range(n), zero_tight) is not None:
        COUNTS["instances with a tight closed walk at radius 0"] += 1
    truth = lasso_germs(n, floors, laws, theta0, ORDER) if len(laws) <= 7 else None
    if truth is not None:
        for v in range(n):
            value, r_true, l_true = truth[v]
            if value != right[v][0] or r_true != right[v] or l_true != left[v]:
                fail(f"{name}: {modes[v]} right {right[v]} left {left[v]}, lassos give "
                     f"{r_true} and {l_true}")
                return
        COUNTS["modes compared with exact lassos"] += n
        COUNTS["kinks (one-sided slopes differ)"] += sum(right[v][1] != left[v][1]
                                                         for v in range(n))
        COUNTS["ties broken at order 2 or 3"] += sum(
            right[v][1] == left[v][1] and right[v] != left[v] for v in range(n))
    for side, sign in (("right", 1), ("left", -1)):
        steps = [sign * j * STEP for j in range(1, SAMPLES + 1)]
        samples = [solve_at(request, theta0 + t) for t in steps]
        if any(x is INF for row in samples for x in row):
            fail(f"{name}: infinite radius near theta0 under (C)")
            return
        coefficients = right if side == "right" else left
        for v in range(n):
            fit = vandermonde_fit([row[v] for row in samples], steps)
            for j in range(ORDER + 1):
                if abs(fit[j] - coefficients[v][j]) > TOLERANCE * (1 + abs(fit[j])):
                    fail(f"{name}: {side} c{j} of {modes[v]} is {coefficients[v][j]}, "
                         f"samples give {float(fit[j])}")
                    return
    COUNTS["modes compared with sampled solves"] += n
    check_lassos(name, network, result, floors, laws, theta0, right, left)
    for label, variant in (("max on the left", {"alternate": False}),
                           ("no refinement", {"use_refinement": False})):
        other = rg.analyze(rg.ContractingNetwork.from_domain(request), ORDER, **variant)
        mutants[label] += tool_germs(other) != (right, left)


def check_lassos(name, network, result, floors, laws, theta0, right, left) -> None:
    """The reported attaining lasso has the reported germ on its side."""
    index = {e.name: i for i, e in enumerate(network.edges)}
    position = {m: i for i, m in enumerate(network.vertices)}
    report = rg.report(network, result)
    for v, mode in enumerate(network.vertices):
        for side, germ in (("right", right[v]), ("left", left[v])):
            lasso = report["modes"][mode][f"lasso_{side}"]
            s = position[lasso["seed_mode"]]
            path = [index[e] for e in lasso["path"]]
            if lasso["kind"] == "cycle":
                a, b = walk_composite(laws, [index[e] for e in lasso["cycle"]])
                num, den = b, padd([F(1)], [-c for c in a])
            else:
                num, den = (floors[s] if lasso["kind"] == "floor" else []), [F(1)]
            a, b = walk_composite(laws, path)
            jet = series_quotient(shift(padd(pmul(a, num), pmul(b, den)), theta0),
                                  shift(den, theta0), ORDER)
            if jet != germ:
                fail(f"{name}: {side} lasso of {mode} has jet {jet}, germ {germ}")
                return
    COUNTS["attaining lassos replayed"] += 2 * len(network.vertices)


def check_feedback(rng: random.Random, count: int) -> None:
    """Order 1 on the left against feedback_margins.py with a floor theta at one head."""
    compared = 0
    while compared < count:
        n = rng.randint(1, 4)
        modes = [f"m{i}" for i in range(n)]
        transitions = [{"id": f"e{k}", "source": rng.choice(modes), "target": rng.choice(modes),
                        "gain": str(rng.choice(GAIN0 + [F(1), F(2)])),
                        "offset": str(rng.choice([0, 0, 1, 2]))}
                       for k in range(rng.randint(1, 6))]
        floors = {m: str(rng.choice([0, 1, 2])) for m in modes if rng.random() < 0.5}
        comparison = lr.Comparison.from_json({"modes": modes, "floors": floors,
                                              "transitions": transitions})
        verdict = lr.contraction(comparison)
        if not verdict.holds:
            continue
        radius = lr.least_radius(comparison)
        gauge = verdict.gauge
        budgets = [r + 10 * g for r, g in zip(radius, gauge)]
        base = lr.feedback_baseline(comparison, radius, gauge, budgets)
        head = rng.randrange(n)
        profile = base.head_profile(head)
        top = base.upper.value[head]
        if top <= 0:
            continue
        theta0 = radius[head] + gauge[head] * top
        request = {"theta0": str(theta0), "modes": modes, "transitions": transitions,
                   "floors": {**{m: v for m, v in floors.items() if m != modes[head]},
                              modes[head]: ["0", "1"]}}
        network = rg.ContractingNetwork.from_domain(request)
        result = rg.analyze(network, 1)
        _, left = tool_germs(result)
        for u in range(n):
            value = radius[u] + gauge[u] * profile.seed.value[u]
            slope = gauge[u] * profile.left_slope[u] / gauge[head]
            if left[u][0] != value or left[u][1] != slope:
                fail(f"feedback comparison: mode {u} germ {left[u]}, margins give "
                     f"{value}, {slope}")
                return
        compared += 1
        COUNTS["left slopes compared with feedback_margins.py"] += n


def check_fixed(mutants: Counter) -> None:
    # The demo: the standby loop is a zero-offset contracting cycle, so (Y) fails.
    request = rg.DEMOS["standby and sensor restart"]
    network = rg.ContractingNetwork.from_domain(request)
    result = rg.analyze(network, 3)
    right, left = tool_germs(result)
    expected_right = {"A": [F(3, 2), F(1), 0, 0], "B": [F(4), F(2), F(8), 0],
                      "S": [0, 0, F(2), 0]}
    expected_left = {"A": [F(3, 2), 0, 0, 0], "B": [F(4), 0, 0, 0], "S": [0, 0, F(2), 0]}
    for mode, row in expected_right.items():
        v = network.vertices.index(mode)
        if right[v] != row or left[v] != expected_left[mode]:
            fail(f"demo: {mode} right {right[v]} left {left[v]}")
    plain = es.ParametricNetwork(network.vertices, network.edges, network.floors, F(0))
    if es.analyze(plain, 3).status != "hypothesis fails":
        fail("demo: the Yates test should reject the standby loop")
    check_instance("demo", request, mutants)
    # Counterexample 6 of parametric-germs.md: x -> (x + 1)/2 from seed 0.
    one_pass = PGNetwork(1, [PGEdge(0, 0, RationalMap({(1, 0): F(1, 2), (0, 0): F(1, 2)}))],
                         {0: {}})
    try:
        pg_germs(one_pass, 1, F(0), "right", "label-correcting", max_rounds=50)
        fail("counterexample 6: the one-pass label correction should not terminate")
    except NonTerminationError:
        COUNTS["counterexample 6: one-pass pass does not terminate"] += 1
    for offset, expected in (("1/2", [F(1), 0, 0]), (["1/2", "1/2"], [F(1), F(1), 0])):
        request = {"modes": ["v"], "transitions": [
            {"source": "v", "target": "v", "gain": "1/2", "offset": offset}]}
        result = rg.analyze(rg.ContractingNetwork.from_domain(request), 2)
        right, left = tool_germs(result)
        if right[0] != expected or left[0] != expected:
            fail(f"counterexample 6 with offset {offset}: {right[0]}, {left[0]}")
        else:
            COUNTS["counterexample 6: germs from the cycle seed b/(1-a)"] += 1
    # Sharpness: (C) fails at a single loop; the radius jumps or blows up off theta0.
    cases = [([0, 1], [0, 0, 1], "infinite off theta0"),            # y -> y + theta^2
             ([1, 0, -1], [0, 0, 1], "jumps from 0 to 1"),          # y -> (1-theta^2) y + theta^2
             ([1, 0, -1], [0, 0, 0, 0, 1], "continuous, germ theta^2")]
    for gain, offset, label in cases:
        gain = [str(c) for c in gain] if gain != [0, 1] else ["1"]
        request = {"modes": ["v"], "transitions": [{"source": "v", "target": "v", "gain": gain,
                                                     "offset": [str(c) for c in offset]}]}
        result = rg.analyze(rg.ContractingNetwork.from_domain(request), 2)
        if result.status != "hypothesis fails":
            fail(f"sharpness {label}: (C) should fail")
        values = [solve_at(request, F(s, 1000))[0] for s in (-1, 1)]
        if solve_at(request, F(0))[0] != 0:
            fail(f"sharpness {label}: radius at theta0 should be 0")
        observed = ("infinite off theta0" if all(x is INF for x in values) else
                    "jumps from 0 to 1" if values == [1, 1] else
                    "continuous, germ theta^2" if values == [F(1, 10**6)] * 2 else str(values))
        if observed != label:
            fail(f"sharpness {label}: observed {observed}")
        COUNTS["sharpness examples"] += 1


def check_perturbation(rng: random.Random, count: int) -> None:
    """Adding beta (theta - theta0)^(2q) on a violating cycle breaks continuity or finiteness."""
    done = 0
    while done < count:
        request = generic_instance(rng)
        request["transitions"].append({"id": "amp", "source": request["modes"][0],
                                       "target": request["modes"][-1],
                                       "gain": rng.choice(["1", "2", ["1", "0", "-1"]])})
        request["transitions"].append({"id": "back", "source": request["modes"][-1],
                                       "target": request["modes"][0], "gain": "1"})
        _, _, laws, theta0 = parse(request)
        network = rg.ContractingNetwork.from_domain(request)
        if network.yates_violation() is None:
            continue
        base = solve_at(request, theta0)
        if any(x is INF for x in base):
            continue
        cycle = network.contraction.cycle
        a, _ = walk_composite(laws, cycle)
        jet = shift(padd(a, [F(-1)]), theta0)
        order = next((j for j, c in enumerate(jet) if c), None)
        q = 1 if order is None or jet[0] > 0 or order % 2 else order // 2
        beta = F(10**6)
        edge = request["transitions"][cycle[0]]
        bump = [F(0)] * (2 * q) + [beta]
        old = poly(edge.get("offset", 0))
        edge["offset"] = [str(c) for c in padd(shift(old, theta0), bump)]
        edge["offset"] = to_theta(poly(edge["offset"]), theta0)
        u = network.edges[cycle[0]].source
        after = [solve_at(request, theta0 + s * F(1, 10**4))[u] for s in (-1, 1)]
        if solve_at(request, theta0) != base:
            fail("perturbation changed the radius at theta0")
        broken = any(x is INF for x in after) or any(abs(x - base[u]) >= 1 for x in after)
        if not broken:
            fail(f"perturbation on {request} kept the radius continuous: {after}, {base[u]}")
        done += 1
        COUNTS["violating cycles perturbed: radius breaks"] += 1


def check_mutant_unchecked(rng: random.Random, count: int, mutants: Counter) -> None:
    """Without (C), the reused recursion returns finite germs that sampled solves refute."""
    for _ in range(count):
        request = violating_instance(rng)
        network = rg.UncheckedNetwork.from_domain(request)
        try:
            result = rg.analyze(network, 2)
        except ArithmeticError:
            mutants["no (C) test"] += 1
            continue
        if result.status != "finite":
            continue
        right, _ = tool_germs(result)
        theta0 = network.theta0
        samples = [solve_at(request, theta0 + j * STEP) for j in range(1, SAMPLES + 1)]
        if any(x is INF for row in samples for x in row):
            mutants["no (C) test"] += 1
            continue
        fits = [vandermonde_fit([row[v] for row in samples],
                                [j * STEP for j in range(1, SAMPLES + 1)])
                for v in range(len(network.vertices))]
        mutants["no (C) test"] += any(abs(fit[0] - right[v][0]) > TOLERANCE
                                      for v, fit in enumerate(fits))


def main() -> None:
    quick = "--quick" in sys.argv
    rng = random.Random(20261129)
    start = time.time()
    mutants: Counter[str] = Counter()
    check_fixed(mutants)
    total = 60 if quick else 260
    families = (("designed", designed_instance, total), ("zero offsets", zero_offset_instance,
                                                       total // 2),
                ("generic", generic_instance, total // 2))
    for label, maker, count in families:
        for k in range(count):
            check_instance(f"{label} {k}", maker(rng), mutants)
        COUNTS[f"family: {label}"] = count
    check_feedback(rng, 20 if quick else 80)
    check_perturbation(rng, 5 if quick else 20)
    check_mutant_unchecked(rng, 10 if quick else 30, mutants)
    print(f"Checked in {time.time() - start:.1f}s:")
    for key in sorted(COUNTS):
        print(f"  {key}: {COUNTS[key]}")
    for key in ("max on the left", "no refinement", "no (C) test"):
        print(f"  mutant caught: {key}: {mutants[key]}")
        if mutants[key] == 0:
            fail(f"the broken variant '{key}' was never caught")
    if FAILURES:
        print(f"{len(FAILURES)} mismatches")
        sys.exit(1)
    print("All checks passed.")


if __name__ == "__main__":
    main()
