#!/usr/bin/env python3
"""Independent check of design_switching.py.

The checker builds the entry and design vertices itself and never calls the min-max solver. It
enumerates every static design (one law or the fallback at each design point), solves the
max-only network of each with the policy iteration of max_coupled_networks, and takes the
pointwise minimum. Condition (K) is decided by brute force over every simple cycle read from
every base. When the tool reports an equilibrium, the checker requires it to equal the pointwise
minimum, the reported design to attain it at every vertex, and the reported pair to be a saddle
point against every switching rule and every design, each pair evaluated on its functional graph
by its own affine arithmetic. When the tool reports that every design is unbounded, the checker
requires every design to be infinite at every reported vertex and verifies the trap certificate
edge by edge. Three broken variants must be caught. Exits non-zero on any mismatch.
"""

from __future__ import annotations

import itertools
import random
import sys
import time
from collections import Counter
from fractions import Fraction as F

import design_switching as ds
import max_coupled_networks as mcn

INF = mcn.INF
FAILURES: list[str] = []
COUNTS: Counter[str] = Counter()


def fail(message: str) -> None:
    FAILURES.append(message)
    print(f"MISMATCH: {message}")


class Instance:
    """Entries 0..k-1 (maximizing), design points k..2k-1 (minimizing), affine edges."""

    def __init__(self, request):
        modes = list(request.get("modes", []))
        for t in request.get("transitions", []):
            for end in (t["source"], t["target"]):
                if end not in modes:
                    modes.append(end)
        for m, laws in request.get("designs", {}).items():
            for name in [m] + [x["reads"] for x in laws if "reads" in x]:
                if name not in modes:
                    modes.append(name)
        k = len(modes)
        pos = {m: i for i, m in enumerate(modes)}
        self.k, self.n = k, 2 * k
        self.constant = [F(0)] * k + [INF] * k
        for m, value in request.get("floors", {}).items():
            self.constant[pos[m]] = F(value)
        self.edges = []  # (source, target, gain, offset)
        for t in request.get("transitions", []):
            self.edges.append((k + pos[t["source"]], pos[t["target"]], F(t.get("gain", 0)),
                               F(t.get("offset", 0))))
        for m in modes:
            laws = request.get("designs", {}).get(m, [{"reads": m, "gain": 1}])
            for law in laws:
                if "fallback" in law:
                    current = self.constant[k + pos[m]]
                    value = F(law["fallback"])
                    self.constant[k + pos[m]] = value if current is INF else min(current, value)
                else:
                    self.edges.append((pos[law["reads"]], k + pos[m], F(law.get("gain", 0)),
                                       F(law.get("offset", 0))))
        self.incoming = [[i for i, e in enumerate(self.edges) if e[1] == v]
                         for v in range(self.n)]

    def is_min(self, v):
        return v >= self.k

    def options(self, v):
        constant = [] if self.is_min(v) and self.constant[v] is INF else [None]
        return constant + self.incoming[v]

    def designs(self):
        return itertools.product(*(self.options(v) for v in range(self.k, self.n)))

    def switchings(self):
        return itertools.product(*(self.options(v) for v in range(self.k)))

    def design_lfp(self, design):
        """Least radius of the max-only network of one static design (policy iteration)."""
        floors, edges = [], []
        for v in range(self.n):
            choice = design[v - self.k] if self.is_min(v) else "all"
            floors.append(self.constant[v] if choice in (None, "all") else F(0))
            chosen = self.incoming[v] if choice == "all" else ([] if choice is None
                                                                else [choice])
            for i in chosen:
                s, t, a, b = self.edges[i]
                edges.append(mcn.Edge(s, t, mcn.Mobius.make(a, b, 0, 1), str(i)))
        values = mcn.solve(mcn.Network([str(v) for v in range(self.n)], edges, floors)).values
        return [INF if x is INF else x.p for x in values]

    def pair_lfp(self, switching, design):
        """Least fixed point of the operator of one switching rule and one design."""
        choice = list(switching) + list(design)
        value = [None] * self.n

        def option_value(v, x):
            if choice[v] is None:
                return self.constant[v]
            _, _, a, b = self.edges[choice[v]]
            return b if a == 0 else (INF if x is INF else a * x + b)

        for start in range(self.n):
            chain, v = [], start
            while value[v] is None and v not in chain:
                chain.append(v)
                if choice[v] is None:
                    break
                v = self.edges[choice[v]][0]
            if value[v] is None and v in chain and choice[v] is not None:
                cycle = chain[chain.index(v):]
                a, b = F(1), F(0)
                for member in reversed(cycle):  # From v backwards: compose in walk order.
                    _, _, ga, gb = self.edges[choice[member]]
                    a, b = ga * a, ga * b + gb
                value[v] = F(0) if b == 0 else (b / (1 - a) if a < 1 else INF)
                order = [m for m in reversed(chain) if m != v]
            else:
                order = list(reversed(chain))
            for member in order:
                if value[member] is None:
                    src = None if choice[member] is None else self.edges[choice[member]][0]
                    value[member] = option_value(member, None if src is None else value[src])
        return value


def le(a, b):
    return b is INF or (a is not INF and a <= b)


def condition_k_brute(inst):
    """A simple cycle whose composite has offset 0 and gain >= 1 at some base."""
    out = [[] for _ in range(inst.n)]
    for i, e in enumerate(inst.edges):
        out[e[0]].append(i)
    for base in range(inst.n):
        stack = [(base, [], {base})]
        while stack:
            v, walk, seen = stack.pop()
            for i in out[v]:
                t = inst.edges[i][1]
                if t == base:
                    a, b = F(1), F(0)
                    for j in walk + [i]:
                        a, b = inst.edges[j][2] * a, inst.edges[j][2] * b + inst.edges[j][3]
                    if b == 0 and a >= 1:
                        return True
                elif t not in seen:
                    stack.append((t, walk + [i], seen | {t}))
    return False


# ------------------------------------------------------------------------------ instances

def random_request(rng: random.Random):
    k = rng.randint(1, 3)
    modes = [f"m{i}" for i in range(k)]
    transitions = [{"id": f"t{i}", "source": rng.choice(modes), "target": rng.choice(modes),
                    "gain": str(rng.choice([F(0), F(1, 4), F(1, 2), F(1), F(2)])),
                    "offset": str(rng.choice([F(0), F(1, 2), F(1)]))}
                   for i in range(rng.randint(1, 4))]
    designs = {}
    for m in modes:
        if rng.random() < 0.7:
            laws = [{"id": f"{m}:{j}", "reads": rng.choice(modes),
                     "gain": str(rng.choice([F(0), F(1, 4), F(1, 2), F(3, 4), F(1), F(3, 2)])),
                     "offset": str(rng.choice([F(0), F(0), F(1, 4), F(1)]))}
                    for j in range(rng.randint(1, 3))]
            if rng.random() < 0.25:
                laws.append({"id": f"{m}:fallback", "fallback": str(rng.choice([0, 1, 2, 5]))})
            designs[m] = laws
    floors = {m: str(rng.choice([0, F(1, 2), 1])) for m in modes if rng.random() < 0.5}
    return {"modes": modes, "transitions": transitions, "designs": designs, "floors": floors}


def stall_request(rng: random.Random):
    """A design point choosing between an expanding and a contracting law on one loop."""
    grow, shrink = rng.choice([(F(2), F(1, 2)), (F(3, 2), F(1, 4)), (F(1), F(1, 2))])
    return {"modes": ["v"], "transitions": [{"id": "v->v", "source": "v", "target": "v",
                                             "gain": "1", "offset": str(rng.choice([1, 2]))}],
            "designs": {"v": [{"id": "grow", "reads": "v", "gain": str(grow), "offset": "1"},
                              {"id": "shrink", "reads": "v", "gain": str(shrink),
                               "offset": "1"}]}}


# --------------------------------------------------------------------------------- checks

def check(name, request, mutants: Counter) -> None:
    inst = Instance(request)
    game = ds.compile_game(request)
    try:
        outcome = ds.solve(game)
    except (AssertionError, ArithmeticError, TypeError, KeyError) as error:
        fail(f"{name}: the tool failed: {error!r}")
        return
    violated = condition_k_brute(inst)
    if violated != (outcome.status == "condition (K) fails"):
        fail(f"{name}: (K) brute force {not violated}, tool {outcome.status}")
        return
    if violated:
        cycle = outcome.violating_cycle
        a, b = F(1), F(0)
        for i in cycle:
            e = game.network.edges[i]
            a, b = e.mapping.a * a, e.mapping.a * b + e.mapping.b
        if b != 0 or a < 1:
            fail(f"{name}: the reported (K) violation has offset {b} and gain {a}")
        COUNTS["(K) fails"] += 1
        return
    lfps = {design: inst.design_lfp(design) for design in inst.designs()}
    pointwise = [min((row[v] for row in lfps.values()), key=lambda x: (x is INF, x)) for v in
                 range(inst.n)]
    attaining = [d for d, row in lfps.items() if row == pointwise]
    if not attaining:
        fail(f"{name}: no single design attains the pointwise minimum {pointwise}")
        return
    COUNTS["designs enumerated"] += len(lfps)
    finite = all(x is not INF for x in pointwise)
    if outcome.status == "equilibrium":
        if not finite or outcome.values != pointwise:
            fail(f"{name}: equilibrium {outcome.values}, minimum over designs {pointwise}")
            return
        design = tuple(outcome.tau[v] for v in range(inst.k, inst.n))
        if lfps.get(design) != pointwise or outcome.design_radius != pointwise:
            fail(f"{name}: the reported design does not attain the minimum everywhere")
            return
        switching = tuple(outcome.sigma[v] for v in range(inst.k))
        for other in inst.switchings():
            if not all(le(x, y) for x, y in zip(inst.pair_lfp(other, design), pointwise)):
                fail(f"{name}: switching rule {other} beats the saddle against the design")
                return
            COUNTS["saddle deviations (switching)"] += 1
        for other in lfps:
            if not all(le(y, x) for x, y in zip(inst.pair_lfp(switching, other), pointwise)):
                fail(f"{name}: design {other} beats the saddle against the switching rule")
                return
            COUNTS["saddle deviations (design)"] += 1
        COUNTS["equilibria"] += 1
        COUNTS["equilibria with several optimal designs"] += len(attaining) > 1
    else:
        if finite:
            fail(f"{name}: reported unbounded, but a design keeps every radius finite")
            return
        trap = outcome.trap
        for v in trap.members:
            if pointwise[v] is not INF:
                fail(f"{name}: vertex {v} is finite under some design")
                return
        members = set(trap.members)
        for v in trap.members:
            if inst.is_min(v):
                ok = inst.constant[v] is INF and all(inst.edges[i][0] in members and
                                                     inst.edges[i][2] > 0
                                                     for i in inst.incoming[v])
                arcs = inst.incoming[v]
            else:
                i = trap.sigma.get(v)
                ok = i is not None and inst.edges[i][1] == v and inst.edges[i][0] in members \
                    and inst.edges[i][2] > 0
                arcs = [i] if ok else []
            ok = ok and all(inst.edges[i][2] * trap.gauge[inst.edges[i][0]] >=
                            trap.gauge[inst.edges[i][1]] > 0 for i in arcs)
            if not ok:
                fail(f"{name}: the trap condition fails at vertex {v}")
                return
        switching = tuple(trap.sigma.get(v) for v in range(inst.k))
        for design in lfps:
            values = inst.pair_lfp(switching, design)
            if any(values[v] is not INF for v in trap.members):
                fail(f"{name}: design {design} is finite on the trap under the switching rule")
                return
        COUNTS["unbounded for every design"] += 1
    # Broken variants.
    for variant in ("naive inner", "greedy", "one design trap"):
        try:
            wrong = ds.solve(ds.compile_game(request), variant)
        except (AssertionError, ArithmeticError, TypeError, KeyError):
            mutants[variant] += 1
            continue
        if wrong.status != outcome.status:
            mutants[variant] += 1
        elif wrong.status == "equilibrium":
            mutants[variant] += wrong.values != pointwise
        else:
            mutants[variant] += any(pointwise[v] is not INF for v in wrong.trap.members)


def main() -> None:
    quick = "--quick" in sys.argv
    rng = random.Random(20261130)
    start = time.time()
    mutants: Counter[str] = Counter()
    for name, request in ds.DEMOS.items():
        check(f"demo {name}", request, mutants)
    total = 300 if quick else 1500
    for k in range(total):
        check(f"random {k}", random_request(rng), mutants)
    for k in range(total // 10):
        check(f"stall {k}", stall_request(rng), mutants)
    print(f"Checked in {time.time() - start:.1f}s:")
    for key in sorted(COUNTS):
        print(f"  {key}: {COUNTS[key]}")
    for key in ("naive inner", "greedy", "one design trap"):
        print(f"  mutant caught: {key}: {mutants[key]}")
        if mutants[key] == 0:
            fail(f"the broken variant '{key}' was never caught")
    if FAILURES:
        print(f"{len(FAILURES)} mismatches")
        sys.exit(1)
    print("All checks passed.")


if __name__ == "__main__":
    main()
