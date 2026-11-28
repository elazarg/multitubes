#!/usr/bin/env python3
"""Static per-mode design against adversarial switching, for affine error radii.

Each mode m has an entry radius r_m (a maximizing vertex: the switching signal picks the worst
entry) and a design point q_m (a minimizing vertex: the designer picks one law). A transition
u -> v demands r_v >= gain * q_u + offset; a design law at m gives q_m = gain * r_s + offset for
an upstream mode s it reads (its own mode, or another signal), and a fallback gives q_m = D.
A static design picks one law per mode; its worst case over all switching sequences is the least
radius of the max-only network with that choice.

Under condition (K) of min_max_networks.py (every closed walk whose offsets all vanish has gain
product below one) there is at most one finite equilibrium, and when it exists it equals the
pointwise minimum over static designs of their least radii, attained by one design at every mode
at once, with a saddle pair (worst switching rule, optimal design). The nested strategy iteration
of min_max_networks.py computes it. Otherwise a switching rule and a trap set certify that every
static design leaves some radius unbounded. Deciding which case occurs is polynomial-time
equivalent to mean-payoff games (min-max-networks.md, Section 4), so no polynomial bound on the
iteration is claimed.
"""

from __future__ import annotations

import json
import sys
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any

import least_radius as lr  # Puts RiccatiFiltering/algorithms on sys.path.
import min_max_networks as mm  # noqa: E402
from max_coupled_networks import INF, ZERO, Mobius, Surd  # noqa: E402


@dataclass(slots=True)
class Game:
    """The compiled min-max network with the domain names of its parts."""

    modes: list[str]
    network: mm.Network
    entry: list[int]    # Vertex of the entry radius of each mode.
    design: list[int]   # Vertex of the design point of each mode.
    kind: list[str]     # Per edge: "transition" or "law".


def compile_game(request: Mapping[str, Any]) -> Game:
    modes = list(request.get("modes", []))
    for t in request.get("transitions", []):
        for end in (t["source"], t["target"]):
            if end not in modes:
                modes.append(end)
    for m, laws in request.get("designs", {}).items():
        for law in [m] + [x["reads"] for x in laws if "reads" in x]:
            if law not in modes:
                modes.append(law)
    k = len(modes)
    names = modes + [f"design {m}" for m in modes]
    entry, design = list(range(k)), list(range(k, 2 * k))
    position = {m: i for i, m in enumerate(modes)}
    constants: list[Any] = [ZERO] * k + [INF] * k
    for m, value in request.get("floors", {}).items():
        constants[position[m]] = Surd(lr.nonnegative(value))
    edges, kind = [], []
    for i, t in enumerate(request.get("transitions", [])):
        mapping = Mobius.make(lr.nonnegative(t.get("gain", 0)), lr.nonnegative(t.get("offset", 0)),
                              0, 1)
        edges.append(mm.Edge(design[position[t["source"]]], entry[position[t["target"]]],
                             mapping, str(t.get("id", f"{t['source']}->{t['target']}#{i}"))))
        kind.append("transition")
    designs = request.get("designs", {})
    for m in modes:
        laws = designs.get(m, [{"id": f"{m}: keep", "reads": m, "gain": 1}])
        for j, law in enumerate(laws):
            if "fallback" in law:
                value = Surd(lr.nonnegative(law["fallback"]))
                current = constants[design[position[m]]]
                constants[design[position[m]]] = value if current is INF or \
                    mm.compare(value, current) < 0 else current
                continue
            mapping = Mobius.make(lr.nonnegative(law.get("gain", 0)),
                                  lr.nonnegative(law.get("offset", 0)), 0, 1)
            edges.append(mm.Edge(entry[position[law["reads"]]], design[position[m]], mapping,
                                 str(law.get("id", f"{m}: law {j}"))))
            kind.append("law")
    is_min = [False] * k + [True] * k
    return Game(modes, mm.Network(names, edges, is_min, constants), entry, design, kind)


def fallback_name(game: Game, mode: int) -> str:
    return f"{game.modes[mode]}: fallback"


# -------------------------------------------------------------------------- certificates

def design_network(game: Game, tau: Sequence[int | None]) -> lr.Comparison:
    """The max-only comparison of one static design (tau per vertex at design points)."""
    network = game.network
    floors = [Fraction(0) if c is INF else c.p for c in network.constants]
    laws = []
    for index, edge in enumerate(network.edges):
        target = edge.target
        if network.is_min[target] and tau[target] != index:
            continue
        laws.append(lr.Law(edge.source, edge.target, edge.mapping.a, edge.mapping.b, None,
                           edge.name))
    for v in game.design:
        if tau[v] is not None:
            floors[v] = Fraction(0)
    return lr.Comparison(network.vertices, floors, laws)


@dataclass(slots=True)
class Trap:
    """Every static design is unbounded on `members` under the switching rule `sigma`."""

    members: list[int]
    sigma: dict[int, int]        # Entry vertex -> chosen transition (edge index).
    gauge: dict[int, Fraction]   # gain * g_source >= g_target on every trap edge.


def trap_certificate(game: Game, sigma: Sequence[int | None], members: Sequence[int]) -> Trap:
    network = game.network
    inside = set(members)
    arcs = []
    for v in members:
        options = network.incoming[v] if network.is_min[v] else [sigma[v]]
        for index in options:
            assert index is not None, "a trap entry follows a transition"
            arcs.append(index)
    gauge = {v: Fraction(1) for v in members}
    for _ in range(len(members) + 1):
        changed = False
        for index in arcs:
            edge = network.edges[index]
            assert edge.source in inside and edge.mapping.a > 0 and edge.mapping.c == 0
            candidate = gauge[edge.source] * edge.mapping.a / edge.mapping.d
            if candidate < gauge[edge.target]:
                gauge[edge.target], changed = candidate, True
        if not changed:
            break
    else:
        raise AssertionError("a trap contains a contracting cycle")
    return Trap(sorted(inside), {v: sigma[v] for v in members if not network.is_min[v]}, gauge)


@dataclass(slots=True)
class Outcome:
    status: str  # "equilibrium", "unbounded for every design" or "condition (K) fails"
    game: Game
    values: list[Any] | None = None
    sigma: list[int | None] | None = None
    tau: list[int | None] | None = None
    design_radius: list[Any] | None = None
    trap: Trap | None = None
    violating_cycle: list[int] | None = None
    iterations: tuple[int, int] = (0, 0)


def solve(game: Game, variant: str | None = None) -> Outcome:
    """The equilibrium with its saddle pair, a trap certificate, or the (K) violation.

    Variants for the checker (deliberately wrong): "naive inner" starts the minimizer's descent
    from the all-constant strategy; "greedy" picks each law by its value at the floors alone;
    "one design trap" reports unbounded modes for one design instead of the best response.
    """
    network = game.network
    violation = mm.condition_k(network)
    if violation is not None:
        return Outcome("condition (K) fails", game, violating_cycle=violation)
    if variant == "greedy":
        floors = [ZERO if c is INF else c for c in network.constants]
        tau: list[int | None] = [None] * len(floors)
        for v in game.design:
            best, choice = network.constants[v], None
            for index in network.incoming[v]:
                candidate = network.option_value(v, index, floors)
                if mm.compare(candidate, best) < 0:
                    best, choice = candidate, index
            tau[v] = choice
        radius = lr.least_radius(design_network(game, tau))
        return Outcome("equilibrium", game, radius, [None] * len(floors), tau, radius)
    solution = mm.solve(network, naive_inner=variant == "naive inner")
    iterations = (solution.outer, solution.inner)
    if solution.status == "finite":
        values = [x.p for x in solution.values]
        radius = lr.least_radius(design_network(game, solution.tau))
        assert radius == values, "the optimal design attains the equilibrium at every mode"
        return Outcome("equilibrium", game, values, solution.sigma, solution.tau, radius,
                       iterations=iterations)
    members = list(solution.witness)
    if variant == "one design trap":
        tau0 = [None if not network.is_min[v] or not network.incoming[v]
                else network.incoming[v][0] for v in range(len(network.vertices))]
        choice = [tau0[v] if network.is_min[v] else solution.sigma[v]
                  for v in range(len(network.vertices))]
        values = mm.evaluate(network, choice)
        members = [v for v, x in enumerate(values) if x is INF]
        return Outcome("unbounded for every design", game, sigma=solution.sigma,
                       trap=Trap(members, {}, {}), iterations=iterations)
    trap = trap_certificate(game, solution.sigma, members)
    return Outcome("unbounded for every design", game, sigma=solution.sigma, trap=trap,
                   iterations=iterations)


# ------------------------------------------------------------------------------- reporting

def report(outcome: Outcome) -> dict[str, Any]:
    game = outcome.game
    network = game.network
    names = network.vertices
    out: dict[str, Any] = {"status": outcome.status}
    if outcome.status == "condition (K) fails":
        out["violating_cycle"] = [network.edges[i].name for i in outcome.violating_cycle or []]
        out["reason"] = ("every offset on this closed walk is zero and its gain product is at "
                         "least one, so several equilibria may coexist")
        return out
    if outcome.status == "equilibrium":
        assert outcome.values is not None and outcome.tau is not None and outcome.sigma
        modes = {}
        for m, mode in enumerate(game.modes):
            e, d = game.entry[m], game.design[m]
            choice, worst = outcome.tau[d], outcome.sigma[e]
            modes[mode] = {
                "entry_radius": lr.show(outcome.values[e]),
                "designed_radius": lr.show(outcome.values[d]),
                "optimal_law": fallback_name(game, m) if choice is None
                else network.edges[choice].name,
                "worst_entry": "floor" if worst is None else network.edges[worst].name,
            }
        out["modes"] = modes
        out["note"] = ("the optimal static design attains the minimum least radius at every "
                       "mode at once; (worst_entry, optimal_law) is a saddle pair")
    else:
        assert outcome.trap is not None
        trap = outcome.trap
        out["unbounded"] = [names[v] for v in trap.members]
        out["switching_rule"] = {names[v]: network.edges[i].name for v, i in trap.sigma.items()}
        out["trap_gauge"] = {names[v]: str(g) for v, g in trap.gauge.items()}
        out["note"] = ("under this switching rule every design law available inside the trap "
                       "reads a trap mode, and every closed walk in the trap amplifies error")
    out["iterations"] = {"outer": outcome.iterations[0], "inner": outcome.iterations[1]}
    return out


DEMOS: dict[str, dict[str, Any]] = {
    "observer or sensor": {
        "modes": ["cruise", "dock"],
        "floors": {"cruise": "1/2"},
        "transitions": [
            {"id": "cruise->dock", "source": "cruise", "target": "dock", "gain": 2, "offset": 1},
            {"id": "dock->cruise", "source": "dock", "target": "cruise", "gain": "1/2",
             "offset": "1/2"},
            {"id": "dock->dock", "source": "dock", "target": "dock", "gain": 1, "offset": 1},
        ],
        "designs": {
            "cruise": [{"id": "cruise: observer", "reads": "cruise", "gain": "1/2",
                        "offset": "1/4"},
                       {"id": "cruise: sensor", "reads": "dock", "gain": "1/8", "offset": 1}],
            "dock": [{"id": "dock: observer", "reads": "dock", "gain": "3/4"},
                     {"id": "dock: reset", "fallback": 2}],
        },
    },
    "no design keeps the error bounded": {
        "modes": ["p", "q"],
        "transitions": [
            {"id": "p->q", "source": "p", "target": "q", "gain": 2, "offset": 1},
            {"id": "q->p", "source": "q", "target": "p", "gain": 1, "offset": "1/2"},
        ],
        "designs": {"q": [{"id": "q: slow", "reads": "q", "gain": 1},
                          {"id": "q: cross", "reads": "p", "gain": "3/2"}]},
    },
    "neutral loop": {
        "modes": ["v"],
        "transitions": [{"id": "v->v", "source": "v", "target": "v", "gain": 1}],
    },
}


def main() -> None:
    arguments = sys.argv[1:]
    if len(arguments) > 1 or arguments == ["--help"]:
        print("usage: python3 design_switching.py [instance.json | -]")
        return
    if not arguments:
        for name, request in DEMOS.items():
            print(f"# {name}")
            print(json.dumps(report(solve(compile_game(request)))))
        return
    request = (json.load(sys.stdin) if arguments[0] == "-" else
               json.loads(Path(arguments[0]).read_text()))
    print(json.dumps(report(solve(compile_game(request))), indent=2))


if __name__ == "__main__":
    main()
