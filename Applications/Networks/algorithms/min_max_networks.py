#!/usr/bin/env python3
"""Exact fixed point of a min-max network of nonnegative Mobius maps.

Vertices are split between a maximizer and a minimizer.  A Max vertex takes
x_v = max(floor_v, max over edges e: u -> v of T_e(x_u)); a Min vertex takes
x_v = min(ceiling_v, min over edges e: u -> v of T_e(x_u)).  Under the cycle condition (K) --
every simple cycle composite h has h(0) > 0, or h(y) < y for all y > 0 -- there is at most one
finite fixed point, and it is the least fixed point.  Nested strategy iteration computes it
exactly, or proves that no finite fixed point exists.
"""

from __future__ import annotations

import json
import sys
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any

from max_coupled_networks import (INF, ZERO, Mobius, Number, Surd, compare, edge_map, find_cycle,
                                  nonnegative)


@dataclass(frozen=True, slots=True)
class Edge:
    source: int
    target: int
    mapping: Mobius
    name: str


def is_bounded(mapping: Mobius) -> bool:
    """T(oo) < oo: a saturating map or a constant."""
    return mapping.c > 0 or mapping.a == 0


class Network:
    def __init__(self, vertices: Sequence[str], edges: Sequence[Edge], is_min: Sequence[bool],
                 constants: Sequence[Number]):
        self.vertices = list(vertices)
        self.edges = list(edges)
        self.is_min = list(is_min)
        # Floor at a Max vertex, ceiling at a Min vertex (possibly INF, meaning none).
        self.constants = list(constants)
        self.incoming: list[list[int]] = [[] for _ in self.vertices]
        for index, edge in enumerate(self.edges):
            self.incoming[edge.target].append(index)

    @classmethod
    def from_json(cls, request: Mapping[str, Any]) -> Network:
        names = list(request.get("vertices", []))
        for edge in request["edges"]:
            for end in (edge["source"], edge["target"]):
                if end not in names:
                    names.append(end)
        position = {name: index for index, name in enumerate(names)}
        minimizers = set(request.get("min_vertices", []))
        is_min = [name in minimizers for name in names]
        constants: list[Number] = [INF if flag else ZERO for flag in is_min]
        for name, value in request.get("floors", {}).items():
            if is_min[position[name]]:
                raise ValueError(f"{name} is a Min vertex; give it a ceiling")
            constants[position[name]] = Surd(nonnegative(value))
        for name, value in request.get("ceilings", {}).items():
            if not is_min[position[name]]:
                raise ValueError(f"{name} is a Max vertex; give it a floor")
            constants[position[name]] = (INF if value in (None, "infinity")
                                         else Surd(nonnegative(value)))
        edges = [Edge(position[e["source"]], position[e["target"]], edge_map(e),
                      str(e.get("id", index))) for index, e in enumerate(request["edges"])]
        return cls(names, edges, is_min, constants)

    def option_value(self, vertex: int, choice: int | None, values: Sequence[Number]) -> Number:
        if choice is None:
            return self.constants[vertex]
        edge = self.edges[choice]
        return edge.mapping(values[edge.source])

    def bellman(self, values: Sequence[Number]) -> list[Number]:
        result = []
        for vertex in range(len(self.vertices)):
            best = self.constants[vertex]
            for index in self.incoming[vertex]:
                candidate = self.option_value(vertex, index, values)
                if compare(candidate, best) * (-1 if self.is_min[vertex] else 1) > 0:
                    best = candidate
            result.append(best)
        return result


# --- Condition (K) -------------------------------------------------------------------------


def condition_k(network: Network) -> list[int] | None:
    """None if (K) holds, else the edge indices of a simple cycle violating it.

    A cycle composite has h(0) = 0 exactly when every edge has b = 0.  On such edges with a > 0
    the composite is a*y/(c*y + d) with slope a/d at 0 equal to the product of the edge slopes,
    and it lies below the identity on (0, oo) iff that product is below 1, or equals 1 with some
    c > 0.  Multiplicative Bellman-Ford finds a product above 1, and otherwise a potential whose
    tight edges carry every product-one cycle.
    """
    arcs = [(e.source, e.target, i) for i, e in enumerate(network.edges)
            if e.mapping.b == 0 and e.mapping.a > 0]
    n = len(network.vertices)
    potential = [Fraction(1)] * n
    pred: list[int | None] = [None] * n
    relaxed = -1
    for _ in range(n + 1):
        relaxed = -1
        for source, target, index in arcs:
            gain = network.edges[index].mapping.a / network.edges[index].mapping.d
            if potential[source] * gain > potential[target]:
                potential[target], pred[target], relaxed = potential[source] * gain, index, target
        if relaxed < 0:
            break
    if relaxed >= 0:
        return predecessor_cycle(network, pred, relaxed)
    critical = [(s, t, i) for s, t, i in arcs if network.edges[i].mapping.c == 0
                and potential[s] * network.edges[i].mapping.a / network.edges[i].mapping.d
                == potential[t]]
    return find_cycle(range(n), critical)


def predecessor_cycle(network: Network, pred: Sequence[int | None], start: int) -> list[int]:
    vertex = start
    for _ in range(len(network.vertices)):
        vertex = network.edges[pred[vertex]].source  # type: ignore[index]
    cycle, current = [], vertex
    while True:
        index = pred[current]
        cycle.append(index)
        current = network.edges[index].source  # type: ignore[index]
        if current == vertex:
            return list(reversed(cycle))  # type: ignore[arg-type]


# --- Strategy-pair evaluation --------------------------------------------------------------


def evaluate(network: Network, choice: Sequence[int | None]) -> list[Number]:
    """Least fixed point of the operator in which every vertex keeps one option.

    The policy graph is functional: each closed walk's base takes the least fixed point of its
    holonomy in [0, oo], and the rest is propagated along the chosen edges.
    """
    n = len(network.vertices)
    values: list[Number | None] = [None] * n
    pred = [None if c is None else network.edges[c].source for c in choice]
    state = [0] * n
    for start in range(n):
        chain, vertex = [], start
        while vertex is not None and state[vertex] == 0:
            state[vertex] = 1
            chain.append(vertex)
            vertex = pred[vertex]
        if vertex is not None and state[vertex] == 1:
            cycle = chain[chain.index(vertex):]
            holonomy = Mobius.make(1, 0, 0, 1)
            for member in reversed(cycle):
                holonomy = network.edges[choice[member]].mapping.after(holonomy)  # type: ignore
            values[vertex] = holonomy.least_fixed_point_above(ZERO)
        for member in chain:
            state[member] = 2
    for start in range(n):
        stack, vertex = [], start
        while values[vertex] is None:
            stack.append(vertex)
            if pred[vertex] is None:
                break
            vertex = pred[vertex]  # type: ignore[assignment]
        for member in reversed(stack):
            values[member] = network.option_value(member, choice[member], values)  # type: ignore
    return values  # type: ignore[return-value]


# --- Inner problem: the minimizer's best response ------------------------------------------


def finite_start(network: Network, sigma: Sequence[int | None]
                 ) -> tuple[list[int | None], list[int]]:
    """A Min strategy tau with lfp(B_{sigma,tau}) finite wherever lfp(B_sigma) is finite.

    Returns tau and the vertices where lfp(B_sigma) is infinite.  A vertex is finite when it
    keeps a finite constant or a bounded edge, when its option (all options at a Min vertex)
    reaches a finite vertex, or when it lies on a cycle of the remaining graph whose affine
    gains multiply to less than 1.
    """
    n = len(network.vertices)
    tau: list[int | None] = [None] * n
    finite = [False] * n
    for v in range(n):
        if not network.is_min[v]:
            c = sigma[v]
            finite[v] = c is None or is_bounded(network.edges[c].mapping)
        elif network.constants[v] is not INF:
            finite[v] = True
        else:
            for index in network.incoming[v]:
                if is_bounded(network.edges[index].mapping):
                    finite[v], tau[v] = True, index
                    break
    while True:
        changed = True
        while changed:
            changed = False
            for v in range(n):
                if finite[v]:
                    continue
                options = network.incoming[v] if network.is_min[v] else [sigma[v]]
                for index in options:
                    if finite[network.edges[index].source]:  # type: ignore[index]
                        finite[v], changed = True, True
                        if network.is_min[v]:
                            tau[v] = index
                        break
        rest = [v for v in range(n) if not finite[v]]
        if not rest:
            return tau, []
        arcs = [(network.edges[i].source, v, i) for v in rest
                for i in (network.incoming[v] if network.is_min[v] else [sigma[v]])]
        cycle = contracting_cycle(network, rest, arcs)  # type: ignore[arg-type]
        if cycle is None:
            return tau, rest
        for index in cycle:
            target = network.edges[index].target
            finite[target] = True
            if network.is_min[target]:
                tau[target] = index


def contracting_cycle(network: Network, rest: Sequence[int],
                      arcs: Sequence[tuple[int, int, int]]) -> list[int] | None:
    """A simple cycle with product of slopes a/d below 1, by multiplicative Bellman-Ford."""
    dist = {v: Fraction(1) for v in rest}
    pred: list[int | None] = [None] * len(network.vertices)
    relaxed = -1
    for _ in range(len(rest) + 1):
        relaxed = -1
        for source, target, index in arcs:
            m = network.edges[index].mapping
            if dist[source] * m.a / m.d < dist[target]:
                dist[target], pred[target], relaxed = dist[source] * m.a / m.d, index, target
        if relaxed < 0:
            return None
    return predecessor_cycle(network, pred, relaxed)


@dataclass(slots=True)
class Response:
    values: list[Number]
    tau: list[int | None]
    infinite: list[int]
    iterations: int


def best_response(network: Network, sigma: Sequence[int | None],
                  tau: list[int | None] | None = None) -> Response:
    """lfp(B_sigma) by descending Min-strategy iteration from a finite start."""
    if tau is None:
        tau, infinite = finite_start(network, sigma)
        if infinite:
            return Response([], tau, infinite, 0)
    n = len(network.vertices)
    iterations = 0
    while True:
        choice = [tau[v] if network.is_min[v] else sigma[v] for v in range(n)]
        values = evaluate(network, choice)
        iterations += 1
        changed = False
        for v in range(n):
            if not network.is_min[v]:
                continue
            best = values[v]
            for option in [None, *network.incoming[v]]:
                candidate = network.option_value(v, option, values)
                if compare(candidate, best) < 0:
                    best, tau[v], changed = candidate, option, True
        if not changed:
            return Response(values, tau, [], iterations)


# --- Outer problem: max-strategy improvement -----------------------------------------------


@dataclass(slots=True)
class Solution:
    status: str  # "finite", "no finite fixed point", or "condition fails"
    values: list[Number]
    sigma: list[int | None]
    tau: list[int | None]
    outer: int
    inner: int
    witness: list[int]  # Infinite vertices, or the edges of a cycle violating (K).


def solve(network: Network, *, naive_inner: bool = False) -> Solution:
    """Unique finite fixed point under (K), by ascending Max-strategy improvement.

    Each Max strategy sigma is evaluated by the minimizer's best response lfp(B_sigma).  With
    naive_inner the best response starts from the all-constant Min strategy instead of a finite
    one; that variant can stop at a fixed point with infinite values and exists only so that the
    checker can show it fails.
    """
    n = len(network.vertices)
    violation = condition_k(network)
    if violation is not None:
        return Solution("condition fails", [], [], [], 0, 0, violation)
    sigma: list[int | None] = [None] * n
    outer = inner = 0
    while True:
        start = [None] * n if naive_inner else None
        response = best_response(network, sigma, start)
        outer += 1
        inner += response.iterations
        if response.infinite or any(value is INF for value in response.values):
            infinite = response.infinite or [v for v, x in enumerate(response.values) if x is INF]
            return Solution("no finite fixed point", response.values, sigma, response.tau,
                            outer, inner, infinite)
        values, changed = response.values, False
        for v in range(n):
            if network.is_min[v]:
                continue
            best = values[v]
            for option in [None, *network.incoming[v]]:
                candidate = network.option_value(v, option, values)
                if compare(candidate, best) > 0:
                    best, sigma[v], changed = candidate, option, True
        if not changed:
            return Solution("finite", values, sigma, response.tau, outer, inner, [])


# --- Reporting -----------------------------------------------------------------------------


def show(value: Number) -> dict[str, str]:
    if value is INF:
        return {"exact": "infinity", "approx": "inf"}
    return {"exact": str(value), "approx": value.decimal()}


def report(network: Network, solution: Solution) -> dict[str, Any]:
    result: dict[str, Any] = {"status": solution.status}
    if solution.status == "condition fails":
        result["violating_cycle"] = [network.edges[i].name for i in solution.witness]
        return result
    names = network.vertices
    if solution.status == "finite":
        result["values"] = {name: show(x) for name, x in zip(names, solution.values)}
        result["strategies"] = {
            name: ("ceiling" if network.is_min[v] else "floor") if c is None
            else network.edges[c].name
            for v, name in enumerate(names)
            for c in [solution.tau[v] if network.is_min[v] else solution.sigma[v]]}
    else:
        result["infinite_at"] = [names[v] for v in solution.witness]
        result["max_strategy"] = {names[v]: "floor" if solution.sigma[v] is None
                                  else network.edges[solution.sigma[v]].name
                                  for v in range(len(names)) if not network.is_min[v]}
    result["outer_iterations"] = solution.outer
    result["inner_evaluations"] = solution.inner
    return result


DEMOS: dict[str, dict[str, Any]] = {
    # A designer (Min) picks the better of two sensors at each estimator, while the adversary
    # (Max) picks the worst prediction route into each relay.
    "sensor choice": {
        "vertices": ["hub", "relay", "estimator", "backup"],
        "min_vertices": ["estimator", "backup"],
        "floors": {"hub": "1/2"},
        "edges": [
            {"id": "estimator->hub", "source": "estimator", "target": "hub",
             "riccati": [2, 1, None]},
            {"id": "backup->hub", "source": "backup", "target": "hub", "riccati": [1, 2, None]},
            {"id": "hub->relay", "source": "hub", "target": "relay", "riccati": ["3/2", 1, None]},
            {"id": "relay->relay", "source": "relay", "target": "relay",
             "riccati": ["1/2", "1/4", None]},
            {"id": "radar", "source": "relay", "target": "estimator", "riccati": [1, 0, 2]},
            {"id": "camera", "source": "relay", "target": "estimator", "riccati": [1, "1/2", 1]},
            {"id": "slow", "source": "hub", "target": "backup", "riccati": [1, 0, 4]},
        ],
    },
    # A harvester (Min) caps each patch at a quota or at the regrowth of a neighbour; the
    # environment (Max) delivers the best of growth and immigration.
    "harvest": {
        "vertices": ["north", "south", "quota"],
        "min_vertices": ["quota"],
        "ceilings": {"quota": 30},
        "floors": {"north": 2},
        "edges": [
            {"id": "north->north", "source": "north", "target": "north",
             "beverton_holt": [3, 100, 1]},
            {"id": "quota->south", "source": "quota", "target": "south",
             "beverton_holt": [2, 50, 1]},
            {"id": "south->quota", "source": "south", "target": "quota", "map": [1, 0, 0, 1]},
            {"id": "north->quota", "source": "north", "target": "quota", "map": ["1/2", 5, 0, 1]},
            {"id": "south->north", "source": "south", "target": "north", "map": ["1/4", 0, 0, 1]},
        ],
    },
    # Both loops are affine with a positive offset; the minimizer must avoid the expanding one.
    # Descending iteration from the expanding loop stalls at infinity.
    "stall": {
        "vertices": ["v"],
        "min_vertices": ["v"],
        "edges": [
            {"id": "grow", "source": "v", "target": "v", "map": [2, 1, 0, 1]},
            {"id": "shrink", "source": "v", "target": "v", "map": [1, 2, 0, 2]},
        ],
    },
    # The loop 2y has no positive fixed point, yet min(1, 2y) fixes both 0 and 1.
    "two fixed points": {
        "vertices": ["v"],
        "min_vertices": ["v"],
        "ceilings": {"v": 1},
        "edges": [{"id": "double", "source": "v", "target": "v", "map": [2, 0, 0, 1]}],
    },
    "no finite fixed point": {
        "vertices": ["p", "q"],
        "min_vertices": ["q"],
        "edges": [
            {"id": "p->q", "source": "p", "target": "q", "map": [2, 1, 0, 1]},
            {"id": "q->p", "source": "q", "target": "p", "map": [1, 0, 0, 1]},
        ],
    },
}


def main() -> None:
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    if len(sys.argv) > 2 or sys.argv[1:] == ["--help"]:
        print("usage: python3 min_max_networks.py [network.json | -]")
        return
    if len(sys.argv) == 1:
        for name, request in DEMOS.items():
            network = Network.from_json(request)
            print(f"# {name}")
            print(json.dumps(report(network, solve(network))))
        return
    request = (json.load(sys.stdin) if sys.argv[1] == "-" else
               json.loads(Path(sys.argv[1]).read_text()))
    network = Network.from_json(request)
    print(json.dumps(report(network, solve(network)), indent=2))


if __name__ == "__main__":
    main()
