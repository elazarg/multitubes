#!/usr/bin/env python3
"""One-sided germs of the least invariant error radius in a parameter, contracting variant.

Each transition e: u -> v demands r_v >= a_e(theta) r_u + b_e(theta) and each mode has a floor
floor_v(theta), with polynomial a_e, b_e >= 0 near theta0 and floors acting through
max(0, floor_v). The least radius r*(theta) is a finite maximum of lasso values whose cycle seeds
are b_C(theta) / (1 - a_C(theta)), provided every switching cycle contracts at theta0 (gain
product a_C(theta0) < 1, condition (C)). Under (C), offsets may vanish on whole cycles, which
the Yates test of equilibrium_sensitivity.py rejects; the order-by-order recursion of that module
is still valid because every closed walk of tight transitions has slope product a_C(theta0) < 1.

This module subclasses equilibrium_sensitivity.ParametricNetwork, replacing the Yates test by
(C), and reuses its analysis unchanged: exact base solve, tight options, the max-affine systems
of every order (min-affine on the left at odd orders), strategy iteration. It adds the domain
reading: attaining switching lassos on each side, the contractive gauge, and first-order
parameter margins to given budgets.
"""

from __future__ import annotations

import json
import sys
from collections.abc import Mapping
from fractions import Fraction
from pathlib import Path
from typing import Any

import least_radius as lr  # Puts RiccatiFiltering/algorithms on sys.path.
import equilibrium_sensitivity as es  # noqa: E402


class ContractingNetwork(es.ParametricNetwork):
    """A parametric affine radius comparison whose admissibility test is (C), not (Y)."""

    contraction: lr.Contraction | None = None
    budgets: dict[int, Fraction] = {}

    @classmethod
    def from_domain(cls, request: Mapping[str, Any]) -> ContractingNetwork:
        names = list(request.get("modes", []))
        for law in request["transitions"]:
            for end in (law["source"], law["target"]):
                if end not in names:
                    names.append(end)
        position = {name: index for index, name in enumerate(names)}
        floors: list[es.Poly] = [[] for _ in names]
        for name, value in request.get("floors", {}).items():
            floors[position[name]] = es.polynomial(value)
        edges = [es.ParametricEdge(position[law["source"]], position[law["target"]],
                                   str(law.get("id", f"{law['source']}->{law['target']}#{i}")),
                                   (es.polynomial(law.get("gain", 0)),
                                    es.polynomial(law.get("offset", 0)), [], [Fraction(1)]))
                 for i, law in enumerate(request["transitions"])]
        network = cls(names, edges, floors, es.rational(request.get("theta0", 0)))
        network.budgets = {position[name]: es.rational(value)
                           for name, value in request.get("budgets", {}).items()}
        return network

    def comparison_at(self, theta: Fraction) -> lr.Comparison:
        laws = [lr.Law(e.source, e.target, es.poly_eval(e.matrix[0], theta),
                       es.poly_eval(e.matrix[1], theta), None, e.name) for e in self.edges]
        floors = [max(Fraction(0), es.poly_eval(f, theta)) for f in self.floors]
        return lr.Comparison(self.vertices, floors, laws)

    def yates_violation(self) -> str | None:
        """Condition (C): every closed walk has gain product below one at theta0."""
        self.contraction = lr.contraction(self.comparison_at(self.theta0))
        if self.contraction.holds:
            return None
        names = [self.edges[i].name for i in self.contraction.cycle or []]
        return (f"the switching cycle {names} has gain product {self.contraction.cycle_gain} >= 1"
                " at theta0, so (C) fails")


class UncheckedNetwork(ContractingNetwork):
    """A deliberately wrong variant that accepts every network; kept for the checker."""

    def yates_violation(self) -> str | None:
        return None


def attaining_lasso(network: es.ParametricNetwork, side: es.SideGerm, vertex: int
                    ) -> dict[str, Any]:
    """Follow options attaining the top order backwards to a seed or a cycle of them.

    The lasso's value agrees with r*_v to the computed order on that side: an attaining cycle's
    jet is the unique fixed point of its jet holonomy, which is the jet of b_C / (1 - a_C).
    """
    backwards: list[int] = []
    current, seen = vertex, {vertex: 0}
    while True:
        options = side.attaining[current]
        seed = next((o for o in options if o.kind in ("floor", "zero")), None)
        if seed is not None:
            return {"kind": seed.kind, "seed_mode": network.vertices[current],
                    "path": [network.edges[i].name for i in reversed(backwards)]}
        index = options[0].edge
        assert index is not None
        backwards.append(index)
        current = network.edges[index].source
        if current in seen:
            cycle = backwards[seen[current]:][::-1]
            path = backwards[:seen[current]][::-1]
            return {"kind": "cycle", "seed_mode": network.vertices[current],
                    "cycle": [network.edges[i].name for i in cycle],
                    "path": [network.edges[i].name for i in path]}
        seen[current] = len(backwards)


def first_order_margins(network: ContractingNetwork, result: es.Sensitivity) -> dict[str, Any]:
    """Distance in theta to the first budget breach, to first order, on each side."""
    out: dict[str, Any] = {}
    assert result.right and result.left
    for side, germ, sign in (("right", result.right, 1), ("left", result.left, -1)):
        best: tuple[Fraction, str] | None = None
        for vertex, budget in network.budgets.items():
            value = germ.coefficients[vertex][0]
            slope = germ.coefficients[vertex][1] * sign if result.order >= 1 else None
            if value > budget:
                best = (Fraction(0), network.vertices[vertex])
                break
            if slope is not None and slope.sign() > 0:
                distance = (es.Num(value.field, {0: budget}) - value) / slope
                assert not [m for m in distance.terms if m], "affine data give rationals"
                step = distance.terms.get(0, Fraction(0))
                if best is None or step < best[0]:
                    best = (step, network.vertices[vertex])
        out[side] = None if best is None else {"distance": str(best[0]), "binding_mode": best[1]}
    return out


def analyze(network: ContractingNetwork, order: int, **variant: bool) -> es.Sensitivity:
    """The reused analysis of equilibrium_sensitivity.py with (C) as the admissibility test."""
    return es.analyze(network, order, **variant)


def report(network: ContractingNetwork, result: es.Sensitivity) -> dict[str, Any]:
    out = es.report(result)
    if result.status != "finite":
        return out
    out["modes"] = out.pop("vertices")
    assert result.right and result.left
    for vertex, name in enumerate(network.vertices):
        out["modes"][name]["lasso_right"] = attaining_lasso(network, result.right, vertex)
        out["modes"][name]["lasso_left"] = attaining_lasso(network, result.left, vertex)
    verdict = network.contraction
    assert verdict is not None and verdict.holds
    out["contractive_gauge"] = {"rate": str(verdict.rate), "gauge": {
        name: str(g) for name, g in zip(network.vertices, verdict.gauge or [])}}
    if network.budgets:
        out["first_order_margins"] = first_order_margins(network, result)
    return out


DEMOS: dict[str, dict[str, Any]] = {
    "standby and sensor restart": {
        "theta0": 0,
        "order": 3,
        "modes": ["A", "B", "C", "S"],
        "floors": {"C": ["3/2", 1]},
        "budgets": {"A": 2, "B": 5},
        "transitions": [
            {"id": "A->B", "source": "A", "target": "B", "gain": 2, "offset": 1},
            {"id": "B->A", "source": "B", "target": "A", "gain": "1/8", "offset": 1},
            {"id": "C->A", "source": "C", "target": "A", "gain": 1},
            {"id": "S->S", "source": "S", "target": "S", "gain": "1/2", "offset": [0, 0, 1]},
            {"id": "S->B", "source": "S", "target": "B", "gain": 4, "offset": [4, 2]},
        ],
    },
    "parametric germs counterexample 6": {
        "theta0": 0,
        "order": 2,
        "modes": ["v"],
        "transitions": [{"id": "v->v", "source": "v", "target": "v", "gain": "1/2",
                         "offset": ["1/2", "1/2"]}],
    },
}


def main() -> None:
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    arguments = sys.argv[1:]
    order = None
    if "--order" in arguments:
        position = arguments.index("--order")
        order = int(arguments[position + 1])
        del arguments[position:position + 2]
    if len(arguments) > 1 or arguments == ["--help"]:
        print("usage: python3 radius_germs.py [instance.json | -] [--order K]")
        return
    requests = DEMOS if not arguments else {"input": json.load(sys.stdin) if arguments[0] == "-"
                                            else json.loads(Path(arguments[0]).read_text())}
    for name, request in requests.items():
        network = ContractingNetwork.from_domain(request)
        result = analyze(network, order if order is not None else int(request.get("order", 2)))
        if not arguments:
            print(f"# {name}")
        print(json.dumps(report(network, result), indent=1))


if __name__ == "__main__":
    main()
