#!/usr/bin/env python3
"""One-sided germs of the equilibrium of a parametric min-max Mobius network.

A Max vertex takes x_v = max(0, floor_v(theta), max over e: u -> v of T_e(x_u)); a Min vertex
takes x_v = min(max(0, ceiling_v(theta)), min over e: u -> v of T_e(x_u)), with no ceiling meaning
+infinity.  Every coefficient of every nonnegative Mobius edge map, every floor and every ceiling
is a polynomial in theta with rational coefficients.

Hypotheses, all checked: (V) every edge map is a nonnegative Mobius map on both sides of theta0;
(K) at theta0 (every simple-cycle composite h has h(0) > 0 or h(y) < y for y > 0), so that the
least fixed point x*(theta0) is the unique finite one and the exact solver applies; (Fin)
x*(theta0) finite; (C) every simple cycle of edges tight at x*(theta0) has slope product < 1.
The strict cycle condition (K+) -- every simple-cycle composite has h(0) > 0 or h'(0) < 1 --
implies (C) and (K) on a neighborhood of theta0; it is reported but not required.

Then x*(theta) (the least fixed point; under (K+) the unique finite one) has right and left
germs of every order.  The right coefficient of order m is the unique solution of the
min-max-affine system on the options tight through order m - 1, with max at Max vertices and min
at Min vertices.  On the left the two operations swap at every vertex at odd orders.  Each system
is a contracting deterministic discounted game, solved exactly by nested strategy iteration
(the minimizer's descent inside the maximizer's ascent) in the multiquadratic field of
equilibrium_sensitivity.py.
"""

from __future__ import annotations

import json
import sys
from collections.abc import Callable, Sequence
from dataclasses import dataclass, field as dc_field
from fractions import Fraction
from pathlib import Path
from typing import Any

import equilibrium_sensitivity as es
import min_max_networks as mmn
from max_coupled_networks import INF, Mobius, Surd, find_cycle

Poly = list[Fraction]
Row = es.Row  # (source or None, shift, slope)


# ------------------------------------------------------------------------------- the network

class MinMaxParametricNetwork:
    """A min-max Mobius network whose coefficients, floors and ceilings are polynomials."""

    def __init__(self, vertices: Sequence[str], edges: Sequence[es.ParametricEdge],
                 is_min: Sequence[bool], floors: Sequence[Poly],
                 ceilings: Sequence[Poly | None], theta0: Fraction):
        self.vertices = list(vertices)
        self.edges = list(edges)
        self.is_min = list(is_min)
        self.floors = list(floors)  # Used at Max vertices; [] is the floor 0.
        self.ceilings = list(ceilings)  # Used at Min vertices; None is no ceiling.
        self.theta0 = theta0

    @classmethod
    def from_json(cls, request: dict[str, Any]) -> MinMaxParametricNetwork:
        names = list(request.get("vertices", []))
        for edge in request["edges"]:
            for end in (edge["source"], edge["target"]):
                if end not in names:
                    names.append(end)
        position = {name: index for index, name in enumerate(names)}
        minimizers = set(request.get("min_vertices", []))
        is_min = [name in minimizers for name in names]
        floors: list[Poly] = [[] for _ in names]
        ceilings: list[Poly | None] = [None for _ in names]
        for name, value in request.get("floors", {}).items():
            if is_min[position[name]]:
                raise ValueError(f"{name} is a Min vertex; give it a ceiling")
            floors[position[name]] = es.polynomial(value)
        for name, value in request.get("ceilings", {}).items():
            if not is_min[position[name]]:
                raise ValueError(f"{name} is a Max vertex; give it a floor")
            ceilings[position[name]] = (None if value in (None, "infinity")
                                        else es.polynomial(value))
        edges = [es.ParametricEdge(position[e["source"]], position[e["target"]],
                                   str(e.get("id", index)), es.edge_matrix(e))
                 for index, e in enumerate(request["edges"])]
        return cls(names, edges, is_min, floors, ceilings, es.rational(request.get("theta0", 0)))

    def at(self, theta: Fraction) -> mmn.Network:
        """The network at one parameter value, constants clipped at 0 as in the model."""
        edges = [mmn.Edge(e.source, e.target,
                          Mobius.make(*(es.poly_eval(p, theta) for p in e.matrix)), e.name)
                 for e in self.edges]
        constants: list[Any] = []
        for v in range(len(self.vertices)):
            if self.is_min[v]:
                c = self.ceilings[v]
                constants.append(INF if c is None
                                 else Surd(max(Fraction(0), es.poly_eval(c, theta))))
            else:
                constants.append(Surd(max(Fraction(0), es.poly_eval(self.floors[v], theta))))
        return mmn.Network(self.vertices, edges, self.is_min, constants)

    def check(self) -> None:
        """(V): every edge map is a nonnegative Mobius map near theta0 on both sides."""
        es.ParametricNetwork(self.vertices, self.edges, self.floors, self.theta0).check()

    def at0(self) -> list[tuple[Fraction, Fraction, Fraction, Fraction]]:
        return [tuple(es.poly_eval(p, self.theta0) for p in e.matrix)  # type: ignore[misc]
                for e in self.edges]

    def k_plus_violation(self) -> list[int] | None:
        """Edges of a simple cycle whose composite at theta0 has h(0) = 0 and h'(0) >= 1."""
        at0 = self.at0()
        arcs = [(e.source, e.target, i) for i, e in enumerate(self.edges)
                if at0[i][1] == 0 and at0[i][0] > 0]
        gains = {i: at0[i][0] / at0[i][3] for _, _, i in arcs}
        return growth_cycle(len(self.vertices), arcs, gains, Fraction(1))


def growth_cycle(n: int, arcs: Sequence[tuple[int, int, int]], gains: dict[int, Any],
                 one: Any) -> list[int] | None:
    """Edge indices of a simple cycle whose gains multiply to >= 1, or None.

    Multiplicative Bellman-Ford: continued relaxation after n rounds exposes a cycle with
    product > 1; otherwise the potential is tight exactly on the edges of product-one cycles."""
    potential = [one] * n
    pred: list[int | None] = [None] * n
    relaxed = -1
    for _ in range(n + 1):
        relaxed = -1
        for source, target, index in arcs:
            candidate = potential[source] * gains[index]
            if candidate > potential[target]:
                potential[target], pred[target], relaxed = candidate, index, target
        if relaxed < 0:
            break
    if relaxed >= 0:
        sources = {i: s for s, _, i in arcs}
        vertex = relaxed
        for _ in range(n):
            vertex = sources[pred[vertex]]  # type: ignore[index]
        cycle, current = [], vertex
        while True:
            index = pred[current]
            cycle.append(index)
            current = sources[index]  # type: ignore[index]
            if current == vertex:
                return list(reversed(cycle))  # type: ignore[arg-type]
    critical = [(s, t, i) for s, t, i in arcs if potential[s] * gains[i] == potential[t]]
    return find_cycle(range(n), critical)


# ---------------------------------------------------------------- contracting min-max systems

def solve_minmax_affine(system: Sequence[Sequence[Row]], maximize: Sequence[bool],
                        ) -> tuple[list[es.Num], list[int], int, int]:
    """The unique solution of z_v = max (maximize[v]) or min over rows of shift + slope*z_source.

    Every cycle of rows must have slope product below one.  Then the operator is a contraction
    in a weighted sup norm, every strategy pair has a unique value, the minimizer's descent for a
    fixed maximizer strategy strictly decreases, and the maximizer's ascent over best responses
    strictly increases.  Returns the solution, the final strategies, and the numbers of outer
    (maximizer) and inner (strategy evaluation) steps."""
    n = len(system)
    strategy = [0] * n
    outer = inner = 0
    while True:
        outer += 1
        while True:  # The minimizer's best response by descent, warm-started.
            values = es.evaluate_affine(system, strategy)
            inner += 1
            changed = False
            for v in range(n):
                if maximize[v]:
                    continue
                best, choice = values[v], strategy[v]
                for index, row in enumerate(system[v]):
                    candidate = es.row_value(row, values)
                    if candidate < best:
                        best, choice = candidate, index
                if choice != strategy[v]:
                    strategy[v], changed = choice, True
            if not changed:
                break
        changed = False
        for v in range(n):
            if not maximize[v]:
                continue
            best, choice = values[v], strategy[v]
            for index, row in enumerate(system[v]):
                candidate = es.row_value(row, values)
                if candidate > best:
                    best, choice = candidate, index
            if choice != strategy[v]:
                strategy[v], changed = choice, True
        if not changed:
            return values, strategy, outer, inner


# ------------------------------------------------------------------------------------- germs

@dataclass(frozen=True, slots=True)
class Option:
    kind: str  # "zero" or "floor" (Max vertices), "ceiling" (Min vertices), or "edge"
    edge: int | None = None


@dataclass(slots=True)
class SideGerm:
    coefficients: list[list[es.Num]]
    attaining: list[list[Option]]
    iterations: list[tuple[int, int]]  # (outer, inner) per order


@dataclass(slots=True)
class Sensitivity:
    network: MinMaxParametricNetwork
    order: int
    status: str  # "finite", "no finite equilibrium", "hypothesis fails",
    #              "degenerate tight cycle"
    reason: str = ""
    k_plus: bool = False
    field: es.Field | None = None
    values: list[es.Num] | None = None
    tight: list[list[Option]] | None = None
    slopes: list[es.Num] | None = None
    right: SideGerm | None = None
    left: SideGerm | None = None
    pair: list[Option] = dc_field(default_factory=list)  # The base solver's tight strategies.


def clipped_jet(p: Poly, theta0: Fraction, order: int, side: str) -> Poly:
    """One-sided germ of max(0, p(theta)): p's Taylor coefficients where p > 0 on that side."""
    full = es.taylor(p, theta0)
    return (es.taylor(p, theta0, order) if es.side_sign(full, side) > 0
            else [Fraction(0)] * (order + 1))


def refine(network: MinMaxParametricNetwork, field: es.Field, series, floors, ceilings,
           slopes, values, start: Sequence[Sequence[Option]], order: int,
           maximize: Callable[[int, int], bool], use_refinement: bool = True) -> SideGerm:
    n = len(values)
    zero = field(0)
    jets = [[value] for value in values]
    options = [list(row) for row in start]
    iterations = []
    for m in range(1, order + 1):
        pool = options if use_refinement else [list(row) for row in start]
        system: list[list[Row]] = []
        for v in range(n):
            rows: list[Row] = []
            for option in pool[v]:
                if option.kind == "zero":
                    rows.append((None, zero, zero))
                elif option.kind == "floor":
                    rows.append((None, field(floors[v][m]), zero))
                elif option.kind == "ceiling":
                    rows.append((None, field(ceilings[v][m]), zero))
                else:
                    source = network.edges[option.edge].source  # type: ignore[index]
                    shift = es.transport(series[option.edge], jets[source][:m] + [zero])[m]
                    rows.append((source, shift, slopes[option.edge]))
            system.append(rows)
        coefficients, _, outer, inner = solve_minmax_affine(
            system, [maximize(v, m) for v in range(n)])
        for v in range(n):
            jets[v].append(coefficients[v])
        options = [[option for option, row in zip(pool[v], system[v])
                    if es.row_value(row, coefficients) == coefficients[v]] for v in range(n)]
        iterations.append((outer, inner))
    return SideGerm(jets, options, iterations)


def analyze(network: MinMaxParametricNetwork, order: int = 2, *, use_refinement: bool = True,
            left_swap: str = "both", max_everywhere: bool = False,
            one_pair: bool = False) -> Sensitivity:
    """Right and left germs of x*(theta) to the given order.

    The keyword arguments select deliberately wrong variants for the checker's mutation tests:
    use_refinement=False draws every order's options from the order-0 tight options;
    left_swap="none", "max" or "min" swaps max and min on the left at no vertex, at Max vertices
    only, or at Min vertices only; max_everywhere=True treats Min vertices as Max vertices in the
    linearized systems; one_pair=True differentiates along the base solver's strategy pair."""
    network.check()
    at_theta0 = network.at(network.theta0)
    violation = mmn.condition_k(at_theta0)
    if violation is not None:
        names = [network.edges[i].name for i in violation]
        return Sensitivity(network, order, "hypothesis fails", f"(K) fails at theta0 on {names}")
    k_plus = network.k_plus_violation() is None
    solution = mmn.solve(at_theta0)
    if solution.status != "finite":
        return Sensitivity(network, order, "no finite equilibrium", solution.status, k_plus)
    field = es.Field()
    values = [field.surd(value) for value in solution.values]
    theta0 = network.theta0
    n = len(values)
    floors = [es.taylor(f, theta0, order) for f in network.floors]
    series = [[es.taylor(p, theta0, order) for p in e.matrix] for e in network.edges]
    ceilings = {side: [clipped_jet(c, theta0, order, side) if c is not None else None
                       for c in network.ceilings] for side in ("right", "left")}
    tight: list[list[Option]] = [[] for _ in range(n)]
    for v, value in enumerate(values):
        if network.is_min[v]:
            c = network.ceilings[v]
            if c is not None and value == max(Fraction(0), es.poly_eval(c, theta0)):
                tight[v].append(Option("ceiling"))
        else:
            if value.sign() == 0:
                tight[v].append(Option("zero"))
            if network.floors[v] and value == floors[v][0]:
                tight[v].append(Option("floor"))
    slopes: list[es.Num] = []
    for index, edge in enumerate(network.edges):
        a, b, c, d = (s[0] for s in series[index])
        denominator = values[edge.source] * c + d
        slopes.append((a * d - b * c) / (denominator * denominator))
        if es.transport(series[index], [values[edge.source]])[0] == values[edge.target]:
            tight[edge.target].append(Option("edge", index))
    arcs = [(network.edges[o.edge].source, v, o.edge) for v in range(n) for o in tight[v]
            if o.kind == "edge" and slopes[o.edge].sign() > 0]  # type: ignore[index]
    degenerate = growth_cycle(n, arcs, {i: slopes[i] for _, _, i in arcs}, field(1))
    pair = []
    for v in range(n):
        choice = solution.tau[v] if network.is_min[v] else solution.sigma[v]
        if choice is not None:
            pair.append(Option("edge", choice))
        elif network.is_min[v]:
            pair.append(Option("ceiling"))
        else:
            pair.append(Option("floor") if Option("floor") in tight[v] else Option("zero"))
    if degenerate is not None:
        names = [network.edges[i].name for i in degenerate]
        return Sensitivity(network, order, "degenerate tight cycle",
                           f"tight cycle {names} has slope product >= 1", k_plus, field, values,
                           tight, slopes, pair=pair)
    start = [[pair[v]] for v in range(n)] if one_pair else tight
    is_max = [(not flag) or max_everywhere for flag in network.is_min]

    def right_mode(v: int, m: int) -> bool:
        return is_max[v]

    def left_mode(v: int, m: int) -> bool:
        swap = m % 2 == 1 and (left_swap == "both" or (left_swap == "max" and is_max[v])
                               or (left_swap == "min" and not is_max[v]))
        return is_max[v] != swap

    right = refine(network, field, series, floors, ceilings["right"], slopes, values, start,
                   order, right_mode, use_refinement)
    left = refine(network, field, series, floors, ceilings["left"], slopes, values, start,
                  order, left_mode, use_refinement)
    return Sensitivity(network, order, "finite", "", k_plus, field, values, tight, slopes,
                       right, left, pair)


# ------------------------------------------------------------------------------------ output

def option_name(network: MinMaxParametricNetwork, option: Option) -> str:
    return option.kind if option.edge is None else network.edges[option.edge].name


def report(result: Sensitivity) -> dict[str, Any]:
    network = result.network
    out: dict[str, Any] = {"theta0": str(network.theta0), "order": result.order,
                           "status": result.status}
    if result.status != "finite":
        out["reason"] = result.reason
        return out
    assert result.field and result.values and result.tight and result.right and result.left
    out["strict_cycle_condition"] = result.k_plus
    out["field"] = [f"sqrt({r})" for r in result.field.radicands]
    vertices: dict[str, Any] = {}
    for v, name in enumerate(network.vertices):
        right, left = result.right.coefficients[v], result.left.coefficients[v]
        agree = 0
        while agree < result.order and right[agree + 1] == left[agree + 1]:
            agree += 1
        vertices[name] = {
            "player": "min" if network.is_min[v] else "max",
            "right": [es.show(c) for c in right],
            "left": [es.show(c) for c in left],
            "differentiable": result.order >= 1 and right[1] == left[1],
            "sides_agree_through_order": agree,
            "tight": [option_name(network, o) for o in result.tight[v]],
            "attaining_right": [option_name(network, o) for o in result.right.attaining[v]],
            "attaining_left": [option_name(network, o) for o in result.left.attaining[v]],
        }
    out["vertices"] = vertices
    out["strategy_iterations_outer_inner"] = {"right": result.right.iterations,
                                             "left": result.left.iterations}
    return out


DEMOS: dict[str, dict[str, Any]] = {
    # A transmitter A meets a rising target against B; B's designer serves A with the cheaper
    # of two tied links.  The Min choice upstream gives the Max vertex A a concave kink.
    "designer link": {
        "theta0": 0, "order": 3,
        "vertices": ["A", "B"], "min_vertices": ["B"], "floors": {"A": "1/2"},
        "edges": [
            {"id": "B->A", "source": "B", "target": "A", "map": [["1/2", "1/2"], [1, 1], 0, 1]},
            {"id": "A->B slow", "source": "A", "target": "B", "map": ["1/2", 1, 0, 1]},
            {"id": "A->B fast", "source": "A", "target": "B", "map": ["2/3", "2/3", 0, 1]},
        ],
    },
    # Three Riccati loops at sqrt(2)/2; an adversary forwards the worse of a and b, a designer
    # the better of a and c; an archive (Min, ceiling 2) takes the better of the two.
    "duel": {
        "theta0": 0, "order": 3,
        "vertices": ["a", "b", "c", "worst", "best", "archive"],
        "min_vertices": ["best", "archive"], "ceilings": {"archive": 2},
        "edges": [
            {"id": "a loop", "source": "a", "target": "a", "riccati": [2, [1, 1], 1]},
            {"id": "b loop", "source": "b", "target": "b", "riccati": [2, [1, 1, 1], 1]},
            {"id": "c loop", "source": "c", "target": "c", "riccati": [2, [1, -1], 1]},
            {"id": "a->worst", "source": "a", "target": "worst", "riccati": [1, 1, None]},
            {"id": "b->worst", "source": "b", "target": "worst", "riccati": [1, 1, None]},
            {"id": "a->best", "source": "a", "target": "best", "riccati": [1, 1, None]},
            {"id": "c->best", "source": "c", "target": "best", "riccati": [1, 1, None]},
            {"id": "worst->archive", "source": "worst", "target": "archive",
             "riccati": [1, "1/2", 2]},
            {"id": "best->archive", "source": "best", "target": "archive",
             "map": [1, 0, 0, 1]},
        ],
    },
    # A tight cycle at 0 through both players (allowed by the second alternative of (K)).
    "unstocked": {
        "theta0": 0, "order": 4,
        "vertices": ["u", "v"], "min_vertices": ["v"], "ceilings": {"v": 3},
        "edges": [
            {"id": "v->u", "source": "v", "target": "u", "map": ["1/2", [0, 0, 1], 0, 1]},
            {"id": "u->v", "source": "u", "target": "v", "map": [1, 0, 0, 1]},
            {"id": "u->v sat", "source": "u", "target": "v", "map": [1, 0, 1, 1]},
        ],
    },
    # Degenerate multiplier 1 on a tight cycle at 0: x*(theta) = |theta|, not linearizable.
    "degenerate": {
        "theta0": 0, "order": 2,
        "vertices": ["v"],
        "edges": [{"id": "loop", "source": "v", "target": "v", "map": [1, [0, 0, 1], 1, 1]}],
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
        print("usage: python3 minmax_sensitivity.py [network.json | -] [--order K]")
        return
    if not arguments:
        for name, request in DEMOS.items():
            result = analyze(MinMaxParametricNetwork.from_json(request),
                             order if order is not None else request.get("order", 2))
            print(f"# {name}")
            print(json.dumps(report(result)))
        return
    request = (json.load(sys.stdin) if arguments[0] == "-" else
               json.loads(Path(arguments[0]).read_text()))
    result = analyze(MinMaxParametricNetwork.from_json(request),
                     order if order is not None else int(request.get("order", 2)))
    print(json.dumps(report(result), indent=2))


if __name__ == "__main__":
    main()
