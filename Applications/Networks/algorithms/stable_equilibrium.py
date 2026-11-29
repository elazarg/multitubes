#!/usr/bin/env python3
"""Which fixed point of a max-coupled Mobius network is a stable equilibrium.

The dynamics x <- B(x), with B(x)_v = max(floor_v, max over edges e: u -> v of T_e(x_u)), are
taken in the normal form of mobius_fixed_levels, where every edge map is a nonnegative Mobius map
of [0, oo]. A finite fixed point y is linearly stable when every closed walk of edges tight at y
has slope product below one, and unstable when one has product above one; exact multiplicative
Bellman-Ford decides which. Of all finite fixed points only the greatest can be stable, and it is
stable exactly when its zero set holds no cycle of zero-preserving edges with gain at least one.
"""

from __future__ import annotations

import json
import sys
from collections.abc import Iterator, Mapping, Sequence
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path
from typing import Any

import mobius_fixed_levels as mfl
from equilibrium_sensitivity import Field, Num
from max_coupled_networks import INF, Number, Surd, compare, find_cycle, strong_components

Weight = Num | Fraction


@dataclass(slots=True)
class Verdict:
    """The class of a fixed point, with a closed walk (edge indices) witnessing it."""

    status: str  # "stable", "unstable" or "degenerate"
    cycle: list[int] | None = None
    product: Weight | None = None


def heaviest_cycle(component: Sequence[int], arcs: Sequence[tuple[int, int, int]],
                   weight: Mapping[int, Weight],
                   one: Weight) -> tuple[list[int] | None, dict[int, Weight]]:
    """Multiplicative Bellman-Ford: a cycle with weight product above one, or potentials p
    with p_target >= weight * p_source on every arc."""
    potential: dict[int, Weight] = {v: one for v in component}
    pred: dict[int, int] = {}
    updated = None
    for _ in range(len(component)):
        updated = None
        for source, target, index in arcs:
            candidate = potential[source] * weight[index]
            if candidate > potential[target]:
                potential[target], pred[target], updated = candidate, index, target
        if updated is None:
            return None, potential
    edge_source = {index: source for source, _, index in arcs}
    vertex = updated
    for _ in range(len(component)):
        vertex = edge_source[pred[vertex]]
    cycle, member = [], vertex
    while True:
        cycle.append(pred[member])
        member = edge_source[pred[member]]
        if member == vertex:
            break
    cycle.reverse()
    return cycle, potential


def product_of(cycle: Sequence[int], weight: Mapping[int, Weight], one: Weight) -> Weight:
    result = one
    for index in cycle:
        result = result * weight[index]
    return result


def cycle_test(vertices: Sequence[int], arcs: Sequence[tuple[int, int, int]],
               weight: Mapping[int, Weight], one: Weight, degenerate: bool = True) -> Verdict:
    """Whether some cycle of arcs has weight product above one, exactly one, or none."""
    balanced: list[tuple[list[int], list[tuple[int, int, int]]]] = []
    for component in strong_components(sorted(vertices), arcs):
        members = set(component)
        inner = [(s, t, i) for s, t, i in arcs if s in members and t in members]
        if not inner:
            continue
        cycle, potential = heaviest_cycle(component, inner, weight, one)
        if cycle is not None:
            product = product_of(cycle, weight, one)
            assert product > one, "a predecessor cycle after n rounds has product above one"
            return Verdict("unstable", cycle, product)
        equal = [(s, t, i) for s, t, i in inner if potential[t] == potential[s] * weight[i]]
        balanced.append((component, equal))
    for component, equal in balanced if degenerate else []:
        cycle = find_cycle(sorted(component), equal)
        if cycle is not None:
            return Verdict("degenerate", cycle, product_of(cycle, weight, one))
    return Verdict("stable")


def multiplier_test(network: mfl.Network, point: Sequence[Number], *,
                    slopes_at_point: bool = True) -> Verdict:
    """Linear stability of a finite fixed point from the slope products of its tight cycles.

    slopes_at_point=False (slopes taken at 0) is a deliberately wrong variant, kept for the
    checker's mutation test."""
    numbers = Field()
    values = [numbers.surd(value) for value in point]  # type: ignore[arg-type]
    arcs, weight = [], {}
    for index, edge in enumerate(network.edges):
        m = edge.mapping
        determinant = m.a * m.d - m.b * m.c
        if determinant == 0:
            continue  # A constant map has slope 0 and lies on no expanding cycle.
        if compare(m(point[edge.source]), point[edge.target]) != 0:
            continue
        inverse = (values[edge.source] * m.c + m.d if slopes_at_point else numbers(m.d)).inverse()
        weight[index] = inverse * inverse * determinant
        arcs.append((edge.source, edge.target, index))
    return cycle_test(range(len(network.vertices)), arcs, weight, numbers(1))


def zero_set_test(network: mfl.Network, point: Sequence[Number], *,
                  degenerate: bool = True) -> Verdict:
    """The class of a finite fixed point from the cycles of zero-preserving edges inside its
    zero set, with gains a/d. degenerate=False (gain exactly one ignored) is a deliberately wrong
    variant, kept for the checker's mutation test."""
    zero = [v for v, value in enumerate(point) if compare(value, Surd(Fraction(0))) == 0]
    members = set(zero)
    arcs = [(e.source, e.target, i) for i, e in enumerate(network.edges)
            if e.mapping.b == 0 < e.mapping.a and e.source in members and e.target in members]
    weight = {i: network.edges[i].mapping.a / network.edges[i].mapping.d for _, _, i in arcs}
    return cycle_test(zero, arcs, weight, Fraction(1), degenerate)


@dataclass(slots=True)
class FixedPoint:
    generators: list[int]
    values: list[Number]
    verdict: Verdict


@dataclass(slots=True)
class Stability:
    structure: mfl.Structure
    status: str  # "finite", "continuum" or "no finite fixed point"
    finite_generators: list[int] = field(default_factory=list)
    candidate: FixedPoint | None = None
    selection: Verdict | None = None


def finite(values: Sequence[Number]) -> bool:
    return all(value is not INF for value in values)


def analyze(network: mfl.Network, *, least_candidate: bool = False) -> Stability:
    """The greatest finite fixed point, with its multiplier test and its zero-set test.

    least_candidate=True (testing the least fixed point instead) is a deliberately wrong
    variant, kept for the checker's mutation test."""
    structure = mfl.analyze(network)
    least = structure.least.values
    if not finite(least):
        return Stability(structure, "no finite fixed point")
    finite_generators = [i for i, g in enumerate(structure.generators) if finite(g.values)]
    chosen = [] if least_candidate else finite_generators
    values = structure.point_of(chosen)
    candidate = FixedPoint(chosen, values, multiplier_test(network, values))
    status = "finite" if structure.finite else "continuum"
    selection = zero_set_test(network, values) if status == "finite" else None
    return Stability(structure, status, finite_generators, candidate, selection)


def finite_fixed_points(result: Stability) -> Iterator[list[int]]:
    """Downsets of the finite generators, with polynomial delay; each gives a finite fixed
    point (on a continuum, only the joins of point generators)."""
    below = result.structure.below
    order = sorted(result.finite_generators, key=lambda i: len(below[i]))
    chosen: list[int] = []
    members: set[int] = set()

    def extend(position: int) -> Iterator[list[int]]:
        if position == len(order):
            yield list(chosen)
            return
        yield from extend(position + 1)
        item = order[position]
        if all(lower in members for lower in below[item]):
            chosen.append(item)
            members.add(item)
            yield from extend(position + 1)
            chosen.pop()
            members.discard(item)

    if result.status != "no finite fixed point":
        yield from extend(0)


def classify_point(network: mfl.Network, request_point: Mapping[str, Any]) -> list[Number]:
    """A fixed point given in original coordinates, checked to be finite and fixed."""
    position = {name: index for index, name in enumerate(network.vertices)}
    if set(request_point) != set(network.vertices):
        raise ValueError("the point must give a value for every vertex")
    values = [network.frames[position[name]].to_base(value)
              for name, value in request_point.items()]
    values = [values[list(request_point).index(name)] for name in network.vertices]
    if not finite(values):
        raise ValueError("the point has a value at the top of its interval")
    if not mfl.same(network.bellman(values), values):
        raise ValueError("the point is not a fixed point")
    return values


def verdict_report(network: mfl.Network, verdict: Verdict) -> dict[str, Any]:
    out: dict[str, Any] = {"class": verdict.status}
    if verdict.cycle is not None:
        product = verdict.product
        exact = str(product)
        approx = (product.decimal() if isinstance(product, Num) else
                  f"{float(product):.12g}")  # type: ignore[arg-type]
        out["witness"] = {"cycle": [network.edges[i].name for i in verdict.cycle],
                          "slope_product": {"exact": exact, "approx": approx}}
    return out


def report(network: mfl.Network, result: Stability, limit: int = 64,
           point: Mapping[str, Any] | None = None) -> dict[str, Any]:
    structure = result.structure
    out: dict[str, Any] = {"least_fixed_point": mfl.vector_report(network, structure.least.values),
                           "status": result.status, "solves": structure.solves}
    if point is not None:
        values = classify_point(network, point)
        out["point"] = {"values": mfl.vector_report(network, values),
                        **verdict_report(network, multiplier_test(network, values))}
    if result.candidate is None:
        return out
    listed, counts, total = [], {"stable": 0, "unstable": 0, "degenerate": 0}, 0
    for downset in finite_fixed_points(result):
        total += 1
        if total <= limit:
            values = structure.point_of(downset)
            verdict = multiplier_test(network, values)
            counts[verdict.status] += 1
            listed.append({"generators": sorted(downset),
                           "values": mfl.vector_report(network, values),
                           **verdict_report(network, verdict)})
    out["finite_fixed_points_count"] = total
    out["finite_fixed_points"] = listed
    out["classes_of_listed_points"] = counts
    candidate = result.candidate
    key = ("greatest_finite_fixed_point" if result.selection is not None else
           "join_of_finite_generators")  # On a continuum, rays reach above it.
    out[key] = {"generators": sorted(candidate.generators),
                "values": mfl.vector_report(network, candidate.values),
                "multiplier_test": verdict_report(network, candidate.verdict)}
    if result.selection is not None:
        out[key]["zero_set_test"] = verdict_report(network, result.selection)
        out["stable_equilibrium"] = (mfl.vector_report(network, candidate.values)
                                     if candidate.verdict.status == "stable" else None)
    return out


REGIONS = [
    {"id": "n1->n2", "source": "n1", "target": "n2", "beverton_holt": [2, 20, 0]},
    {"id": "n2->n1", "source": "n2", "target": "n1", "beverton_holt": ["3/2", 16, 0]},
    {"id": "s1->s2", "source": "s1", "target": "s2", "beverton_holt": [2, 12, 0]},
    {"id": "s2->s1", "source": "s2", "target": "s1", "beverton_holt": [2, 10, 0]},
    {"id": "n2->s1", "source": "n2", "target": "s1", "beverton_holt": ["1/2", 30, 0]},
]

DEMOS: dict[str, dict[str, Any]] = {
    "regions": {"vertices": ["n1", "n2", "s1", "s2"], "edges": REGIONS},
    "runaway": {"vertices": ["n1", "n2", "s1", "s2", "weed"],
                "edges": REGIONS + [{"id": "weed->weed", "source": "weed", "target": "weed",
                                     "beverton_holt": [2, None, 0]}]},
    "beliefs": mfl.DEMOS["beliefs"],
}


def main() -> None:
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    arguments = sys.argv[1:]
    limit = 64
    if "--limit" in arguments:
        position = arguments.index("--limit")
        limit = int(arguments[position + 1])
        del arguments[position:position + 2]
    if len(arguments) > 1 or arguments == ["--help"]:
        print("usage: python3 stable_equilibrium.py [network.json | -] [--limit N]")
        return
    if not arguments:
        for name, request in DEMOS.items():
            network = mfl.Network.from_json(request)
            print(f"# {name}")
            print(json.dumps(report(network, analyze(network), limit)))
        return
    request = (json.load(sys.stdin) if arguments[0] == "-" else
               json.loads(Path(arguments[0]).read_text()))
    network = mfl.Network.from_json(request)
    print(json.dumps(report(network, analyze(network), limit, request.get("point")), indent=2))


if __name__ == "__main__":
    main()
