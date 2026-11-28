#!/usr/bin/env python3
"""Every fixed point of a max-coupled network of increasing Mobius maps.

Each vertex v ranges over a closed interval I_v of the extended line and takes
x_v = max(floor_v, max over edges e: u -> v of T_e(x_u)), where each T_e is a nondecreasing
Mobius map sending I_u continuously into I_v. A Mobius change of coordinates at every vertex
turns each map into a nonnegative Mobius self-map of [0, oo]. There the fixed points are the
coordinatewise maxima of the least fixed point with finitely many join-prime generators, plus
one-parameter rays when a lossless linear cycle has gain exactly one. Values are exact numbers
p + q*sqrt(r).
"""

from __future__ import annotations

import json
import sys
from collections.abc import Iterator, Mapping, Sequence
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path
from typing import Any

from max_coupled_networks import (INF, Edge, Mobius, Number, Surd, compare, edge_map,
                                  find_cycle, growth_cycle, holonomy_of, strong_components)

Matrix = tuple[Fraction, Fraction, Fraction, Fraction]


def rational(value: Any) -> Fraction:
    if not isinstance(value, (int, str, Fraction)):
        raise TypeError("use an integer, rational string, or Fraction")
    return Fraction(value)


def multiply(first: Matrix, second: Matrix) -> Matrix:
    a, b, c, d = first
    e, f, g, h = second
    return (a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h)


def adjugate(matrix: Matrix) -> Matrix:
    a, b, c, d = matrix
    return (d, -b, -c, a)


def image(matrix: Matrix, value: Number) -> Surd | str:
    """The Mobius image of a value in [0, oo] under a matrix with arbitrary rational entries.

    Returns a Surd, or the string "infinity" / "-infinity"."""
    a, b, c, d = matrix
    if value is INF:
        if c != 0:
            return Surd(a / c)
        ratio = a / d
        return "infinity" if ratio > 0 else "-infinity" if ratio < 0 else Surd(b / d)
    top_p, top_q = a * value.p + b, a * value.q
    bottom_p, bottom_q = c * value.p + d, c * value.q
    if bottom_q == 0:
        if bottom_p == 0:
            sign = (top_p > 0) - (top_p < 0)
            return "infinity" if sign > 0 else "-infinity"
        return Surd.make(top_p / bottom_p, top_q / bottom_p, value.r)
    norm = bottom_p * bottom_p - bottom_q * bottom_q * value.r
    return Surd.make((top_p * bottom_p - top_q * bottom_q * value.r) / norm,
                     (top_q * bottom_p - top_p * bottom_q) / norm, value.r)


@dataclass(frozen=True, slots=True)
class Frame:
    """The increasing Mobius bijection phi from [0, oo] onto the closed interval [lo, hi]."""

    lo: Fraction | None
    hi: Fraction | None

    @property
    def matrix(self) -> Matrix:
        if self.lo is not None and self.hi is not None:
            return (self.hi, self.lo, Fraction(1), Fraction(1))
        if self.lo is not None:
            return (Fraction(1), self.lo, Fraction(0), Fraction(1))
        assert self.hi is not None
        return (self.hi, Fraction(-1), Fraction(1), Fraction(0))

    @property
    def standard(self) -> bool:
        return self.lo == 0 and self.hi is None

    def to_base(self, value: Any) -> Number:
        """phi^{-1} of a rational, 'infinity' or '-infinity' lying in [lo, hi]."""
        if value in ("infinity", "-infinity"):
            if (value == "infinity") != (self.hi is None):
                raise ValueError(f"{value} is not an endpoint of [{self.lo}, {self.hi}]")
            return INF if value == "infinity" else Surd(Fraction(0))
        value = rational(value)
        if (self.lo is not None and value < self.lo) or (self.hi is not None and value > self.hi):
            raise ValueError(f"{value} lies outside [{self.lo}, {self.hi}]")
        if self.hi is not None and value == self.hi:
            return INF
        result = image(adjugate(self.matrix), Surd(value))
        assert isinstance(result, Surd)
        return result

    def from_base(self, value: Number) -> Surd | str:
        return image(self.matrix, value)


@dataclass(frozen=True, slots=True)
class TopConstant:
    """The constant map onto the top of the target interval."""


def conjugate(matrix: Matrix, source: Frame, target: Frame) -> Mobius | TopConstant:
    """phi_target^{-1} o T o phi_source as a nonnegative Mobius map of [0, oo]."""
    a, b, c, d = multiply(adjugate(target.matrix), multiply(matrix, source.matrix))
    determinant = a * d - b * c
    bad = ValueError(f"map {list(map(str, matrix))} does not send [{source.lo}, {source.hi}] "
                     f"continuously and monotonically into [{target.lo}, {target.hi}]")
    if determinant < 0:
        raise bad
    if determinant == 0:
        if (a, b, c, d) == (0, 0, 0, 0):
            raise ValueError("the zero matrix is not a map")
        if c != 0:
            value = a / c
        elif d != 0:
            value = b / d
        else:
            return TopConstant()
        if value < 0:
            raise bad
        return Mobius.make(0, value, 0, 1)
    if d < 0:
        a, b, c, d = -a, -b, -c, -d
    if min(a, b, c) < 0 or d <= 0:
        raise bad
    return Mobius.make(a, b, c, d)


def map_matrix(edge: Mapping[str, Any]) -> Matrix:
    if "map" in edge:
        return tuple(rational(value) for value in edge["map"])  # type: ignore[return-value]
    if "bayes" in edge:
        (ratio,) = edge["bayes"]  # p -> L p / ((L - 1) p + 1), a likelihood-ratio update.
        ratio = rational(ratio)
        return (ratio, Fraction(0), ratio - 1, Fraction(1))
    if "flip" in edge:
        (error,) = edge["flip"]  # p -> e + (1 - 2e) p, a binary symmetric relay.
        error = rational(error)
        return (1 - 2 * error, error, Fraction(0), Fraction(1))
    mapping = edge_map(edge)
    return (mapping.a, mapping.b, mapping.c, mapping.d)


class Network:
    """A network in normal form: nonnegative Mobius edge maps on [0, oo], floors in [0, oo]."""

    def __init__(self, vertices: Sequence[str], edges: Sequence[Edge],
                 floors: Sequence[Number], frames: Sequence[Frame]):
        self.vertices = list(vertices)
        self.edges = list(edges)
        self.floors = list(floors)
        self.frames = list(frames)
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
        frames = [Frame(Fraction(0), None) for _ in names]
        for name, (lo, hi) in request.get("intervals", {}).items():
            lo = None if lo is None else rational(lo)
            hi = None if hi is None else rational(hi)
            if lo is None and hi is None or (lo is not None and hi is not None and lo >= hi):
                raise ValueError(f"interval of {name} needs lo < hi and one finite endpoint")
            frames[position[name]] = Frame(lo, hi)
        floors: list[Number] = [Surd(Fraction(0)) for _ in names]
        for name, value in request.get("floors", {}).items():
            floors[position[name]] = frames[position[name]].to_base(value)
        edges = []
        for index, spec in enumerate(request["edges"]):
            source, target = position[spec["source"]], position[spec["target"]]
            mapping = conjugate(map_matrix(spec), frames[source], frames[target])
            name = str(spec.get("id", index))
            if isinstance(mapping, TopConstant):
                floors[target] = INF  # The edge forces the top, like an infinite floor.
                mapping = Mobius.make(0, 0, 0, 1)
            edges.append(Edge(source, target, mapping, name))
        return cls(names, edges, floors, frames)

    def with_floor(self, vertex: int, value: Number) -> Network:
        floors = list(self.floors)
        if compare(value, floors[vertex]) > 0:
            floors[vertex] = value
        return Network(self.vertices, self.edges, floors, self.frames)

    def bellman(self, values: Sequence[Number]) -> list[Number]:
        result: list[Number] = []
        for vertex, incoming in enumerate(self.incoming):
            best = self.floors[vertex]
            for index in incoming:
                edge = self.edges[index]
                candidate = edge.mapping(values[edge.source])
                if compare(candidate, best) > 0:
                    best = candidate
            result.append(best)
        return result


Vector = list[Number]


def evaluate(network: Network, policy: Sequence[int | None], previous: Sequence[Number]) -> Vector:
    """Least fixed point of B_policy above a vector with previous <= B_policy(previous)."""
    n = len(network.vertices)
    values: list[Number | None] = [None] * n
    pred = [None if choice is None else network.edges[choice].source for choice in policy]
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
                holonomy = network.edges[policy[member]].mapping.after(holonomy)  # type: ignore
            values[vertex] = holonomy.least_fixed_point_above(previous[vertex])
        for member in chain:
            state[member] = 2
    for start in range(n):
        stack, vertex = [], start
        while values[vertex] is None:
            stack.append(vertex)
            if pred[vertex] is None:
                break
            vertex = pred[vertex]
        for member in reversed(stack):
            source = pred[member]
            values[member] = (network.floors[member] if source is None else
                              network.edges[policy[member]].mapping(values[source]))  # type: ignore
    return values  # type: ignore[return-value]


@dataclass(slots=True)
class Solution:
    values: Vector
    policy: list[int | None]
    iterations: int


def solve(network: Network, values: Vector | None = None,
          policy: list[int | None] | None = None) -> Solution:
    """Howard policy iteration; a warm start must be a fixed point of B_policy."""
    if values is None or policy is None:
        policy = [None] * len(network.vertices)
        values = list(network.floors)
    iterations = 0
    while True:
        improved, changed = list(policy), False
        for vertex, incoming in enumerate(network.incoming):
            best = values[vertex]
            for index in incoming:
                edge = network.edges[index]
                candidate = edge.mapping(values[edge.source])
                if compare(candidate, best) > 0:
                    best, improved[vertex], changed = candidate, index, True
        if not changed:
            return Solution(values, policy, iterations)
        policy = improved
        values = evaluate(network, policy, values)
        iterations += 1


def leq(first: Sequence[Number], second: Sequence[Number]) -> bool:
    return all(compare(x, y) <= 0 for x, y in zip(first, second))


def same(first: Sequence[Number], second: Sequence[Number]) -> bool:
    return all(compare(x, y) == 0 for x, y in zip(first, second))


def join(first: Sequence[Number], second: Sequence[Number]) -> Vector:
    return [x if compare(x, y) >= 0 else y for x, y in zip(first, second)]


def cyclic(component: Sequence[int], arcs: Sequence[tuple[int, int, int]]) -> bool:
    members = set(component)
    return len(component) > 1 or any(s == t and s in members for s, t, _ in arcs)


@dataclass(slots=True)
class Generator:
    """A join-prime fixed point: the least fixed point with x_base >= seed."""

    kinds: list[str]
    components: list[list[int]]
    base: int
    seed: Number
    values: Vector


@dataclass(slots=True)
class Ray:
    """The fixed points G(p), p in [start, oo], least with x_base >= p; G(p)_base = p."""

    vertices: list[int]
    cycle: list[int]
    base: int
    start: Number
    start_values: Vector
    top_values: Vector


@dataclass(slots=True)
class Structure:
    network: Network
    least: Solution
    generators: list[Generator]
    below: list[list[int]]  # below[i]: generators strictly below generator i.
    rays: list[Ray]
    solves: int = 0
    notes: list[str] = field(default_factory=list)

    @property
    def finite(self) -> bool:
        return all(ray.start is INF for ray in self.rays)

    def raised(self, vertex: int, value: Number) -> Vector:
        """G_vertex(value): the least fixed point with coordinate vertex at least value."""
        least = self.least.values
        if compare(value, least[vertex]) <= 0:
            return list(least)
        network = self.network.with_floor(vertex, value)
        policy = list(self.least.policy)
        policy[vertex] = None
        start = list(least)
        start[vertex] = value
        self.solves += 1
        return solve(network, evaluate(network, policy, start), policy).values

    def represent(self, point: Sequence[Number]) -> Vector:
        """x* joined with every generator below point and the ray points it saturates."""
        result = list(self.least.values)
        for generator in self.generators:
            if leq(generator.values, point):
                result = join(result, generator.values)
        for ray in self.rays:
            value = point[ray.base]
            if compare(value, ray.start) >= 0:
                result = join(result, self.raised(ray.base, value))
        return result

    def downsets(self) -> Iterator[list[int]]:
        """Every downset of the generator order, with polynomial delay."""
        order = sorted(range(len(self.generators)), key=lambda i: len(self.below[i]))
        chosen: list[int] = []
        members: set[int] = set()

        def extend(position: int) -> Iterator[list[int]]:
            if position == len(order):
                yield list(chosen)
                return
            yield from extend(position + 1)
            item = order[position]
            if all(lower in members for lower in self.below[item]):
                chosen.append(item)
                members.add(item)
                yield from extend(position + 1)
                chosen.pop()
                members.discard(item)

        yield from extend(0)

    def point_of(self, downset: Sequence[int]) -> Vector:
        result = list(self.least.values)
        for index in downset:
            result = join(result, self.generators[index].values)
        return result


def analyze(network: Network) -> Structure:
    least = solve(network)
    structure = Structure(network, least, [], [], [])
    x = least.values
    edges = network.edges
    vertices = list(range(len(network.vertices)))
    affine = [(e.source, e.target, i) for i, e in enumerate(edges)
              if e.mapping.c == 0 and e.mapping.a > 0]
    zero_preserving = [(e.source, e.target, i) for i, e in enumerate(edges)
                       if e.mapping.b == 0 and e.mapping.a > 0]
    linear = [arc for arc in affine if edges[arc[2]].mapping.b == 0]
    candidates: list[Generator] = []

    # Seeds at the top: every cyclic component of maps fixing oo.
    for component in strong_components(vertices, affine):
        if cyclic(component, affine):
            base = min(component)
            candidates.append(Generator(["top"], [sorted(component)], base, INF,
                                        structure.raised(base, INF)))

    # Activations of dormant components: zero-preserving maps among zero values.
    zero = {v for v in vertices if compare(x[v], Surd(Fraction(0))) == 0}
    inside = [(s, t, i) for s, t, i in zero_preserving if s in zero and t in zero]
    activation_of: dict[int, Vector | None] = {}
    for component in strong_components(sorted(zero), inside):
        members = set(component)
        arcs = [(s, t, i) for s, t, i in inside if s in members and t in members]
        activation: Vector | None = None
        if arcs:
            cycle, _ = growth_cycle(network, component, arcs)
            if cycle is not None:
                holonomy = holonomy_of(network, cycle)
                base = edges[cycle[0]].source
                seed: Number = (INF if holonomy.c == 0 else
                                Surd((holonomy.a - holonomy.d) / holonomy.c))
                activation = structure.raised(base, seed)
                candidates.append(Generator(["activation"], [sorted(component)], base, seed,
                                            activation))
        for vertex in component:
            activation_of[vertex] = activation

    # Rays: critical classes of lossless linear components whose greatest cycle gain is one.
    for component in strong_components(vertices, linear):
        if not cyclic(component, linear):
            continue
        members = set(component)
        arcs = [(s, t, i) for s, t, i in linear if s in members and t in members]
        cycle, potential = growth_cycle(network, component, arcs)
        if cycle is not None:
            continue  # A gain above one sends every positive seed here to oo.
        tight = [(s, t, i) for s, t, i in arcs
                 if potential[t] == potential[s] * edges[i].mapping.a / edges[i].mapping.d]
        for critical in strong_components(sorted(members), tight):
            if not cyclic(critical, tight):
                continue
            base = min(critical)
            inner = [(s, t, i) for s, t, i in tight if s in critical and t in critical]
            loop = find_cycle([base], inner) or find_cycle(sorted(critical), inner) or []
            if x[base] is INF:
                start: Number = INF
            elif compare(x[base], Surd(Fraction(0))) > 0:
                start = x[base]
            else:
                active = activation_of.get(base)
                start = Surd(Fraction(0)) if active is None else active[base]
            top = structure.raised(base, INF)
            structure.rays.append(Ray(sorted(critical), loop, base, start,
                                      top if start is INF else structure.raised(base, start),
                                      top))

    # Merge equal generators, drop the least fixed point, and order the rest.
    for candidate in candidates:
        if same(candidate.values, x):
            continue
        for existing in structure.generators:
            if same(existing.values, candidate.values):
                existing.kinds += candidate.kinds
                existing.components += candidate.components
                break
        else:
            structure.generators.append(candidate)
    gens = structure.generators
    structure.below = [[j for j in range(len(gens))
                        if j != i and leq(gens[j].values, gens[i].values)]
                       for i in range(len(gens))]
    return structure


def show(frame: Frame, value: Number) -> dict[str, str]:
    result = frame.from_base(value)
    if isinstance(result, str):
        return {"exact": result, "approx": "inf" if result == "infinity" else "-inf"}
    return {"exact": str(result), "approx": result.decimal()}


def vector_report(network: Network, values: Sequence[Number]) -> dict[str, dict[str, str]]:
    return {name: show(frame, value)
            for name, frame, value in zip(network.vertices, network.frames, values)}


def report(structure: Structure, limit: int = 64) -> dict[str, Any]:
    network = structure.network
    names = network.vertices
    gens = structure.generators
    covers = [[gens[j] for j in structure.below[i]
               if not any(j in structure.below[k] for k in structure.below[i])]
              for i in range(len(gens))]
    result: dict[str, Any] = {
        "least_fixed_point": vector_report(network, structure.least.values),
        "status": "finite" if structure.finite else "continuum",
        "generators": [{
            "id": index,
            "kinds": g.kinds,
            "components": [[names[v] for v in comp] for comp in g.components],
            "seed": {"vertex": names[g.base], "value": show(network.frames[g.base], g.seed)},
            "values": vector_report(network, g.values),
            "covers": [gens.index(lower) for lower in covers[index]],
        } for index, g in enumerate(gens)],
        "rays": [{
            "vertices": [names[v] for v in ray.vertices],
            "cycle": [network.edges[i].name for i in ray.cycle],
            "parameter": names[ray.base],
            "from": show(network.frames[ray.base], ray.start),
            "start_values": vector_report(network, ray.start_values),
            "top_values": vector_report(network, ray.top_values),
        } for ray in structure.rays],
    }
    points, count = [], 0
    for downset in structure.downsets():
        count += 1
        if count <= limit:
            points.append({"generators": sorted(downset),
                           "values": vector_report(network, structure.point_of(downset))})
    key = "fixed_points" if structure.finite else "joins_of_generators"
    result[f"{key}_count"] = count
    result[key] = points
    result["solves"] = structure.solves
    return result


DEMOS: dict[str, dict[str, Any]] = {
    "beliefs": {
        "vertices": ["scout", "analyst", "archive", "desk"],
        "intervals": {"scout": [0, 1], "analyst": [0, 1], "archive": [0, 1], "desk": [0, 1]},
        "floors": {"desk": "1/10"},
        "edges": [
            {"id": "scout->analyst", "source": "scout", "target": "analyst", "bayes": [3]},
            {"id": "analyst->scout", "source": "analyst", "target": "scout",
             "map": ["9/10", 0, 0, 1]},
            {"id": "analyst->archive", "source": "analyst", "target": "archive",
             "flip": ["1/10"]},
            {"id": "archive->archive", "source": "archive", "target": "archive",
             "map": ["1/2", 0, "-1/2", 1]},
            {"id": "desk->desk", "source": "desk", "target": "desk", "bayes": ["1/2"]},
            {"id": "desk->archive", "source": "desk", "target": "archive", "bayes": [2]},
        ],
    },
    "riccati": {
        "vertices": ["hub", "relay", "probe"],
        "floors": {"hub": "1/2"},
        "edges": [
            {"id": "hub->relay", "source": "hub", "target": "relay", "riccati": [2, 1, 3]},
            {"id": "relay->hub", "source": "relay", "target": "hub", "riccati": [1, "1/2", 2]},
            {"id": "probe->probe", "source": "probe", "target": "probe",
             "riccati": ["1/2", 1, None]},
            {"id": "hub->probe", "source": "hub", "target": "probe", "riccati": [1, 0, None]},
        ],
    },
    "patches": {
        "vertices": ["north", "east", "south"],
        "edges": [
            {"id": "north->east", "source": "north", "target": "east",
             "beverton_holt": ["3/2", 20, 0]},
            {"id": "east->south", "source": "east", "target": "south",
             "beverton_holt": [2, 12, 0]},
            {"id": "south->north", "source": "south", "target": "north",
             "beverton_holt": [2, 16, 0]},
            {"id": "south->south", "source": "south", "target": "south",
             "beverton_holt": ["1/2", None, 0]},
        ],
    },
    "lossless": {
        "vertices": ["left", "right", "tap"],
        "floors": {"left": 1},
        "edges": [
            {"id": "left->right", "source": "left", "target": "right", "map": [2, 0, 0, 1]},
            {"id": "right->left", "source": "right", "target": "left", "map": ["1/2", 0, 0, 1]},
            {"id": "right->tap", "source": "right", "target": "tap", "riccati": [1, 1, 1]},
        ],
    },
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
        print("usage: python3 mobius_fixed_levels.py [network.json | -] [--limit N]")
        return
    if not arguments:
        for name, request in DEMOS.items():
            print(f"# {name}")
            print(json.dumps(report(analyze(Network.from_json(request)), limit)))
        return
    request = (json.load(sys.stdin) if arguments[0] == "-" else
               json.loads(Path(arguments[0]).read_text()))
    print(json.dumps(report(analyze(Network.from_json(request)), limit), indent=2))


if __name__ == "__main__":
    main()
