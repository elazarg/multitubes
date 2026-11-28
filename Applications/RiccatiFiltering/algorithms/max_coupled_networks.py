#!/usr/bin/env python3
"""Exact least fixed point of a max-coupled network of nonnegative Mobius maps.

Each vertex v takes x_v = max(floor_v, max over edges e: u -> v of T_e(x_u)). Howard policy
iteration computes the least fixed point in [0, oo]^V exactly, with values in quadratic
fields, and a second pass decides whether it is the only finite fixed point.
"""

from __future__ import annotations

import json
import sys
from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass
from decimal import Decimal, localcontext
from enum import Enum
from fractions import Fraction
from math import isqrt
from pathlib import Path
from typing import Any


Rational = int | str | Fraction


def nonnegative(value: Rational) -> Fraction:
    if not isinstance(value, (int, str, Fraction)):
        raise TypeError("use an integer, rational string, or Fraction")
    value = Fraction(value)
    if value < 0:
        raise ValueError("expected a nonnegative rational")
    return value


def sign(value: Fraction) -> int:
    return (value > 0) - (value < 0)


def rational_sqrt(value: Fraction) -> Fraction | None:
    top, bottom = isqrt(value.numerator), isqrt(value.denominator)
    if top * top == value.numerator and bottom * bottom == value.denominator:
        return Fraction(top, bottom)
    return None


def sign_surd(u: Fraction, s: Fraction, d: Fraction) -> int:
    """Sign of u + s*sqrt(d) for rationals u, s and d >= 0."""
    if s == 0 or d == 0:
        return sign(u)
    first, second = sign(u), sign(s)
    if first == 0 or first == second:
        return second
    return first * sign(u * u - s * s * d)


def sign_two_surds(u: Fraction, s: Fraction, d: Fraction, t: Fraction, e: Fraction) -> int:
    """Sign of u + s*sqrt(d) + t*sqrt(e)."""
    if t == 0 or e == 0:
        return sign_surd(u, s, d)
    if s == 0 or d == 0 or d == e:
        return sign_surd(u, s + t if d == e else t, e)
    first, second = sign_surd(u, s, d), sign(t)
    if first == 0 or first == second:
        return second
    # Compare |u + s*sqrt(d)| with |t|*sqrt(e) by squaring.
    larger = sign_surd(u * u + s * s * d - t * t * e, 2 * u * s, d)
    return first if larger > 0 else second if larger < 0 else 0


class Infinity(Enum):
    INFINITY = "infinity"


INF = Infinity.INFINITY


@dataclass(frozen=True, slots=True)
class Surd:
    """The real number p + q*sqrt(r); when q != 0, r is not the square of a rational."""

    p: Fraction
    q: Fraction = Fraction(0)
    r: Fraction = Fraction(0)

    @classmethod
    def make(cls, p: Fraction, q: Fraction = Fraction(0), r: Fraction = Fraction(0)) -> Surd:
        if q == 0 or r == 0:
            return cls(Fraction(p))
        root = rational_sqrt(r)
        if root is not None:
            return cls(p + q * root)
        return cls(Fraction(p), Fraction(q), Fraction(r))

    def __str__(self) -> str:
        if self.q == 0:
            return str(self.p)
        sqrt = f"sqrt({self.r})"
        tail = sqrt if self.q == 1 else f"{abs(self.q)}*{sqrt}"
        if self.p == 0:
            return tail if self.q > 0 else f"-{tail}"
        return f"{self.p} {'+' if self.q > 0 else '-'} {tail}"

    def decimal(self, digits: int = 12) -> str:
        with localcontext() as context:
            context.prec = digits + 10
            value = (Decimal(self.p.numerator) / Decimal(self.p.denominator)
                     + Decimal(self.q.numerator) / Decimal(self.q.denominator)
                     * (Decimal(self.r.numerator) / Decimal(self.r.denominator)).sqrt())
            return f"{value:.{digits}g}"


Number = Surd | Infinity
ZERO = Surd(Fraction(0))


def compare(first: Number, second: Number) -> int:
    if first is INF or second is INF:
        return (first is INF) - (second is INF)
    return sign_two_surds(first.p - second.p, first.q, first.r, -second.q, second.r)


def is_zero(value: Number) -> bool:
    return value is not INF and value.p == 0 and value.q == 0


def upper_rational(value: Surd) -> Fraction:
    """A rational strictly greater than value."""
    if value.q == 0:
        return value.p + 1
    return value.p + abs(value.q) * (isqrt(-(-value.r.numerator // value.r.denominator)) + 1)


@dataclass(frozen=True, slots=True)
class Mobius:
    """x -> (a*x + b)/(c*x + d) on [0, oo], with nonnegative a, b, c, d, d > 0, ad >= bc."""

    a: Fraction
    b: Fraction
    c: Fraction
    d: Fraction

    @classmethod
    def make(cls, a: Rational, b: Rational, c: Rational, d: Rational) -> Mobius:
        a, b, c, d = (nonnegative(value) for value in (a, b, c, d))
        if d == 0 or a * d < b * c:
            raise ValueError("an edge map needs d > 0 and a*d - b*c >= 0")
        return cls(a / d, b / d, c / d, Fraction(1))

    def after(self, earlier: Mobius) -> Mobius:
        """Matrix product: apply earlier first."""
        return Mobius.make(self.a * earlier.a + self.b * earlier.c,
                           self.a * earlier.b + self.b * earlier.d,
                           self.c * earlier.a + self.d * earlier.c,
                           self.c * earlier.b + self.d * earlier.d)

    def __call__(self, value: Number) -> Number:
        if value is INF:
            if self.c > 0:
                return Surd(self.a / self.c)
            return INF if self.a > 0 else Surd(self.b / self.d)
        top_p, top_q = self.a * value.p + self.b, self.a * value.q
        bottom_p, bottom_q = self.c * value.p + self.d, self.c * value.q
        if bottom_q == 0:
            return Surd.make(top_p / bottom_p, top_q / bottom_p, value.r)
        norm = bottom_p * bottom_p - bottom_q * bottom_q * value.r
        return Surd.make((top_p * bottom_p - top_q * bottom_q * value.r) / norm,
                         (top_q * bottom_p - top_p * bottom_q) / norm, value.r)

    def is_identity(self) -> bool:
        return self.b == self.c == 0 and self.a == self.d

    def least_fixed_point_above(self, start: Number) -> Number:
        """Least fixed point in [start, oo]; the caller guarantees start <= self(start)."""
        if start is INF or self.is_identity():
            return start
        a, b, c, d = self.a, self.b, self.c, self.d
        roots: list[Surd] = []
        if c > 0:
            discriminant = (a - d) ** 2 + 4 * b * c
            roots = [Surd.make((a - d) / (2 * c), sign / (2 * c), discriminant)
                     for sign in (-1, 1)]
        elif a != d:
            roots = [Surd(b / (d - a))]
        for root in roots:
            if compare(root, ZERO) >= 0 and compare(root, start) >= 0:
                return root
        return INF


def edge_map(edge: Mapping[str, Any]) -> Mobius:
    if "map" in edge:
        return Mobius.make(*edge["map"])
    if "riccati" in edge:
        gain, noise, observation = edge["riccati"]
        g, q = nonnegative(gain), nonnegative(noise)
        if observation is None:
            return Mobius.make(g, q, 0, 1)
        r = nonnegative(observation)
        return Mobius.make(r * g, r * q, g, q + r) if r else Mobius.make(0, 0, 0, 1)
    if "beverton_holt" in edge:
        growth, capacity, stocking = edge["beverton_holt"]
        growth, stocking = nonnegative(growth), nonnegative(stocking)
        if capacity is None:
            return Mobius.make(growth, stocking, 0, 1)
        capacity = nonnegative(capacity)
        return Mobius.make(growth + stocking / capacity, stocking, 1 / capacity, 1)
    raise ValueError("an edge needs one of 'map', 'riccati' or 'beverton_holt'")


@dataclass(frozen=True, slots=True)
class Edge:
    source: int
    target: int
    mapping: Mobius
    name: str


class Network:
    def __init__(self, vertices: Sequence[str], edges: Iterable[Edge],
                 floors: Sequence[Fraction]):
        self.vertices = list(vertices)
        self.edges = list(edges)
        self.floors = list(floors)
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
        floors = [Fraction(0)] * len(names)
        for name, value in request.get("floors", {}).items():
            floors[position[name]] = nonnegative(value)
        edges = [Edge(position[e["source"]], position[e["target"]], edge_map(e),
                      str(e.get("id", index))) for index, e in enumerate(request["edges"])]
        return cls(names, edges, floors)

    def with_floor(self, vertex: int, value: Fraction) -> Network:
        floors = list(self.floors)
        floors[vertex] = max(floors[vertex], value)
        return Network(self.vertices, self.edges, floors)

    def bellman(self, values: Sequence[Number]) -> list[Number]:
        result: list[Number] = []
        for vertex, incoming in enumerate(self.incoming):
            best: Number = Surd(self.floors[vertex])
            for index in incoming:
                edge = self.edges[index]
                candidate = edge.mapping(values[edge.source])
                if compare(candidate, best) > 0:
                    best = candidate
            result.append(best)
        return result


@dataclass(slots=True)
class Solution:
    values: list[Number]
    policy: list[int | None]  # Edge index per vertex, or None for the floor.
    iterations: int


def evaluate(network: Network, policy: Sequence[int | None],
             previous: Sequence[Number]) -> list[Number]:
    """Least fixed point of the policy operator lying above a post-fixed point."""
    n = len(network.vertices)
    values: list[Number | None] = [None] * n
    pred = [None if choice is None else network.edges[choice].source for choice in policy]
    state = [0] * n  # 0 unseen, 1 on the current predecessor chain, 2 finished.
    for start in range(n):
        chain, vertex = [], start
        while vertex is not None and state[vertex] == 0:
            state[vertex] = 1
            chain.append(vertex)
            vertex = pred[vertex]
        if vertex is not None and state[vertex] == 1:
            # The chain closed a new cycle at vertex; its backward order starts at vertex.
            cycle = chain[chain.index(vertex):]
            holonomy = Mobius.make(1, 0, 0, 1)
            for member in reversed(cycle):
                holonomy = network.edges[policy[member]].mapping.after(holonomy)
            # holonomy = T_vertex o T_pred(vertex) o ...: from vertex around back to vertex.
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
            values[member] = (Surd(network.floors[member]) if source is None else
                              network.edges[policy[member]].mapping(values[source]))
    return values  # type: ignore[return-value]


def solve(network: Network) -> Solution:
    """Howard policy iteration from the all-floor policy."""
    n = len(network.vertices)
    policy: list[int | None] = [None] * n
    values: list[Number] = [Surd(floor) for floor in network.floors]
    iterations = 0
    while True:
        improved = list(policy)
        changed = False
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


def find_cycle(vertices: Iterable[int], arcs: Sequence[tuple[int, int, int]]) -> list[int] | None:
    """Edge indices of one directed cycle among arcs (source, target, index), or None."""
    outgoing: dict[int, list[tuple[int, int]]] = {}
    for source, target, index in arcs:
        outgoing.setdefault(source, []).append((target, index))
    state: dict[int, int] = {}
    for root in vertices:
        if state.get(root):
            continue
        state[root] = 1
        stack = [(root, iter(outgoing.get(root, [])))]
        through: list[int] = []
        while stack:
            vertex, children = stack[-1]
            for target, index in children:
                if state.get(target) == 1:
                    path = [v for v, _ in stack]
                    return through[path.index(target):] + [index]
                if not state.get(target):
                    state[target] = 1
                    stack.append((target, iter(outgoing.get(target, []))))
                    through.append(index)
                    break
            else:
                state[vertex] = 2
                stack.pop()
                if through:
                    through.pop()
    return None


def strong_components(vertices: Sequence[int],
                      arcs: Sequence[tuple[int, int, int]]) -> list[list[int]]:
    """Tarjan's algorithm, iterative."""
    outgoing: dict[int, list[int]] = {v: [] for v in vertices}
    for source, target, _ in arcs:
        outgoing[source].append(target)
    index: dict[int, int] = {}
    low: dict[int, int] = {}
    on_stack: set[int] = set()
    stack: list[int] = []
    components: list[list[int]] = []
    counter = 0
    for root in vertices:
        if root in index:
            continue
        work = [(root, 0)]
        while work:
            vertex, position = work.pop()
            if position == 0:
                index[vertex] = low[vertex] = counter
                counter += 1
                stack.append(vertex)
                on_stack.add(vertex)
            children = outgoing[vertex]
            if position > 0:
                low[vertex] = min(low[vertex], low[children[position - 1]])
            while position < len(children):
                child = children[position]
                if child not in index:
                    work.append((vertex, position + 1))
                    work.append((child, 0))
                    break
                if child in on_stack:
                    low[vertex] = min(low[vertex], index[child])
                position += 1
            else:
                if low[vertex] == index[vertex]:
                    component = []
                    while True:
                        member = stack.pop()
                        on_stack.discard(member)
                        component.append(member)
                        if member == vertex:
                            break
                    components.append(component)
    return components


@dataclass(slots=True)
class Uniqueness:
    status: str  # "unique", "not unique" or "no finite fixed point"
    reason: str
    witness: list[Number] | None = None


def holonomy_of(network: Network, cycle: Sequence[int]) -> Mobius:
    holonomy = Mobius.make(1, 0, 0, 1)
    for index in cycle:
        holonomy = network.edges[index].mapping.after(holonomy)
    return holonomy


def growth_cycle(network: Network, component: list[int],
                 arcs: list[tuple[int, int, int]]) -> tuple[list[int] | None, dict[int, Fraction]]:
    """Exact Bellman-Ford on slopes a/d: a cycle with product > 1, or greatest potentials."""
    potential = {v: Fraction(1) for v in component}
    pred: dict[int, int] = {}
    for _ in range(len(component)):
        updated = None
        for source, target, index in arcs:
            mapping = network.edges[index].mapping
            candidate = potential[source] * mapping.a / mapping.d
            if candidate > potential[target]:
                potential[target], pred[target], updated = candidate, index, target
        if updated is None:
            return None, potential
    vertex = updated
    for _ in range(len(component)):
        vertex = network.edges[pred[vertex]].source
    cycle, member = [], vertex
    while True:
        cycle.append(pred[member])
        member = network.edges[pred[member]].source
        if member == vertex:
            break
    cycle.reverse()
    product = Fraction(1)
    for index in cycle:
        product *= network.edges[index].mapping.a / network.edges[index].mapping.d
    assert product > 1, "a predecessor cycle after n rounds has product above one"
    return cycle, potential


def decide_uniqueness(network: Network, solution: Solution) -> Uniqueness:
    values = solution.values
    if any(value is INF for value in values):
        return Uniqueness("no finite fixed point", "some least-fixed-point value is infinite")
    # Closed walks through edges with b = 0 and a > 0 are the only ones with h(0) = 0.
    zero_preserving = [(e.source, e.target, i) for i, e in enumerate(network.edges)
                       if e.mapping.b == 0 and e.mapping.a > 0]
    zero = {v for v, value in enumerate(values) if is_zero(value)}
    # A tight closed walk of linear edges among positive values has identity holonomy.
    tight = [(s, t, i) for s, t, i in zero_preserving
             if s not in zero and t not in zero and network.edges[i].mapping.c == 0
             and compare(network.edges[i].mapping(values[s]), values[t]) == 0]
    cycle = find_cycle(sorted({s for s, _, _ in tight}), tight)
    if cycle is not None:
        base = network.edges[cycle[0]].source
        raised = solve(network.with_floor(base, upper_rational(values[base]))).values
        return Uniqueness("not unique", f"tight identity closed walk through edges "
                          f"{[network.edges[i].name for i in cycle]}", raised)
    inside = [(s, t, i) for s, t, i in zero_preserving if s in zero and t in zero]
    for component in strong_components(sorted(zero), inside):
        members = set(component)
        arcs = [(s, t, i) for s, t, i in inside if s in members and t in members]
        if not arcs:
            continue
        cycle, potential = growth_cycle(network, component, arcs)
        if cycle is not None:
            holonomy = holonomy_of(network, cycle)
            if holonomy.c == 0:
                continue  # Pure growth: every seed on this component diverges.
            seed = (holonomy.a - holonomy.d) / holonomy.c
        else:
            linear_tight = [(s, t, i) for s, t, i in arcs if network.edges[i].mapping.c == 0
                            and potential[t] == potential[s] * network.edges[i].mapping.a
                            / network.edges[i].mapping.d]
            cycle = find_cycle(sorted({s for s, _, _ in linear_tight}), linear_tight)
            if cycle is None:
                continue
            seed = Fraction(1)
        base = network.edges[cycle[0]].source
        raised = solve(network.with_floor(base, seed)).values
        if all(value is not INF for value in raised):
            return Uniqueness("not unique", f"closed walk with h(0) = 0 through edges "
                              f"{[network.edges[i].name for i in cycle]} has fixed point "
                              f"{seed} above 0", raised)
    return Uniqueness("unique", "no closed walk can carry a second finite fixed point")


PATCHES = [
    {"id": "north->east", "source": "north", "target": "east", "beverton_holt": ["3/2", 20, 0]},
    {"id": "east->south", "source": "east", "target": "south", "beverton_holt": [2, 12, 0]},
    {"id": "south->north", "source": "south", "target": "north", "beverton_holt": [2, 16, 0]},
    {"id": "east->north", "source": "east", "target": "north", "beverton_holt": ["1/2", 30, 0]},
]

DEMOS = {
    "relay": {
        "vertices": ["hub", "relay", "edge", "probe"],
        "floors": {"hub": "1/2"},
        "edges": [
            {"id": "hub->relay", "source": "hub", "target": "relay", "riccati": [2, 1, 3]},
            {"id": "relay->hub", "source": "relay", "target": "hub", "riccati": [1, "1/2", 2]},
            {"id": "relay->edge", "source": "relay", "target": "edge",
             "riccati": ["3/2", 0, 1]},
            {"id": "edge->hub", "source": "edge", "target": "hub", "riccati": [3, 1, 4]},
            {"id": "hub->probe", "source": "hub", "target": "probe", "riccati": [1, 1, None]},
            {"id": "edge->probe", "source": "edge", "target": "probe", "riccati": [4, 0, None]},
        ],
    },
    "patches": {"vertices": ["north", "east", "south"], "edges": PATCHES},
    "patches with immigration": {"vertices": ["north", "east", "south"], "edges": PATCHES,
                                 "floors": {"north": 1}},
    "outage": {
        "vertices": ["drift", "tracker", "logger"],
        "edges": [
            {"id": "drift->drift", "source": "drift", "target": "drift",
             "riccati": [1, "1/4", None]},
            {"id": "drift->tracker", "source": "drift", "target": "tracker",
             "riccati": [2, 1, 3]},
            {"id": "tracker->logger", "source": "tracker", "target": "logger",
             "riccati": [2, 0, None]},
        ],
    },
}


def report(network: Network, solution: Solution, uniqueness: Uniqueness) -> dict[str, Any]:
    def show(value: Number) -> dict[str, str]:
        if value is INF:
            return {"exact": "infinity", "approx": "inf"}
        return {"exact": str(value), "approx": value.decimal()}
    result: dict[str, Any] = {
        "values": {name: show(value) for name, value in zip(network.vertices, solution.values)},
        "policy": {name: "floor" if choice is None else network.edges[choice].name
                   for name, choice in zip(network.vertices, solution.policy)},
        "iterations": solution.iterations,
        "uniqueness": uniqueness.status,
        "reason": uniqueness.reason,
    }
    if uniqueness.witness is not None:
        result["second_fixed_point"] = {name: show(value) for name, value in
                                        zip(network.vertices, uniqueness.witness)}
    return result


def main() -> None:
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    if len(sys.argv) > 2 or sys.argv[1:] == ["--help"]:
        print("usage: python3 max_coupled_networks.py [network.json | -]")
        return
    if len(sys.argv) == 1:
        for name, request in DEMOS.items():
            network = Network.from_json(request)
            solution = solve(network)
            print(f"# {name}")
            print(json.dumps(report(network, solution, decide_uniqueness(network, solution))))
        return
    request = (json.load(sys.stdin) if sys.argv[1] == "-" else
               json.loads(Path(sys.argv[1]).read_text()))
    network = Network.from_json(request)
    solution = solve(network)
    print(json.dumps(report(network, solution, decide_uniqueness(network, solution)), indent=2))


if __name__ == "__main__":
    main()
