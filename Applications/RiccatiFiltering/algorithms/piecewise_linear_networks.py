#!/usr/bin/env python3
"""Strongly polynomial least fixed points for three more edge families, and the min-max line.

Each vertex v takes x_v = max(floor_v, max over edges e: u -> v of E_e(x_u)).  The edge maps
may be concave piecewise-linear maps min_i(a_i*y + b_i) with rational a_i, b_i >= 0, minima of
nonnegative Mobius maps, or concave piecewise-Mobius maps with rational knots, freely mixed with
the clamped Mobius edges of strongly_polynomial_networks.py.  Every family plugs into that
note's positivity reduction, residual oracle and parametric search through one interface: E(y),
E(0), positivity on (0, oo), the residual E#(z) = sup{y : E(y) <= z}, and a symbolic residual
run inside the search.  For piecewise-linear edges every comparison is linear in the unknown,
so every number is rational.

A second solver takes a min-max network of affine maps in which every Min vertex has at most one
source inside its strongly connected component.  Such a vertex is a piecewise-linear edge, and
the components are solved in topological order.  With two sources the finiteness question
encodes mean-payoff games.
"""

from __future__ import annotations

import bisect
import json
import sys
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass, field, replace
from fractions import Fraction
from functools import cached_property
from pathlib import Path
from typing import Any

import min_max_networks as mmn
from max_coupled_networks import (INF, ZERO, Mobius, Number, Surd, compare, edge_map,
                                  nonnegative, strong_components)
from strongly_polynomial_networks import (NEG, Edge, Fractional, Network, ParametricSearch,
                                          Solution, Stats, apply_matrix, bit_size,
                                          compare_extended, constant, parse_cap,
                                          positive_support, show)

Line = tuple[Fraction, Fraction]  # (slope, shift)
Matrix = tuple[Fraction, Fraction, Fraction, Fraction]  # (a, b, c, d): (a*y + b)/(c*y + d)


# --- Concave piecewise-linear edges --------------------------------------------------------


def lower_envelope(lines: Iterable[Line]) -> tuple[Line, ...]:
    """The irredundant pieces of y -> min over lines of a*y + b on [0, oo), in order of
    activity: slopes strictly decreasing, shifts strictly increasing."""
    best: dict[Fraction, Fraction] = {}
    for a, b in lines:
        if a not in best or b < best[a]:
            best[a] = b
    kept: list[Line] = []
    for a, b in sorted(best.items(), key=lambda line: -line[0]):
        while kept and kept[-1][1] >= b:  # A larger slope and no smaller shift.
            kept.pop()
        kept.append((a, b))
    hull: list[Line] = []
    for a, b in kept:
        while len(hull) >= 2:
            (a0, b0), (a1, b1) = hull[-2], hull[-1]
            # The new line meets the second-last no later than the last does: drop the last.
            if (b - b0) * (a0 - a1) <= (b1 - b0) * (a0 - a):
                hull.pop()
            else:
                break
        hull.append((a, b))
    return tuple(hull)


def compose_lines(outer: Iterable[Line], inner: Iterable[Line]) -> list[Line]:
    """Lines of outer o inner: min_i a_i*(min_j (c_j*y + d_j)) + b_i = min_ij of the composites."""
    inner = list(inner)
    return [(a * c, a * d + b) for a, b in outer for c, d in inner]


@dataclass(frozen=True)
class PiecewiseLinearEdge:
    """E(y) = min over pieces (a, b) of a*y + b, with rational a, b >= 0.

    `pieces` is the irredundant lower envelope.  Piece j is active between the breakpoints
    t_j and t_(j+1), with t_0 = 0; `values` holds E(t_0) < E(t_1) < ... and `top` is E(oo),
    or None when E is unbounded.  Only the last piece can have slope 0."""

    source: int
    target: int
    pieces: tuple[Line, ...]
    values: tuple[Fraction, ...]
    top: Fraction | None
    name: str = ""
    raw: tuple[Line, ...] = field(default=(), compare=False)

    @classmethod
    def make(cls, source: int, target: int, lines: Iterable[Any],
             name: str = "") -> PiecewiseLinearEdge:
        raw = tuple((nonnegative(a), nonnegative(b)) for a, b in lines)
        if not raw:
            raise ValueError("a piecewise-linear edge needs at least one piece")
        pieces = lower_envelope(raw)
        values = [pieces[0][1]]
        for (a0, b0), (a1, b1) in zip(pieces, pieces[1:]):
            values.append(a1 * (b1 - b0) / (a0 - a1) + b1)
        top = pieces[-1][1] if pieces[-1][0] == 0 else None
        return cls(source, target, pieces, tuple(values), top, name, raw)

    def breakpoints(self) -> list[Fraction]:
        return [(b1 - b0) / (a0 - a1) for (a0, b0), (a1, b1) in zip(self.pieces, self.pieces[1:])]

    def __call__(self, value: Number) -> Number:
        if value is INF:
            return INF if self.top is None else Surd(self.top)
        best: Surd | None = None
        for a, b in self.pieces:
            candidate = Surd.make(a * value.p + b, a * value.q, value.r)
            if best is None or compare(candidate, best) < 0:
                best = candidate
        return best  # type: ignore[return-value]

    def at_zero(self) -> Fraction:
        return self.values[0]

    def positive_on_positives(self) -> bool:
        """E > 0 on (0, oo) exactly when every piece has a > 0 or b > 0."""
        return all(a > 0 or b > 0 for a, b in self.pieces)

    def piece_for(self, reached: Callable[[Fraction], bool]) -> int:
        """The largest j with reached(values[j]) among the pieces of positive slope, by binary
        search: ceil(log2 k) tests for k pieces."""
        lo, hi = 0, max(0, len(self.pieces) - 1 - (self.top is not None))
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if reached(self.values[mid]):
                lo = mid
            else:
                hi = mid - 1
        return lo

    def residual(self, value: Any) -> Any:
        """E#(z) = max over pieces with a > 0 of (z - b)/a; NEG below E(0), INF from E(oo) on."""
        if value is INF or value is NEG:
            return value
        if compare(value, Surd(self.values[0])) < 0:
            return NEG
        if self.top is not None and compare(value, Surd(self.top)) >= 0:
            return INF
        a, b = self.pieces[self.piece_for(lambda v: compare(value, Surd(v)) >= 0)]
        return Surd.make((value.p - b) / a, value.q / a, value.r)

    def symbolic_residual(self, search: ParametricSearch, f: Any) -> Any:
        """The residual of a bound f(xi): two guards and a binary search, each a comparison of f
        with a rational constant, then the inverse of one affine piece."""
        if f is INF or f is NEG:
            return f
        if search.sign(f, constant(self.values[0])) < 0:
            return NEG
        if self.top is not None and search.sign(f, constant(self.top)) >= 0:
            return INF
        a, b = self.pieces[self.piece_for(lambda v: search.sign(f, constant(v)) >= 0)]
        return Fractional.make(f.al - b * f.ga, f.be - b * f.de, a * f.ga, a * f.de)

    def after(self, inner: PiecewiseLinearEdge) -> PiecewiseLinearEdge:
        """self o inner, from inner's source to self's target."""
        return PiecewiseLinearEdge.make(inner.source, self.target,
                                        compose_lines(self.pieces, inner.pieces))


# --- Minima of nonnegative Mobius maps -----------------------------------------------------


@dataclass(frozen=True)
class MinMobiusEdge:
    """E(y) = min_i T_i(y) for nonnegative Mobius maps T_i: a Min vertex with one source.

    The breakpoints are roots of quadratics and are never computed: E#(z) = max_i T_i#(z)."""

    source: int
    target: int
    maps: tuple[Mobius, ...]
    name: str = ""

    @cached_property
    def parts(self) -> tuple[Edge, ...]:
        return tuple(Edge(self.source, self.target, m, f"{self.name}[{i}]")
                     for i, m in enumerate(self.maps))

    def __call__(self, value: Number) -> Number:
        best = INF if value is INF else None
        for m in self.maps:
            candidate = m(value)
            if best is None or compare(candidate, best) < 0:
                best = candidate
        return best  # type: ignore[return-value]

    def at_zero(self) -> Fraction:
        return min(m.b / m.d for m in self.maps)

    def positive_on_positives(self) -> bool:
        return all(m.a > 0 or m.b > 0 for m in self.maps)

    def residual(self, value: Any) -> Any:
        best: Any = NEG
        for part in self.parts:
            candidate = part.residual(value)
            if compare_extended(candidate, best) > 0:
                best = candidate
        return best

    def symbolic_residual(self, search: FamilySearch, f: Any) -> Any:
        best: Any = NEG
        for part in self.parts:
            best = search.larger(best, search.residual(part, f))
        return best


# --- Concave piecewise-Mobius edges with rational knots ------------------------------------


def mobius_value(matrix: Matrix, x: Fraction) -> Fraction:
    a, b, c, d = matrix
    return (a * x + b) / (c * x + d)


def mobius_slope(matrix: Matrix, x: Fraction) -> Fraction:
    a, b, c, d = matrix
    return (a * d - b * c) / (c * x + d) ** 2


def multiply(first: Matrix, second: Matrix) -> Matrix:
    """The matrix of first o second."""
    a, b, c, d = first
    e, f, g, h = second
    return (a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h)


@dataclass(frozen=True)
class PiecewiseMobiusEdge:
    """A continuous, concave, nondecreasing E on [0, oo) equal to the Mobius map of maps[j] on
    [t_j, t_(j+1)], with rational knots 0 = t_0 < t_1 < ... < t_r and t_(r+1) = oo.

    Each matrix is scaled so that its denominator is positive on its interval.  `values` holds
    E(t_0), ..., E(t_r), and `top` is E(oo), or None when E is unbounded."""

    source: int
    target: int
    knots: tuple[Fraction, ...]  # t_1, ..., t_r
    maps: tuple[Matrix, ...]
    values: tuple[Fraction, ...]
    top: Fraction | None
    name: str = ""

    @classmethod
    def make(cls, source: int, target: int, knots: Sequence[Any], maps: Sequence[Sequence[Any]],
             name: str = "") -> PiecewiseMobiusEdge:
        knots = tuple(Fraction(t) for t in knots)
        if len(maps) != len(knots) + 1:
            raise ValueError("a piecewise-Mobius edge needs one map more than knots")
        ends = (Fraction(0),) + knots
        if any(t <= s for s, t in zip(ends, ends[1:])):
            raise ValueError("knots must be positive and increasing")
        scaled: list[Matrix] = []
        for j, raw in enumerate(maps):
            a, b, c, d = (Fraction(x) for x in raw)
            left = c * ends[j] + d
            right = c * ends[j + 1] + d if j + 1 < len(ends) else None
            if left == 0 or (right is not None and right * left <= 0):
                raise ValueError(f"piece {j} has a pole on its interval")
            if left < 0:
                a, b, c, d = -a, -b, -c, -d
            determinant = a * d - b * c
            if determinant < 0 or c * determinant < 0 or (right is None and c < 0):
                raise ValueError(f"piece {j} is not concave and nondecreasing on its interval")
            scaled.append((a, b, c, d))
        for j, t in enumerate(knots):
            if mobius_value(scaled[j], t) != mobius_value(scaled[j + 1], t):
                raise ValueError(f"discontinuity at knot {t}")
            if mobius_slope(scaled[j], t) < mobius_slope(scaled[j + 1], t):
                raise ValueError(f"the slope increases at knot {t}")
        values = tuple(mobius_value(m, t) for m, t in zip(scaled, ends))
        if values[0] < 0:
            raise ValueError("E(0) must be nonnegative")
        a, b, c, d = scaled[-1]
        top = values[-1] if a * d == b * c else a / c if c > 0 else None
        return cls(source, target, knots, tuple(scaled), values, top, name)

    def piece_at(self, value: Surd) -> int:
        j = 0
        for i, t in enumerate(self.knots):
            if compare(value, Surd(t)) >= 0:
                j = i + 1
        return j

    def __call__(self, value: Number) -> Number:
        if value is INF:
            return INF if self.top is None else Surd(self.top)
        return apply_matrix(*self.maps[self.piece_at(value)], value)

    def at_zero(self) -> Fraction:
        return self.values[0]

    def positive_on_positives(self) -> bool:
        a, b, c, d = self.maps[0]
        return self.values[0] > 0 or a * d > b * c

    def piece_for(self, reached: Callable[[Fraction], bool]) -> int:
        """The largest j with reached(values[j]); below E(oo) it is a strictly increasing piece."""
        lo, hi = 0, len(self.values) - 1
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if reached(self.values[mid]):
                lo = mid
            else:
                hi = mid - 1
        return lo

    def residual(self, value: Any) -> Any:
        if value is INF or value is NEG:
            return value
        if compare(value, Surd(self.values[0])) < 0:
            return NEG
        if self.top is not None and compare(value, Surd(self.top)) >= 0:
            return INF
        a, b, c, d = self.maps[self.piece_for(lambda v: compare(value, Surd(v)) >= 0)]
        return apply_matrix(d, -b, -c, a, value)

    def symbolic_residual(self, search: ParametricSearch, f: Any) -> Any:
        if f is INF or f is NEG:
            return f
        if search.sign(f, constant(self.values[0])) < 0:
            return NEG
        if self.top is not None and search.sign(f, constant(self.top)) >= 0:
            return INF
        a, b, c, d = self.maps[self.piece_for(lambda v: search.sign(f, constant(v)) >= 0)]
        return Fractional.make(d * f.al - b * f.ga, d * f.be - b * f.de,
                               -c * f.al + a * f.ga, -c * f.be + a * f.de)

    def preimage(self, level: Fraction) -> Fraction:
        """The unique y with E(y) = level, for E(0) < level < E(oo)."""
        a, b, c, d = self.maps[bisect.bisect_right(self.values, level) - 1]
        return mobius_value((d, -b, -c, a), level)

    def after(self, inner: PiecewiseMobiusEdge) -> PiecewiseMobiusEdge:
        """self o inner: its knots lie among inner's knots and inner's preimages of self's."""
        cuts = set(inner.knots)
        for level in self.knots:
            if inner.values[0] < level and (inner.top is None or level < inner.top):
                cuts.add(inner.preimage(level))
        ends = [Fraction(0)] + sorted(cuts)
        knots: list[Fraction] = []
        maps: list[Matrix] = []
        for j, left in enumerate(ends):
            middle = (left + ends[j + 1]) / 2 if j + 1 < len(ends) else left + 1
            inner_matrix = inner.maps[inner.piece_at(Surd(middle))]
            outer = self.maps[self.piece_at(Surd(mobius_value(inner_matrix, middle)))]
            matrix = multiply(outer, inner_matrix)
            if maps and all(matrix[i] * maps[-1][k] == matrix[k] * maps[-1][i]
                            for i in range(4) for k in range(4)):
                continue  # The same map continues across this cut.
            if maps:
                knots.append(left)
            maps.append(matrix)
        return PiecewiseMobiusEdge.make(inner.source, self.target, knots, maps)


# --- The solver ----------------------------------------------------------------------------


@dataclass(slots=True)
class FamilyStats(Stats):
    critical_bits: int = 0      # Largest bit size of a critical point.
    irrational_points: int = 0  # Critical points p + q sqrt(r) with q != 0.
    most_comparisons: int = 0   # Largest number of symbolic comparisons in one vertex's search.


class FamilySearch(ParametricSearch):
    """The parametric search of strongly_polynomial_networks.py, with each edge supplying its
    own symbolic residual."""

    def resolve(self, point: Surd) -> None:
        if isinstance(self.stats, FamilyStats):
            self.stats.critical_bits = max(self.stats.critical_bits, bit_size(point))
            self.stats.irrational_points += point.q != 0
        super().resolve(point)

    def residual(self, edge: Any, f: Any) -> Any:
        if isinstance(edge, Edge):
            return super().residual(edge, f)
        return edge.symbolic_residual(self, f)

    def larger(self, first: Any, second: Any) -> Any:
        if first is NEG:
            return second
        if second is NEG:
            return first
        if first is INF or second is INF:
            return INF
        return first if self.sign(first, second) >= 0 else second


def reduce_positive(network: Network) -> tuple[Network, list[int]]:
    """Restrict to P = {v : x*_v > 0}; an edge entering P from outside becomes the floor E(0)."""
    kept = positive_support(network)
    position = {v: i for i, v in enumerate(kept)}
    floors = [network.floors[v] for v in kept]
    edges = []
    for edge in network.edges:
        if edge.target not in position:
            continue
        if edge.source in position:
            edges.append(replace(edge, source=position[edge.source],
                                 target=position[edge.target]))
        else:
            target = position[edge.target]
            floors[target] = max(floors[target], edge.at_zero())
    return Network([network.vertices[v] for v in kept], edges, floors), kept


def solve(network: Network, stats: FamilyStats | None = None, *,
          reduce: bool = True) -> Solution:
    """Least fixed point in [0, oo]^V.  With reduce=False the positivity reduction is skipped,
    a deliberately broken variant for the checker's mutation tests."""
    stats = stats if stats is not None else FamilyStats()
    if reduce:
        reduced, kept = reduce_positive(network)
    else:
        reduced, kept = network, list(range(len(network.vertices)))
    values: list[Number] = [ZERO] * len(network.vertices)
    for index, vertex in enumerate(kept):
        before = stats.comparisons
        values[vertex] = FamilySearch(reduced, index, stats).run()
        stats.most_comparisons = max(stats.most_comparisons, stats.comparisons - before)
    return Solution(values, stats)


def comparison_bound(network: Network) -> int:
    """At most n(n + sum over edges of (3 + ceil(log2 k_e))) + n symbolic comparisons in one
    search on a network of piecewise-linear edges with k_e pieces."""
    per_round = len(network.vertices) + sum(3 + (len(e.pieces) - 1).bit_length()
                                            for e in network.edges)
    return len(network.vertices) * (per_round + 1)


def input_bits(network: Network) -> int:
    """L: the largest bit length of a numerator or denominator among pieces and floors."""
    numbers = list(network.floors)
    for edge in network.edges:
        numbers += [x for line in (edge.raw or edge.pieces) for x in line]
    return max([1] + [max(abs(x.numerator).bit_length(), x.denominator.bit_length())
                      for x in numbers])


# --- Min-max networks with single-source Min vertices --------------------------------------


def solve_single_source(network: mmn.Network) -> list[Number]:
    """Least fixed point of a min-max network of affine maps y -> a*y + b in which every Min
    vertex has at most one source inside its strongly connected component.

    Components are solved in topological order.  Inputs from earlier components become floors
    at Max vertices and ceilings at Min vertices.  A Min vertex with one inner source u becomes
    a Max vertex with floor 0 and the single piecewise-linear edge u -> v whose pieces are its
    parallel edges and its ceiling.  An infinite floor is imposed by the loop y -> 2y + 1."""
    if any(e.mapping.c != 0 for e in network.edges):
        raise ValueError("single-source min-max networks need affine maps (c = 0)")
    n = len(network.vertices)
    arcs = [(e.source, e.target, i) for i, e in enumerate(network.edges)]
    values: list[Number | None] = [None] * n
    for component in reversed(strong_components(list(range(n)), arcs)):
        inside = set(component)
        index = {v: i for i, v in enumerate(component)}
        floors = [Fraction(0)] * len(component)
        edges: list[PiecewiseLinearEdge] = []
        forced = []
        for v in component:
            internal = [network.edges[i] for i in network.incoming[v]
                        if network.edges[i].source in inside]
            external = [network.edges[i].mapping(values[network.edges[i].source])
                        for i in network.incoming[v] if network.edges[i].source not in inside]
            bound = network.constants[v]
            for value in external:  # type: ignore[assignment]
                if compare(value, bound) * (-1 if network.is_min[v] else 1) > 0:
                    bound = value
            if not network.is_min[v]:
                edges += [PiecewiseLinearEdge.make(index[e.source], index[v],
                                                   [(e.mapping.a, e.mapping.b)], e.name)
                          for e in internal]
            else:
                sources = {e.source for e in internal}
                if len(sources) > 1:
                    raise ValueError(f"Min vertex {network.vertices[v]} has {len(sources)} "
                                     "sources inside its strongly connected component")
                if sources:
                    lines = [(e.mapping.a, e.mapping.b) for e in internal]
                    if bound is not INF:
                        lines.append((Fraction(0), bound.p))
                    edges.append(PiecewiseLinearEdge.make(index[sources.pop()], index[v], lines,
                                                          network.vertices[v]))
                    bound = ZERO
            if bound is INF:
                forced.append(index[v])
            else:
                floors[index[v]] = bound.p
        for i in forced:
            floors[i] = Fraction(1)
            edges.append(PiecewiseLinearEdge.make(i, i, [(2, 1)], "forced infinity"))
        names = [network.vertices[v] for v in component]
        solution = solve(Network(names, edges, floors))
        for v in component:
            values[v] = solution.values[index[v]]
    return values  # type: ignore[return-value]


# --- Input and examples --------------------------------------------------------------------


def edge_from_json(source: int, target: int, spec: Mapping[str, Any], name: str) -> Any:
    if "pieces" in spec:
        return PiecewiseLinearEdge.make(source, target, spec["pieces"], name)
    if "min_of" in spec:
        return MinMobiusEdge(source, target, tuple(edge_map(m) for m in spec["min_of"]), name)
    if "knots" in spec:
        return PiecewiseMobiusEdge.make(source, target, spec["knots"], spec["maps"], name)
    return Edge(source, target, edge_map(spec), name, nonnegative(spec.get("floor", 0)),
                parse_cap(spec.get("cap")))


def network_from_json(request: Mapping[str, Any]) -> Network:
    names = list(request.get("vertices", []))
    for edge in request["edges"]:
        for end in (edge["source"], edge["target"]):
            if end not in names:
                names.append(end)
    position = {name: index for index, name in enumerate(names)}
    floors = [Fraction(0)] * len(names)
    for name, value in request.get("floors", {}).items():
        floors[position[name]] = nonnegative(value)
    edges = [edge_from_json(position[e["source"]], position[e["target"]], e,
                            str(e.get("id", index)))
             for index, e in enumerate(request["edges"])]
    return Network(names, edges, floors)


EXAMPLES: dict[str, dict[str, Any]] = {
    # Storage that passes y + inflow until a leak line and a capacity take over.
    "reservoirs": {
        "vertices": ["spring", "upper", "lower", "basin"],
        "floors": {"spring": 2},
        "edges": [
            {"id": "spring->upper", "source": "spring", "target": "upper",
             "pieces": [[1, 1], ["1/2", 2], [0, 6]]},
            {"id": "upper->lower", "source": "upper", "target": "lower",
             "pieces": [[1, "1/2"], ["2/3", 1], [0, 5]]},
            {"id": "lower->upper", "source": "lower", "target": "upper",
             "pieces": [["3/4", 1], ["1/4", 3]]},
            {"id": "lower->basin", "source": "lower", "target": "basin",
             "pieces": [[2, 0], [1, 2], ["1/3", 5]]},
        ],
    },
    # A designer applies the better of two sensor updates after every outage step.
    "better of two sensors": {
        "vertices": ["estimate", "relay", "archive"],
        "edges": [
            {"id": "estimate->relay", "source": "estimate", "target": "relay",
             "riccati": [1, "1/2", None]},
            {"id": "relay->estimate", "source": "relay", "target": "estimate",
             "min_of": [{"riccati": [2, 1, 1]}, {"riccati": [3, "1/10", 4]}]},
            {"id": "relay->archive", "source": "relay", "target": "archive",
             "min_of": [{"riccati": [1, 1, 2]}, {"map": [1, 0, 0, 1]}]},
        ],
    },
    # Regrowth that switches to a slower Mobius law above a rational stock level.
    "two-regime regrowth": {
        "vertices": ["patch", "neighbor"],
        "floors": {"neighbor": 1},
        "edges": [
            {"id": "patch loop", "source": "patch", "target": "patch",
             "knots": [2], "maps": [[2, 0, "1/4", 1], [40, 16, 9, 18]]},
            {"id": "neighbor->patch", "source": "neighbor", "target": "patch",
             "map": [1, 0, 0, 1]},
        ],
    },
    # A Min vertex inside a cycle whose two routes come from the same source.
    "single-source designer": {
        "vertices": ["plant", "design", "monitor"],
        "min_vertices": ["design", "monitor"],
        "floors": {"plant": 1},
        "ceilings": {"design": 9},
        "edges": [
            {"id": "plant->design slow", "source": "plant", "target": "design",
             "map": [2, 1, 0, 1]},
            {"id": "plant->design fast", "source": "plant", "target": "design",
             "map": ["1/2", 4, 0, 1]},
            {"id": "design->plant", "source": "design", "target": "plant",
             "map": ["1/2", 1, 0, 1]},
            {"id": "plant->monitor", "source": "plant", "target": "monitor",
             "map": [1, 1, 0, 1]},
            {"id": "design->monitor", "source": "design", "target": "monitor",
             "map": [1, 0, 0, 1]},
        ],
    },
}


def run_request(request: Mapping[str, Any]) -> dict[str, Any]:
    if "min_vertices" in request:
        network = mmn.Network.from_json(request)
        return {"fixed point": "least fixed point",
                "values": {name: show(v) for name, v in
                           zip(network.vertices, solve_single_source(network))}}
    net = network_from_json(request)
    solution = solve(net)
    return {"fixed point": "least fixed point",
            "values": {name: show(v) for name, v in zip(net.vertices, solution.values)},
            "oracle_calls": solution.stats.oracle_calls,
            "critical_points": solution.stats.critical_points,
            "comparisons": solution.stats.comparisons}


def main() -> None:
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    if len(sys.argv) > 2 or sys.argv[1:] == ["--help"]:
        print("usage: python3 piecewise_linear_networks.py [network.json | -]")
        return
    if len(sys.argv) == 1:
        for name, request in EXAMPLES.items():
            print(f"# {name}")
            print(json.dumps(run_request(request)))
        return
    request = (json.load(sys.stdin) if sys.argv[1] == "-" else
               json.loads(Path(sys.argv[1]).read_text()))
    print(json.dumps(run_request(request), indent=2))


if __name__ == "__main__":
    main()
