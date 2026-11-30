#!/usr/bin/env python3
"""Exact interval analysis without widening for programs with unary Mobius updates.

A program is a control-flow graph.  Each edge carries `skip`, a unary update
x := a*y + b or x := (a*y + b)/(c*y + d) with nonnegative coefficients, increasing (a*d >= b*c,
d > 0) or decreasing (b*c > a*d, where d = 0 is allowed), or a guard comparing one variable with
a constant.  Every variable starts in a given interval at the entry point.  The least fixed point
of the classical interval equations (hull at merge points, meet at guards, bottom at unreachable
points) is computed exactly over the reals, without widening:

* an interval [l, u] is encoded by the pair (u, 1/l), which turns hulls into coordinatewise
  maxima, so the interval equations become one max-coupled network of clamped nonnegative Mobius
  maps on two sheets: an upper sheet for upper ends and a reciprocal sheet for reciprocals of
  lower ends, with one vertex per (program point, variable) on each;
* an increasing update stays on its sheet, with the reversed matrix on the reciprocal sheet, and
  a decreasing update crosses from each sheet to the other;
* without decreasing updates the sheets are disjoint: the upper network, and the reciprocal
  transport of the min-coupled lower network, which are solved separately;
* guards whose meet is empty are found by monotone liveness rounds.

The network is solved by the strongly polynomial parametric search of
../../Networks/algorithms/strongly_polynomial_networks.py, which is imported unchanged.
Every bound is a rational, a number p + q*sqrt(r) with rational p, q, r, or infinity.
"""

from __future__ import annotations

import json
import re
import sys
from dataclasses import dataclass, field
from decimal import Decimal, localcontext
from fractions import Fraction
from pathlib import Path
from typing import Any

sys.dont_write_bytecode = True  # Leave the imported dossier's directory untouched.
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "Networks" / "algorithms"))

from max_coupled_networks import INF, ZERO, Mobius, Number, Surd, compare  # noqa: E402
from strongly_polynomial_networks import Edge, Network, Stats, canonical, solve  # noqa: E402

IDENTITY = Mobius.make(1, 0, 0, 1)
SUCCESSOR = Mobius.make(1, 1, 0, 1)  # y -> y + 1, a loop whose least fixed point is infinite
TOP = "<top>"                        # The vertex that carries infinite initial data.


# --- Programs ------------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class Decreasing:
    """y -> (a*y + b)/(c*y + d) on [0, oo] with a, b, c, d >= 0 and b*c > a*d, so b, c > 0.

    Strictly decreasing from T(0) = b/d (oo when d = 0) to T(oo) = a/c; normalized to c = 1.
    With J(y) = 1/y, the maps T o J and J o T are nonnegative Mobius maps.
    """

    a: Fraction
    b: Fraction
    c: Fraction
    d: Fraction

    @classmethod
    def make(cls, a: Fraction, b: Fraction, c: Fraction, d: Fraction) -> Decreasing:
        if min(a, b, c, d) < 0 or b * c <= a * d:
            raise ValueError("a decreasing update needs a, b, c, d >= 0 and b*c > a*d")
        return cls(a / c, b / c, Fraction(1), d / c)

    def from_reciprocal(self) -> Mobius:
        """T o J, from the reciprocal of a lower end to an upper end: the matrix (b, a, d, c)."""
        return Mobius.make(self.b, self.a, self.d, self.c)

    def to_reciprocal(self) -> Mobius:
        """J o T, from an upper end to the reciprocal of a lower end: the matrix (c, d, a, b)."""
        return Mobius.make(self.c, self.d, self.a, self.b)


@dataclass(frozen=True, slots=True)
class Statement:
    """skip; target := mapping(source); or assume low <= target <= high (high None: no cap)."""

    kind: str
    target: str | None = None
    source: str | None = None
    mapping: Mobius | Decreasing | None = None
    low: Fraction = Fraction(0)
    high: Fraction | None = None


@dataclass(frozen=True, slots=True)
class CfgEdge:
    source: str
    target: str
    statement: Statement
    text: str


@dataclass
class Program:
    variables: list[str]
    initial: dict[str, tuple[Fraction, Fraction | None]]  # (lo, hi); hi None means infinity
    entry: str
    points: list[str]
    edges: list[CfgEdge]


class ProgramError(ValueError):
    pass


RATIONAL = r"\d+(?:\.\d+)?(?:/\d+)?"
NAME = r"[A-Za-z_][A-Za-z0-9_]*"
TERM = re.compile(rf"^(?:({RATIONAL})\s*\*\s*)?({NAME})(?:\s*/\s*({RATIONAL}))?$|^({RATIONAL})$")
# (e1)/(e2), with the parentheses optional around a single term above and a variable below.
QUOTIENT = re.compile(rf"(?:\((?P<top>.*)\)|(?P<term>{RATIONAL}|(?:{RATIONAL}\s*\*\s*)?{NAME}))"
                      rf"\s*/\s*(?:\((?P<bottom>.*)\)|(?P<name>{NAME}))")


def rational(text: str) -> Fraction:
    return Fraction(text)


def linear(text: str) -> tuple[Fraction, str | None, Fraction]:
    """a*y + b from a sum of terms `r`, `y`, `r*y`, `y/r` and `r*y/r`, with one variable."""
    if "-" in text:
        raise ProgramError(f"{text!r}: negative slopes and shifts are excluded; see where the "
                           "method stops in exact-intervals.md")
    slope, variable, shift = Fraction(0), None, Fraction(0)
    for term in text.split("+"):
        match = TERM.match(term.strip())
        if match is None:
            raise ProgramError(f"cannot read the term {term.strip()!r} in {text!r}; updates use "
                               "nonnegative coefficients, a*y + b with a, b >= 0")
        factor, name, divisor, constant = match.groups()
        if constant is not None:
            shift += rational(constant)
            continue
        if variable not in (None, name):
            raise ProgramError(f"{text!r} reads two variables; only unary updates are allowed")
        variable = name
        coefficient = rational(factor) if factor else Fraction(1)
        if divisor is not None:
            if rational(divisor) == 0:
                raise ProgramError(f"division by zero in {text!r}")
            coefficient /= rational(divisor)
        slope += coefficient
    return slope, variable, shift


def parse_update(target: str, text: str) -> Statement:
    text = text.strip()
    match = QUOTIENT.fullmatch(text)
    if match:
        (a, top, b) = linear(match.group("top") or match.group("term"))
        (c, bottom, d) = linear(match.group("bottom") or match.group("name"))
        if top and bottom and top != bottom:
            raise ProgramError(f"{text!r} reads two variables; only unary updates are allowed")
        source = top or bottom or target
    else:
        a, source, b = linear(text)
        c, d = Fraction(0), Fraction(1)
        source = source or target
    mapping: Mobius | Decreasing
    if b * c > a * d:
        mapping = Decreasing.make(a, b, c, d)
    elif d == 0:
        raise ProgramError(f"{text!r} is undefined at 0: an increasing update needs d > 0, and "
                           "only a decreasing one (b*c > a*d) may have d = 0")
    else:
        mapping = Mobius.make(a, b, c, d)
    return Statement("assign", target=target, source=source, mapping=mapping)


def parse_guard(text: str) -> Statement:
    """x <= K, x >= L (and the closures of x < K, x > L), or L <= x <= K."""
    match = re.fullmatch(rf"({RATIONAL})\s*<=?\s*({NAME})\s*<=?\s*({RATIONAL})", text)
    if match:
        return Statement("assume", target=match.group(2), low=rational(match.group(1)),
                         high=rational(match.group(3)))
    match = re.fullmatch(rf"({NAME})\s*(<=|>=|<|>)\s*({RATIONAL})", text)
    if match is None:
        raise ProgramError(f"cannot read the guard {text!r}; guards compare one variable with a "
                           "nonnegative constant (a guard between two variables is excluded)")
    name, operator, value = match.group(1), match.group(2), rational(match.group(3))
    if operator.startswith("<"):
        return Statement("assume", target=name, high=value)
    return Statement("assume", target=name, low=value)


def parse_statement(text: str) -> Statement:
    text = text.strip()
    if text == "skip":
        return Statement("skip")
    if text.startswith("assume "):
        return parse_guard(text[len("assume "):].strip())
    match = re.fullmatch(rf"({NAME})\s*:=\s*(.+)", text)
    if match is None:
        raise ProgramError(f"cannot read the statement {text!r}")
    return parse_update(match.group(1), match.group(2))


def parse_program(source: str) -> Program:
    variables: list[str] = []
    initial: dict[str, tuple[Fraction, Fraction | None]] = {}
    entry: str | None = None
    points: list[str] = []
    edges: list[CfgEdge] = []

    def point(name: str) -> None:
        if name not in points:
            points.append(name)

    for number, raw in enumerate(source.splitlines(), 1):
        line = raw.split("#", 1)[0].strip()
        if not line:
            continue
        try:
            if match := re.fullmatch(rf"var\s+({NAME})\s+in\s+\[\s*({RATIONAL})\s*,\s*"
                                     rf"({RATIONAL}|inf)\s*\]", line):
                name, lo = match.group(1), rational(match.group(2))
                hi = None if match.group(3) == "inf" else rational(match.group(3))
                if hi is not None and hi < lo:
                    raise ProgramError(f"empty initial interval for {name}")
                if name in initial:
                    raise ProgramError(f"{name} is declared twice")
                variables.append(name)
                initial[name] = (lo, hi)
            elif match := re.fullmatch(rf"entry\s+({NAME})", line):
                entry = match.group(1)
                point(entry)
            elif match := re.fullmatch(rf"({NAME})\s*->\s*({NAME})\s*:\s*(.+)", line):
                statement = parse_statement(match.group(3))
                edges.append(CfgEdge(match.group(1), match.group(2), statement,
                                     match.group(3).strip()))
                point(match.group(1))
                point(match.group(2))
            else:
                raise ProgramError(f"cannot read {line!r}")
        except ProgramError as error:
            raise ProgramError(f"line {number}: {error}") from None
    if not edges and entry is None:
        raise ProgramError("a program needs an entry point or an edge")
    entry = entry if entry is not None else edges[0].source
    for edge in edges:
        statement = edge.statement
        for name in (statement.target, statement.source):
            if name is not None and name not in initial:
                raise ProgramError(f"{name} is used in {edge.text!r} but not declared")
    return Program(variables, initial, entry, points, edges)


# --- Encoding ------------------------------------------------------------------------------


def edge_maps(program: Program, edge: CfgEdge) -> list[tuple[str, str, Mobius | Decreasing,
                                                             Fraction, Fraction | None]]:
    """One (read variable, written variable, T, L, K) per variable: the clamped map
    min(K, max(L, T(y))) of the edge on that variable.  Unassigned variables get identities."""
    s = edge.statement
    maps = []
    for z in program.variables:
        if s.kind == "assign" and z == s.target:
            maps.append((s.source, z, s.mapping, Fraction(0), None))
        elif s.kind == "assume" and z == s.target:
            maps.append((z, z, IDENTITY, s.low, s.high))
        else:
            maps.append((z, z, IDENTITY, Fraction(0), None))
    return maps


def clamp(value: Fraction, low: Fraction, high: Fraction | None) -> Fraction:
    value = max(low, value)
    return value if high is None else min(high, value)


def inverse(value: Fraction | None) -> Fraction | None:
    """J(v) = 1/v on rational data, with None standing for infinity: J(0) = oo, J(oo) = 0."""
    if value is None:
        return Fraction(0)
    return None if value == 0 else 1 / value


def add_top(names: list[str], floors: list[Fraction], edges: list[Edge],
            infinite: list[int]) -> None:
    """Give the vertices in `infinite` an infinite floor: an extra vertex with floor 1 and the
    loop y -> y + 1 has least fixed point infinity, and feeds them through identities."""
    if not infinite:
        return
    top = len(names)
    names.append(TOP)
    floors.append(Fraction(1))
    edges.append(Edge(top, top, SUCCESSOR, "top loop"))
    edges.extend(Edge(top, v, IDENTITY, "top feed") for v in infinite)


def vertex_index(program: Program, reached: list[str]) -> dict[tuple[str, str], int]:
    return {(p, x): i for i, (p, x) in enumerate((p, x) for p in reached
                                                for x in program.variables)}


def reciprocal_edge(source: int, target: int, mapping: Mobius, low: Fraction, name: str) -> Edge:
    """The lower end max(L, T(l)) of an increasing edge on the reciprocal sheet: z = 1/l goes to
    min(1/L, J T J(z)), where J T J(z) = (d z + c)/(b z + a) is the map of the reversed matrix
    (a > 0).  The cap K of the edge becomes the floor 1/K at the target."""
    flipped = Mobius.make(mapping.d, mapping.c, mapping.b, mapping.a)
    return Edge(source, target, flipped, name, Fraction(0), 1 / low if low > 0 else None)


def crossed_edges(upper: int, lower: int, upper_target: int, lower_target: int,
                  mapping: Decreasing, name: str) -> list[Edge]:
    """x := T(y) with T decreasing: the upper end of x is T(l_y) = (T o J)(1/l_y), and the
    reciprocal of its lower end is J(T(u_y)).  Each edge goes from one sheet to the other."""
    return [Edge(lower, upper_target, mapping.from_reciprocal(), name),
            Edge(upper, lower_target, mapping.to_reciprocal(), name)]


@dataclass
class Doubled:
    """The interval equations as one max-coupled network.  Vertex i < count is the upper end of
    the i-th (point, variable) pair and vertex count + i the reciprocal of its lower end; the
    vertices in `infinite` have an infinite floor."""

    names: list[str]
    floors: list[Fraction]
    infinite: set[int]
    edges: list[Edge]
    count: int

    def crossed(self) -> bool:
        return any((e.source < self.count) != (e.target < self.count) for e in self.edges)

    def network(self, keep: list[int]) -> Network:
        """The subnetwork on the vertices `keep`, with the extra vertex for infinite floors."""
        position = {v: i for i, v in enumerate(keep)}
        names = [self.names[v] for v in keep]
        floors = [Fraction(0) if v in self.infinite else self.floors[v] for v in keep]
        edges = [Edge(position[e.source], position[e.target], e.mapping, e.name, e.floor, e.cap)
                 for e in self.edges if e.source in position and e.target in position]
        add_top(names, floors, edges, [position[v] for v in keep if v in self.infinite])
        return Network(names, edges, floors)


def doubled_network(program: Program, reached: list[str], live: list[CfgEdge]) -> Doubled:
    """Upper sheet: u_(q,x) >= min(K, max(L, T(u_(p,y)))) for increasing T, floors hi_x at the
    entry.  Reciprocal sheet: the same edges conjugated by J, floors 1/lo_x at the entry; a cap K
    is the floor 1/K at the target and a constant T = kappa the floor 1/kappa there.  A decreasing
    T gives the two crossed edges instead."""
    index = vertex_index(program, reached)
    count = len(index)
    names = [f"{p}.{x}" for p, x in index] + [f"1/{p}.{x}" for p, x in index]
    floors = [Fraction(0)] * (2 * count)
    infinite: set[int] = set()

    def raise_floor(vertex: int, value: Fraction | None) -> None:
        if value is None:
            infinite.add(vertex)
        elif value > floors[vertex]:
            floors[vertex] = value

    for x, (lo, hi) in program.initial.items():
        raise_floor(index[program.entry, x], hi)
        raise_floor(count + index[program.entry, x], inverse(lo))
    edges = []
    for edge in live:
        for y, x, mapping, low, high in edge_maps(program, edge):
            upper, lower = index[edge.source, y], count + index[edge.source, y]
            upper_target, lower_target = index[edge.target, x], count + index[edge.target, x]
            if isinstance(mapping, Decreasing):
                edges.extend(crossed_edges(upper, lower, upper_target, lower_target, mapping,
                                           edge.text))
                continue
            edges.append(Edge(upper, upper_target, mapping, edge.text, low, high))
            if high is not None:
                raise_floor(lower_target, inverse(high))
            if mapping.a == 0:
                raise_floor(lower_target, inverse(clamp(mapping.b / mapping.d, low, high)))
            else:
                edges.append(reciprocal_edge(lower, lower_target, mapping, low, edge.text))
    return Doubled(names, floors, infinite, edges, count)


def reciprocal(value: Number) -> Number:
    if value is INF:
        return ZERO
    if value.p == 0 and value.q == 0:
        return INF
    norm = value.p * value.p - value.q * value.q * value.r
    return Surd.make(value.p / norm, -value.q / norm, value.r)


def merge_stats(total: Stats, part: Stats) -> None:
    for name in ("oracle_calls", "residual_evaluations", "comparisons", "critical_points",
                 "surds_checked", "field_violations", "denominator_roots_inside"):
        setattr(total, name, getattr(total, name) + getattr(part, name))
    total.largest_bits = max(total.largest_bits, part.largest_bits)


def solve_bounds(program: Program, reached: list[str], live: list[CfgEdge],
                 stats: Stats) -> tuple[dict[tuple[str, str], Number],
                                        dict[tuple[str, str], Number]]:
    """Upper bounds and reciprocals of lower bounds: the least fixed point of the doubled
    network.  Without crossed edges its two sheets are disjoint and are solved one at a time."""
    doubled = doubled_network(program, reached, live)
    count = doubled.count
    parts = ([list(range(2 * count))] if doubled.crossed() else
             [list(range(count)), list(range(count, 2 * count))])
    values: list[Number] = [ZERO] * (2 * count)
    for keep in parts:
        part = Stats(track_fields=stats.track_fields)
        solution = solve(doubled.network(keep), part).values
        merge_stats(stats, part)
        for i, v in enumerate(keep):
            values[v] = solution[i]
    index = vertex_index(program, reached)
    return ({key: values[i] for key, i in index.items()},
            {key: reciprocal(values[count + i]) for key, i in index.items()})


# --- Liveness rounds -----------------------------------------------------------------------


def meets(statement: Statement, lo: Number, hi: Number) -> bool:
    """[lo, hi] meets [L, K]: max(lo, L) <= min(hi, K)."""
    low = lo if compare(lo, Surd(statement.low)) >= 0 else Surd(statement.low)
    high = hi if statement.high is None or compare(hi, Surd(statement.high)) <= 0 \
        else Surd(statement.high)
    return compare(low, high) <= 0


def reachable(program: Program, enabled: set[int]) -> tuple[list[str], list[CfgEdge]]:
    """Points reached from the entry through unguarded edges and the enabled guard edges."""
    usable = [e for i, e in enumerate(program.edges)
              if e.statement.kind != "assume" or i in enabled]
    reached, stack = {program.entry}, [program.entry]
    while stack:
        p = stack.pop()
        for e in usable:
            if e.source == p and e.target not in reached:
                reached.add(e.target)
                stack.append(e.target)
    order = [p for p in program.points if p in reached]
    return order, [e for e in usable if e.source in reached]


@dataclass
class Analysis:
    program: Program
    reached: list[str]
    live: list[CfgEdge]
    upper: dict[tuple[str, str], Number]
    lower: dict[tuple[str, str], Number]
    rounds: int
    stats: Stats = field(default_factory=Stats)

    def interval(self, point: str, variable: str) -> tuple[Number, Number] | None:
        if point not in self.reached:
            return None
        return self.lower[point, variable], self.upper[point, variable]


def analyze(program: Program, track_fields: bool = False) -> Analysis:
    """The least fixed point of the interval equations.

    Each round solves the doubled network on the points reached through unguarded edges and the
    guard edges already known to be live, then enables every guard edge from a reached point whose
    meet is nonempty.  Bounds only widen from round to round, so the enabled set only grows and
    at most one round more than the number of guard edges is needed.  With `track_fields`, the
    solver records how its numbers arise (Lemma R of the strongly polynomial note).
    """
    stats = Stats(track_fields=track_fields)
    enabled: set[int] = set()
    rounds = 0
    while True:
        rounds += 1
        reached, live = reachable(program, enabled)
        upper, lower = solve_bounds(program, reached, live, stats)
        found = {i for i, e in enumerate(program.edges)
                 if e.statement.kind == "assume" and e.source in reached
                 and meets(e.statement, lower[e.source, e.statement.target],
                           upper[e.source, e.statement.target])}
        if not enabled <= found:
            raise RuntimeError("a live guard edge became dead; the rounds are not monotone")
        if found == enabled:
            return Analysis(program, reached, live, upper, lower, rounds, stats)
        enabled = found


def projection_analysis(program: Program, track_fields: bool = False) -> Analysis:
    """One solve with every guard edge enabled (meets replaced by clamps): sound, but larger than
    the least fixed point when a guard's meet is empty."""
    stats = Stats(track_fields=track_fields)
    enabled = {i for i, e in enumerate(program.edges) if e.statement.kind == "assume"
               and (e.statement.high is None or e.statement.low <= e.statement.high)}
    reached, live = reachable(program, enabled)
    upper, lower = solve_bounds(program, reached, live, stats)
    return Analysis(program, reached, live, upper, lower, 1, stats)


# --- Baselines: Kleene iteration and widening with narrowing -------------------------------

Box = dict[str, tuple[Any, Any]] | None  # endpoints are rationals or float('inf')
INFINITY = float("inf")


def apply_exact(mapping: Mobius | Decreasing, value: Any) -> Any:
    """T(value) with the continuous extension: T(oo) the limit, T(0) = oo when d = 0."""
    if value == INFINITY:
        if mapping.c > 0:
            return mapping.a / mapping.c
        return INFINITY if mapping.a > 0 else mapping.b / mapping.d
    if mapping.c * value + mapping.d == 0:
        return INFINITY
    return (mapping.a * value + mapping.b) / (mapping.c * value + mapping.d)


def transfer(statement: Statement, box: Box) -> Box:
    if box is None or statement.kind == "skip":
        return box
    new = dict(box)
    if statement.kind == "assign":
        lo, hi = box[statement.source]
        if isinstance(statement.mapping, Decreasing):
            lo, hi = hi, lo
        new[statement.target] = (apply_exact(statement.mapping, lo),
                                 apply_exact(statement.mapping, hi))
        return new
    lo, hi = box[statement.target]
    lo, hi = max(lo, statement.low), hi if statement.high is None else min(hi, statement.high)
    if lo > hi:
        return None
    new[statement.target] = (lo, hi)
    return new


def join(first: Box, second: Box) -> Box:
    if first is None:
        return second
    if second is None:
        return first
    return {x: (min(first[x][0], second[x][0]), max(first[x][1], second[x][1])) for x in first}


def initial_box(program: Program) -> Box:
    return {x: (lo, INFINITY if hi is None else hi) for x, (lo, hi) in program.initial.items()}


def kleene(program: Program, sweeps: int) -> tuple[dict[str, Box], int | None]:
    """Round-robin Kleene iteration from bottom; the sweep count at which it stabilized, if any."""
    boxes: dict[str, Box] = {p: None for p in program.points}
    boxes[program.entry] = initial_box(program)
    for sweep in range(1, sweeps + 1):
        changed = False
        for edge in program.edges:
            new = join(boxes[edge.target], transfer(edge.statement, boxes[edge.source]))
            if new != boxes[edge.target]:
                boxes[edge.target], changed = new, True
        if not changed:
            return boxes, sweep
    return boxes, None


def widening_points(program: Program) -> set[str]:
    """Targets of back edges of a depth-first search from the entry: the loop heads."""
    heads, state = set(), {}

    def visit(p: str) -> None:
        state[p] = "open"
        for e in program.edges:
            if e.source == p:
                if state.get(e.target) == "open":
                    heads.add(e.target)
                elif e.target not in state:
                    visit(e.target)
        state[p] = "done"
    visit(program.entry)
    return heads


def widen(old: Box, new: Box) -> Box:
    """Unstable bounds jump to the ends of the domain [0, oo]."""
    if old is None or new is None:
        return new if old is None else old
    return {x: (old[x][0] if new[x][0] >= old[x][0] else Fraction(0),
                old[x][1] if new[x][1] <= old[x][1] else INFINITY) for x in old}


def narrow(old: Box, new: Box) -> Box:
    """Only bounds at the ends of the domain are refined."""
    if old is None or new is None:
        return new
    return {x: (new[x][0] if old[x][0] == 0 else old[x][0],
                new[x][1] if old[x][1] == INFINITY else old[x][1]) for x in old}


def widen_narrow(program: Program) -> dict[str, Box]:
    """Classical analysis: widening at loop heads until stable, then narrowing until stable."""
    heads = widening_points(program)
    boxes: dict[str, Box] = {p: None for p in program.points}
    boxes[program.entry] = initial_box(program)
    for _ in range(10_000):
        changed = False
        for edge in program.edges:
            new = join(boxes[edge.target], transfer(edge.statement, boxes[edge.source]))
            if edge.target in heads:
                new = widen(boxes[edge.target], new)
            if new != boxes[edge.target]:
                boxes[edge.target], changed = new, True
        if not changed:
            break
    for _ in range(10_000):
        step: dict[str, Box] = {p: None for p in program.points}
        step[program.entry] = initial_box(program)
        for edge in program.edges:
            step[edge.target] = join(step[edge.target], transfer(edge.statement,
                                                                 boxes[edge.source]))
        new_boxes = {p: narrow(boxes[p], step[p]) if p in heads else step[p]
                     for p in program.points}
        if new_boxes == boxes:
            break
        boxes = new_boxes
    return boxes


# --- Examples and reporting ----------------------------------------------------------------

EXAMPLES: dict[str, str] = {
    "halving loop": """
        # while (*) { assume x <= 100; x := x/2 + 3 }
        var x in [0, 0]
        entry -> head: skip
        head -> body: assume x <= 100
        body -> head: x := x/2 + 3
        head -> exit: skip
    """,
    "lower guard": """
        # while (*) { assume x >= 4; x := x/2 + 1 }, a floor clamp in the mirror
        var x in [10, 10]
        entry -> head: skip
        head -> body: assume x >= 4
        body -> head: x := x/2 + 1
        head -> exit: skip
    """,
    "Mobius pair": """
        # two Mobius updates in one loop, approaching (1 + sqrt 5)/2 from both sides
        var x in [0, 0]
        var y in [5, 5]
        entry -> head: skip
        head -> mid: x := (2*x + 1)/(x + 1)
        mid -> head: y := (2*y + 1)/(y + 1)
        head -> exit: skip
    """,
    "nested loops": """
        # while (*) { assume x <= 10; y := 2x; while (*) { y := (2y + 1)/(y + 1) }; x := 3x/2 }
        var x in [1, 2]
        var y in [0, 0]
        entry -> outer: skip
        outer -> body: assume x <= 10
        body -> inner: y := 2*x
        inner -> step: y := (2*y + 1)/(y + 1)
        step -> inner: skip
        inner -> outer: x := 3/2*x
        outer -> exit: skip
    """,
    "guard at the limit": """
        # the halving loop, then assume x >= 6: no run passes, but the interval [0, 6] meets it
        var x in [0, 0]
        entry -> head: skip
        head -> body: assume x <= 100
        body -> head: x := x/2 + 3
        head -> exit: assume x >= 6
    """,
    "dead guard": """
        # while (*) { assume x >= 2; x := x + 1 }: the guard never holds
        var x in [1, 1]
        entry -> head: skip
        head -> body: assume x >= 2
        body -> head: x := x + 1
        head -> exit: skip
    """,
    "dormant loop": """
        # x stays 0 although the loop x := 2x/(x + 1) has the fixed point 1
        var x in [0, 0]
        var y in [1, 1]
        entry -> head: skip
        head -> head: x := (2*x)/(x + 1)
        head -> exit: y := 4*x + 1
    """,
    "continued fraction": """
        # while (*) { x := 1 + 1/x; x := 1 + 1/x }: decreasing updates with d = 0
        var x in [1, 1]
        entry -> head: skip
        head -> mid: x := (x + 1)/x
        mid -> head: x := (x + 1)/x
    """,
    "alternating limit": """
        # while (*) { x := 2/(1 + x); x := 2/(1 + x) }, then assume x >= 1: every run stays
        # below 1 at the head, but the interval [0, 1] meets the guard
        var x in [0, 0]
        entry -> head: skip
        head -> mid: x := 2/(1 + x)
        mid -> head: x := 2/(1 + x)
        head -> exit: assume x >= 1
    """,
}


def exact(value: Number) -> str:
    return "inf" if value is INF else str(canonical(value))


def approx(value: Number) -> str:
    return "inf" if value is INF else value.decimal(8)


def float_text(value: Any) -> str:
    return "inf" if value == INFINITY else f"{float(value):.8g}"


def report(analysis: Analysis) -> str:
    """JSON with one line per program point: exact intervals, then decimal approximations."""
    program = analysis.program
    sections = []
    for name, show in (("intervals", exact), ("approx", approx)):
        lines = []
        for p in program.points:
            value: Any = "unreachable"
            if p in analysis.reached:
                value = {x: [show(v) for v in analysis.interval(p, x)] for x in program.variables}
            lines.append(f"    {json.dumps(p)}: {json.dumps(value)}")
        sections.append(f'  "{name}": {{\n' + ",\n".join(lines) + "\n  }")
    header = (f'  "rounds": {analysis.rounds},\n  "oracle_calls": {analysis.stats.oracle_calls},'
              f'\n  "critical_points": {analysis.stats.critical_points}')
    return "{\n" + ",\n".join([header] + sections) + "\n}"


def describe_box(program: Program, box: Box, analysis: Analysis, point: str) -> str:
    """A baseline's box, each bound written as the exact bound plus or minus its gap."""
    if box is None:
        return "unreachable"
    parts = []
    for x in program.variables:
        bounds = analysis.interval(point, x)
        texts = []
        for value, reference in zip(box[x], bounds or (None, None)):
            if reference is None or value == INFINITY or reference is INF:
                texts.append(float_text(value))
                continue
            if reference.q == 0 and value == reference.p:
                texts.append(exact(reference))
                continue
            with localcontext() as context:
                context.prec = 1000
                gap = Decimal(value.numerator) / Decimal(value.denominator) - Decimal(
                    reference.decimal(990))
            if abs(gap) > Decimal("1e-6"):
                texts.append(float_text(value))
            else:
                texts.append(f"{exact(reference)} {'+' if gap > 0 else '-'} {abs(gap):.2g}")
        parts.append(f"{x} in [{texts[0]}, {texts[1]}]")
    return ", ".join(parts)


def print_example(name: str, text: str) -> None:
    program = parse_program(text)
    analysis = analyze(program)
    print(f"# {name}")
    for p in program.points:
        if p not in analysis.reached:
            print(f"  {p}: unreachable")
            continue
        parts = []
        for x in program.variables:
            lo, hi = analysis.interval(p, x)
            parts.append(f"{x} in [{exact(lo)}, {exact(hi)}]")
        print(f"  {p}: " + ", ".join(parts))
    print(f"  rounds {analysis.rounds}, oracle calls {analysis.stats.oracle_calls}")
    boxes, stable = kleene(program, 200)
    widened = widen_narrow(program)
    heads = widening_points(program)
    print("  Kleene iteration: " + (f"stable after {stable} sweeps" if stable else
                                    "not stable after 200 sweeps"))
    for p in program.points:  # Loop heads, and points whose reachability differs.
        if p in heads or (boxes[p] is None) != (p not in analysis.reached):
            print(f"    {p}: {describe_box(program, boxes[p], analysis, p)}")
    print("  widening and narrowing:")
    for p in program.points:
        if p in heads or (widened[p] is None) != (p not in analysis.reached):
            print(f"    {p}: {describe_box(program, widened[p], analysis, p)}")
    if name == "dead guard":
        projected = projection_analysis(program)
        lo, hi = projected.interval("head", "x")
        print(f"  clamps without liveness rounds: head: x in [{exact(lo)}, {exact(hi)}]")


def main() -> None:
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    if len(sys.argv) > 2 or sys.argv[1:] == ["--help"]:
        print("usage: python3 exact_intervals.py [program.cfg | -]")
        return
    if len(sys.argv) == 1:
        for name, text in EXAMPLES.items():
            print_example(name, text)
        return
    text = sys.stdin.read() if sys.argv[1] == "-" else Path(sys.argv[1]).read_text()
    try:
        program = parse_program(text)
    except ProgramError as error:
        sys.exit(f"error: {error}")
    print(report(analyze(program)))


if __name__ == "__main__":
    main()
