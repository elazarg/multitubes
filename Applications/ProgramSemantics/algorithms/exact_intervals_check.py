#!/usr/bin/env python3
"""Check exact_intervals.py against independent computations.

Every interval reported by the analysis is checked as follows.

* Exact substitution: the reported boxes are a fixed point of the classical interval equations,
  with an exact arithmetic of p + q*sqrt(r) written for this checker.
* Leastness, three ways: an independent pipeline (its own encoding, its own liveness rounds,
  and the lasso formulas T3 and T9 evaluated by brute force with numeric thresholds, or T3 on
  the two-sheet network when the program has a decreasing update); floating Kleene iteration of
  the interval equations; and, on programs with integer slopes at least 1, a saturation solver
  in the style of Su and Wagner over the integers.
* Concrete executions: random runs in exact rationals stay inside the intervals, and on programs
  without guards, runs built from the maximizing lassos approach every bound.  The examples
  carry hand-built witness runs that attain or approach their bounds.
* Lemma R of the strongly polynomial note holds on every solve.
* Decreasing updates: targeted cases with stated intervals, random programs with at least one
  decreasing update, and, without them, the doubled network solved whole against its sheets.
* Five broken variants must be caught: no positivity reduction, an oracle without the
  stabilization test, a reciprocal sheet that ignores lower-guard clamps, clamps without
  liveness rounds, and decreasing updates without crossed edges.  The program-level forms of
  N1, the negative-slope loop and P11 are replayed.

Any failure exits with status 1.

usage: python3 exact_intervals_check.py [--quick]
"""

from __future__ import annotations

import math
import sys
import time
from collections import Counter
from fractions import Fraction as F
from functools import cache
from random import Random

sys.dont_write_bytecode = True

import exact_intervals as ei  # noqa: E402  (also puts the network solver on the path)
import strongly_polynomial_networks as spn  # noqa: E402
from exact_intervals import (EXAMPLES, ProgramError, analyze, parse_program,  # noqa: E402
                             projection_analysis)

INFTY = math.inf


def fail(message: str) -> None:
    print(f"FAILED: {message}")
    sys.exit(1)


# --- Exact numbers p + q sqrt(r), written independently of the solver ------------------------


def parts(value):
    """(p, q, r) for a reported finite number, None for infinity."""
    if value is ei.INF:
        return None
    if isinstance(value, F):
        return (value, F(0), F(0))
    return (F(value.p), F(value.q), F(value.r))


def sgn(x) -> int:
    return (x > 0) - (x < 0)


def sign_one(u, s, d) -> int:
    """Sign of u + s sqrt(d), d >= 0."""
    if s == 0 or d == 0:
        return sgn(u)
    a, b = sgn(u), sgn(s)
    if a == 0 or a == b:
        return b
    return a * sgn(u * u - s * s * d)


def sign_two(u, s, d, t, e) -> int:
    """Sign of u + s sqrt(d) + t sqrt(e)."""
    if t == 0 or e == 0:
        return sign_one(u, s, d)
    if s == 0 or d == 0:
        return sign_one(u, t, e)
    if d == e:
        return sign_one(u, s + t, d)
    a, b = sign_one(u, s, d), sgn(t)
    if a == 0 or a == b:
        return b
    c = sign_one(u * u + s * s * d - t * t * e, 2 * u * s, d)
    return a if c > 0 else b if c < 0 else 0


def cmp(first, second) -> int:
    """Order on finite numbers p + q sqrt(r), rationals and infinity (None or INF)."""
    x = first if first is None or isinstance(first, tuple) else parts(first)
    y = second if second is None or isinstance(second, tuple) else parts(second)
    if x is None or y is None:
        return (x is None) - (y is None)
    return sign_two(x[0] - y[0], x[1], x[2], -y[1], y[2])


def apply_mobius(m, x):
    """T(x) for T = (a, b, c, d) and x = (p, q, r) or None (infinity), exactly, with the
    continuous extension: T(oo) is the limit, and T(0) = oo when d = 0."""
    a, b, c, d = m
    if x is None:
        if c > 0:
            return (a / c, F(0), F(0))
        return None if a > 0 else (b / d, F(0), F(0))
    p, q, r = x
    if q == 0 or r == 0:
        if c * p + d == 0:
            return None
        return ((a * p + b) / (c * p + d), F(0), F(0))
    tp, tq, bp, bq = a * p + b, a * q, c * p + d, c * q
    if bq == 0:
        return (tp / bp, tq / bp, r)
    norm = bp * bp - bq * bq * r
    return ((tp * bp - tq * bq * r) / norm, (tq * bp - tp * bq) / norm, r)


def to_float(value) -> float:
    x = value if value is None or isinstance(value, tuple) else parts(value)
    if x is None:
        return INFTY
    return float(x[0]) + float(x[1]) * math.sqrt(float(x[2]))


def mobius_of(statement) -> tuple[F, F, F, F]:
    m = statement.mapping
    return (F(m.a), F(m.b), F(m.c), F(m.d))


@cache
def float_mobius(statement) -> tuple[float, float, float, float]:
    return tuple(float(v) for v in mobius_of(statement))


@cache
def is_decreasing(statement) -> bool:
    """An update (a y + b)/(c y + d) with b c > a d, read off its coefficients."""
    if statement.kind != "assign":
        return False
    a, b, c, d = mobius_of(statement)
    return b * c > a * d


def has_decreasing(program) -> bool:
    return any(is_decreasing(e.statement) for e in program.edges)


# --- Random programs -----------------------------------------------------------------------

SLOPES = [F(0), F(1, 4), F(1, 2), F(3, 4), F(1), F(1), F(3, 2), F(2), F(3)]
SHIFTS = [F(0), F(0), F(1, 2), F(1), F(2), F(3)]
VARIABLES = ["x", "y", "z"]


def number(value: F) -> str:
    return str(value)


def decreasing_update(rng: Random, target: str, source: str) -> str:
    """target := (a y + b)/(c y + d) with b c > a d, often with d = 0, in the accepted spellings
    `b/y`, `b/(c*y + d)`, `(a*y + b)/(c*y)` and `(a*y + b)/(c*y + d)`."""
    while True:
        a = F(rng.randint(0, 4), rng.randint(1, 3))
        b = F(rng.randint(1, 4), rng.randint(1, 2))
        c = F(rng.randint(1, 3), rng.randint(1, 2))
        d = F(0) if rng.random() < 0.35 else F(rng.randint(1, 4), rng.randint(1, 2))
        if b * c > a * d:
            break
    top = number(b) if a == 0 else f"({number(a)}*{source} + {number(b)})"
    if d == 0:
        bottom = source if c == 1 else f"({number(c)}*{source})"
    else:
        bottom = f"({number(c)}*{source} + {number(d)})"
    return f"{target} := {top}/{bottom}"


def random_statement(rng: Random, variables, guards: bool, mobius: bool, integer: bool,
                     decreasing: bool = False) -> str:
    roll = rng.random()
    if roll < 0.12:
        return "skip"
    if guards and roll < 0.40:
        x = rng.choice(variables)
        if integer:  # Large caps make rising cycles climb for many turns before saturating.
            low, high = rng.randint(0, 6), rng.choice([rng.randint(0, 14), rng.randint(20, 400)])
        else:
            low, high = F(rng.randint(0, 12), 2), F(rng.randint(0, 24), 2)
        kind = rng.random()
        if kind < 0.45:
            return f"assume {x} <= {number(F(high))}"
        if kind < 0.85:
            return f"assume {x} >= {number(F(low))}"
        top = F(low) + (F(high // 2) if integer else F(high) / 2)
        return f"assume {number(F(low))} <= {x} <= {number(top)}"
    target, source = rng.choice(variables), rng.choice(variables)
    if integer:
        return f"{target} := {rng.choice([1, 1, 2, 3])}*{source} + {rng.randint(0, 3)}"
    if decreasing and rng.random() < 0.4:
        return decreasing_update(rng, target, source)
    if mobius and roll < 0.58:
        while True:
            a, b = F(rng.randint(0, 6), rng.randint(1, 3)), F(rng.randint(0, 4), rng.randint(1, 2))
            c, d = F(rng.randint(1, 3), rng.randint(1, 2)), F(rng.randint(1, 4), rng.randint(1, 2))
            if a * d >= b * c:
                return f"{target} := ({number(a)}*{source} + {number(b)})/({number(c)}*{source}" \
                       f" + {number(d)})"
    a, b = rng.choice(SLOPES), rng.choice(SHIFTS)
    if a == 0:
        return f"{target} := {number(b)}"
    return f"{target} := {number(a)}*{source}" + (f" + {number(b)}" if b else "")


def random_program(rng: Random, max_points: int, max_variables: int, guards: bool = True,
                   mobius: bool = True, integer: bool = False, decreasing: bool = False) -> str:
    count = rng.randint(2, max_points)
    variables = VARIABLES[:rng.randint(1, max_variables)]
    lines = []
    for x in variables:
        lo = F(rng.randint(0, 3)) if integer else rng.choice([F(0), F(0), F(1, 2), F(1), F(2)])
        hi = "inf" if rng.random() < 0.08 else number(lo + (F(rng.randint(0, 3)) if integer
                                                             else rng.choice([F(0), F(1), F(3)])))
        lines.append(f"var {x} in [{number(lo)}, {hi}]")
    arcs = [(rng.randrange(i), i) for i in range(1, count)]
    arcs += [(rng.randrange(count), rng.randrange(count)) for _ in range(rng.randint(1, count + 1))]
    rng.shuffle(arcs)
    lines.append("entry p0")
    for u, v in arcs:
        statement = random_statement(rng, variables, guards, mobius, integer, decreasing)
        lines.append(f"p{u} -> p{v}: {statement}")
    return "\n".join(lines)


def loop_program(rng: Random, integer: bool, decreasing: bool = False) -> str:
    """Two guarded loops in sequence or nested, with a back edge between them: the shape of the
    examples, with random updates and constants."""
    variables = VARIABLES[:2]
    lines = []
    for x in variables:
        lo = F(rng.randint(0, 3)) if integer else rng.choice([F(0), F(1, 2), F(1), F(4)])
        lines.append(f"var {x} in [{number(lo)}, {number(lo + rng.randint(0, 3))}]")

    def update() -> str:
        return random_statement(rng, variables, False, not integer, integer, decreasing)

    def guard(x: str) -> str:
        if integer:
            return rng.choice([f"assume {x} <= {rng.randint(20, 400)}",
                               f"assume {x} >= {rng.randint(0, 20)}"])
        return rng.choice([f"assume {x} <= {number(F(rng.randint(1, 80), 2))}",
                           f"assume {x} >= {number(F(rng.randint(0, 20), 2))}"])
    def body(x: str) -> str:  # An update of the guarded variable.
        if integer:
            return f"{x} := {rng.choice([1, 1, 2])}*{x} + {rng.randint(1, 3)}"
        return random_statement(rng, [x], False, True, False, decreasing)
    x, y = rng.choice([("x", "y"), ("y", "x"), ("x", "x")])
    lines += ["entry e", "e -> h1: skip", f"h1 -> b1: {guard(x)}", f"b1 -> h1: {body(x)}",
              f"h1 -> h2: {update()}", f"h2 -> b2: {guard(y)}", f"b2 -> h2: {body(y)}",
              f"h2 -> {rng.choice(['h1', 'out'])}: {update()}", "h2 -> out: skip"]
    return "\n".join(lines)


# --- Exact substitution into the interval equations ----------------------------------------


def exact_box(analysis, point):
    if point not in analysis.reached:
        return None
    return {x: tuple(parts(v) for v in analysis.interval(point, x))
            for x in analysis.program.variables}


def exact_transfer(statement, box):
    if box is None or statement.kind == "skip":
        return box
    new = dict(box)
    if statement.kind == "assign":
        lo, hi = box[statement.source]
        if is_decreasing(statement):
            lo, hi = hi, lo
        m = mobius_of(statement)
        new[statement.target] = (apply_mobius(m, lo), apply_mobius(m, hi))
        return new
    lo, hi = box[statement.target]
    low = (F(statement.low), F(0), F(0))
    high = None if statement.high is None else (F(statement.high), F(0), F(0))
    lo = lo if cmp(lo, low) >= 0 else low
    hi = hi if cmp(hi, high) <= 0 else high
    if cmp(lo, hi) > 0:
        return None
    new[statement.target] = (lo, hi)
    return new


def exact_join(first, second):
    if first is None:
        return second
    if second is None:
        return first
    return {x: (first[x][0] if cmp(first[x][0], second[x][0]) <= 0 else second[x][0],
                first[x][1] if cmp(first[x][1], second[x][1]) >= 0 else second[x][1])
            for x in first}


def substitution_problems(analysis) -> list[str]:
    """The boxes must equal the right-hand sides of the interval equations, point by point."""
    program = analysis.program
    rhs = {p: None for p in program.points}
    rhs[program.entry] = {x: ((F(lo), F(0), F(0)), None if hi is None else (F(hi), F(0), F(0)))
                          for x, (lo, hi) in program.initial.items()}
    for edge in program.edges:
        rhs[edge.target] = exact_join(rhs[edge.target],
                                      exact_transfer(edge.statement,
                                                     exact_box(analysis, edge.source)))
    problems = []
    for p in program.points:
        mine, theirs = exact_box(analysis, p), rhs[p]
        if (mine is None) != (theirs is None):
            problems.append(f"{p}: reachability {mine is not None} against {theirs is not None}")
        elif mine is not None:
            for x in program.variables:
                if cmp(mine[x][0], theirs[x][0]) or cmp(mine[x][1], theirs[x][1]):
                    problems.append(f"{p}.{x}: {mine[x]} is not its right-hand side {theirs[x]}")
    return problems


# --- An independent pipeline: own encoding, own rounds, lasso formulas by brute force -------


def float_map(m, low, high, t: float) -> float:
    a, b, c, d = m
    if t == INFTY:
        y = a / c if c > 0 else (INFTY if a > 0 else b / d)
    elif c > 0 and t > 1e100:  # Avoid overflow to inf/inf on huge finite inputs.
        y = (a + b / t) / (c + d / t)
    elif c * t + d == 0:  # t = 0 and d = 0, so b > 0: T(0) = oo.
        y = INFTY
    else:
        y = (a * t + b) / (c * t + d)
    y = max(low, y)
    return y if high is None else min(high, y)


class FloatNet:
    """Vertices (point, variable) of the reached points; one edge per live edge and variable."""

    def __init__(self, program, reached, live_indices):
        self.vertices = [(p, x) for p in reached for x in program.variables]
        index = {v: i for i, v in enumerate(self.vertices)}
        self.floors = [0.0] * len(self.vertices)
        self.ceilings = [INFTY] * len(self.vertices)
        for x, (lo, hi) in program.initial.items():
            self.floors[index[program.entry, x]] = INFTY if hi is None else float(hi)
            self.ceilings[index[program.entry, x]] = float(lo)
        self.edges = []  # (source, target, (a, b, c, d) floats, low, high, cfg edge index)
        for k in live_indices:
            edge = program.edges[k]
            s = edge.statement
            for z in program.variables:
                if s.kind == "assign" and s.target == z:
                    m = tuple(float(v) for v in mobius_of(s))
                    self.edges.append((index[edge.source, s.source], index[edge.target, z], m,
                                       0.0, None, k))
                elif s.kind == "assume" and s.target == z:
                    self.edges.append((index[edge.source, z], index[edge.target, z],
                                       (1.0, 0.0, 0.0, 1.0), float(s.low),
                                       None if s.high is None else float(s.high), k))
                else:
                    self.edges.append((index[edge.source, z], index[edge.target, z],
                                       (1.0, 0.0, 0.0, 1.0), 0.0, None, k))
        self.index = index

    def point(self, v: int) -> str:
        return self.vertices[v][0]

    def apply(self, k: int, t: float) -> float:
        _, _, m, low, high, _ = self.edges[k]
        return float_map(m, low, high, t)

    def walk_value(self, walk, t: float) -> float:
        for k in walk:
            t = self.apply(k, t)
        return t

    def cycles_through(self, start: int):
        found = []

        def extend(v, seen, walk):
            for k, e in enumerate(self.edges):
                if e[0] != v:
                    continue
                if e[1] == start:
                    found.append(walk + [k])
                elif e[1] not in seen:
                    extend(e[1], seen | {e[1]}, walk + [k])
        extend(start, {start}, [])
        return found

    def walks_to(self, target: int):
        found = [(target, [])]

        def extend(v, seen, walk):
            for k, e in enumerate(self.edges):
                if e[1] == v and e[0] not in seen:
                    found.append((e[0], [k] + walk))
                    extend(e[0], seen | {e[0]}, [k] + walk)
        extend(target, {target}, [])
        return found

    def positive(self) -> set[int]:
        flags = [f > 0 for f in self.floors]
        changed = True
        while changed:
            changed = False
            for s, t, m, low, high, _ in self.edges:
                a, b = m[0], m[1]
                at_zero = float_map(m, low, high, 0.0) > 0
                on_positives = (high is None or high > 0) and (low > 0 or a > 0 or b > 0)
                if not flags[t] and (at_zero or (flags[s] and on_positives)):
                    flags[t] = changed = True
        return {v for v, flag in enumerate(flags) if flag}

    def finite(self) -> set[int]:
        flags = [c < INFTY for c in self.ceilings]
        changed = True
        while changed:
            changed = False
            for s, t, m, low, high, _ in self.edges:
                if not flags[t] and (flags[s] or float_map(m, low, high, INFTY) < INFTY):
                    flags[t] = changed = True
        return {v for v, flag in enumerate(flags) if flag}


def recip(t: float) -> float:
    return INFTY if t == 0 else 0.0 if t == INFTY else 1 / t


class DoubledFloatNet(FloatNet):
    """The interval equations on two sheets, in floats: vertex ("U", p, x) carries the upper end
    of x at p and ("R", p, x) the reciprocal of its lower end.  An increasing update has its map
    on U and the conjugate z -> 1/T(1/z) on R; a decreasing one sends R to U by y -> T(1/y) and
    U to R by y -> 1/T(y).  A guard [L, K] clamps U to [L, K] and R to [1/K, 1/L]."""

    def __init__(self, program, reached, live_indices):
        self.vertices = [(sheet, p, x) for sheet in "UR" for p in reached
                         for x in program.variables]
        index = {v: i for i, v in enumerate(self.vertices)}
        self.floors = [0.0] * len(self.vertices)
        for x, (lo, hi) in program.initial.items():
            self.floors[index["U", program.entry, x]] = INFTY if hi is None else float(hi)
            self.floors[index["R", program.entry, x]] = recip(float(lo))
        identity = (1.0, 0.0, 0.0, 1.0)
        self.edges = []
        for k in live_indices:
            edge = program.edges[k]
            s = edge.statement
            for z in program.variables:
                p, q = edge.source, edge.target
                if s.kind == "assign" and s.target == z:
                    y = s.source
                    a, b, c, d = float_mobius(s)
                    if is_decreasing(s):
                        self.edges += [(index["R", p, y], index["U", q, z], (b, a, d, c),
                                        0.0, None, k),
                                       (index["U", p, y], index["R", q, z], (c, d, a, b),
                                        0.0, None, k)]
                        continue
                    conjugate = (d, c, b, a) if a > 0 else (0.0, recip(b / d), 0.0, 1.0)
                    self.edges += [(index["U", p, y], index["U", q, z], (a, b, c, d),
                                    0.0, None, k),
                                   (index["R", p, y], index["R", q, z], conjugate, 0.0, None, k)]
                elif s.kind == "assume" and s.target == z:
                    low, high = float(s.low), None if s.high is None else float(s.high)
                    self.edges += [(index["U", p, z], index["U", q, z], identity, low, high, k),
                                   (index["R", p, z], index["R", q, z], identity,
                                    0.0 if high is None else recip(high),
                                    None if low == 0 else 1 / low, k)]
                else:
                    self.edges += [(index[sheet, p, z], index[sheet, q, z], identity, 0.0, None,
                                    k) for sheet in "UR"]
        self.index = index

    def point(self, v: int) -> str:
        return self.vertices[v][1]


def threshold_up(h) -> float:
    """pi(h) = inf{t > 0 : h(t) <= t}, by bisection on a logarithmic scale (T1)."""
    lo, hi = 1e-12, 1e12
    if h(hi) > hi:
        return INFTY
    if h(lo) <= lo:
        return 0.0
    for _ in range(200):
        mid = math.sqrt(lo * hi)
        if h(mid) <= mid:
            hi = mid
        else:
            lo = mid
    return hi


def threshold_down(h) -> float:
    """pi'(h) = sup{t >= 0 : h(t) >= t}, by bisection (the mirror of T1)."""
    lo, hi = 1e-12, 1e12
    if h(hi) >= hi:
        return INFTY
    if h(lo) < lo:
        return 0.0
    for _ in range(200):
        mid = math.sqrt(lo * hi)
        if h(mid) >= mid:
            lo = mid
        else:
            hi = mid
    return lo


def lasso_upper(net: FloatNet):
    """T3: x*_v = max over simple walks W: u -> v of T_W(s_u), s_u the floor joined, when
    x*_u > 0, with the thresholds of the simple cycles through u.  Also the maximizing lassos."""
    positive = net.positive()
    seeds, cycles = [], []
    for u in range(len(net.vertices)):
        seed, best = net.floors[u], None
        if u in positive:
            for cycle in net.cycles_through(u):
                pi = threshold_up(lambda t, c=cycle: net.walk_value(c, t))
                if pi > seed:
                    seed, best = pi, cycle
        seeds.append(seed)
        cycles.append(best)
    values, lassos = [], []
    for v in range(len(net.vertices)):
        best, lasso = 0.0, None
        for u, walk in net.walks_to(v):
            value = net.walk_value(walk, seeds[u])
            if value > best or lasso is None:
                best, lasso = max(best, value), (u, cycles[u], walk)
        values.append(best)
        lassos.append(lasso)
    return values, lassos


def lasso_lower(net: FloatNet):
    """T9 with clamps: x_v = min over simple walks W: u -> v of T_W(s_u), s_u the ceiling met,
    when x_u < oo, with the thresholds pi' of the simple cycles through u."""
    finite = net.finite()
    seeds, cycles = [], []
    for u in range(len(net.vertices)):
        seed, best = net.ceilings[u], None
        if u in finite:
            for cycle in net.cycles_through(u):
                pi = threshold_down(lambda t, c=cycle: net.walk_value(c, t))
                if pi < seed:
                    seed, best = pi, cycle
        seeds.append(seed)
        cycles.append(best)
    values, lassos = [], []
    for v in range(len(net.vertices)):
        best, lasso = INFTY, None
        for u, walk in net.walks_to(v):
            value = net.walk_value(walk, seeds[u])
            if value < best or lasso is None:
                best, lasso = min(best, value), (u, cycles[u], walk)
        values.append(best)
        lassos.append(lasso)
    return values, lassos


TOLERANCE = 1e-7


def close(x: float, y: float, tol: float = 1e-6) -> bool:
    if x == INFTY or y == INFTY:
        return x == y
    return abs(x - y) <= tol * (1 + abs(x) + abs(y))


def float_reachable(program, enabled):
    usable = [k for k, e in enumerate(program.edges)
              if e.statement.kind != "assume" or k in enabled]
    reached, stack = {program.entry}, [program.entry]
    while stack:
        p = stack.pop()
        for k in usable:
            e = program.edges[k]
            if e.source == p and e.target not in reached:
                reached.add(e.target)
                stack.append(e.target)
    order = [p for p in program.points if p in reached]
    return order, [k for k in usable if program.edges[k].source in reached]


def float_meets(statement, lo: float, hi: float, counts: Counter | None) -> bool:
    low = max(lo, float(statement.low))
    high = hi if statement.high is None else min(hi, float(statement.high))
    if counts is not None and high != INFTY and abs(low - high) <= 1e-6 * (1 + abs(low)):
        counts["near ties"] += 1
    return low <= high + TOLERANCE * (1 + abs(high) if high != INFTY else 1)


def doubled_rounds(program, counts: Counter | None = None):
    """The liveness rounds on the two-sheet network, evaluated by the lasso formula T3."""
    enabled: set[int] = set()
    while True:
        reached, live = float_reachable(program, enabled)
        net = DoubledFloatNet(program, reached, live)
        values, lassos = lasso_upper(net)

        def bounds(p, x):
            return recip(values[net.index["R", p, x]]), values[net.index["U", p, x]]
        found = {k for k, e in enumerate(program.edges)
                 if e.statement.kind == "assume" and e.source in reached
                 and float_meets(e.statement, *bounds(e.source, e.statement.target), counts)}
        if found == enabled:
            return reached, live, net, values, lassos
        enabled = found


def doubled_pipeline_problems(analysis, reference) -> list[str]:
    reached, live, net, values, _ = reference
    if reached != analysis.reached or sorted(live) != sorted(live_indices(analysis)):
        return [f"reached {analysis.reached} / live {sorted(live_indices(analysis))} against "
                f"the two-sheet lasso pipeline's {reached} / {sorted(live)}"]
    problems = []
    for p in reached:
        for x in analysis.program.variables:
            lo, hi = analysis.interval(p, x)
            if not close(to_float(hi), values[net.index["U", p, x]]):
                problems.append(f"{p}.{x}: upper {to_float(hi)} against the lasso formula "
                                f"{values[net.index['U', p, x]]}")
            if not close(recip(to_float(lo)), values[net.index["R", p, x]]):
                problems.append(f"{p}.{x}: lower {to_float(lo)} against the lasso formula "
                                f"{recip(values[net.index['R', p, x]])}")
    return problems


def independent_rounds(program, counts: Counter | None = None):
    """The liveness rounds, with both networks evaluated by the lasso formulas."""
    enabled: set[int] = set()
    while True:
        reached, live = float_reachable(program, enabled)
        net = FloatNet(program, reached, live)
        upper, up_lassos = lasso_upper(net)
        lower, down_lassos = lasso_lower(net)
        found = {k for k, e in enumerate(program.edges)
                 if e.statement.kind == "assume" and e.source in reached
                 and float_meets(e.statement, lower[net.index[e.source, e.statement.target]],
                                 upper[net.index[e.source, e.statement.target]], counts)}
        if found == enabled:
            return reached, live, net, upper, lower, up_lassos, down_lassos
        enabled = found


def live_indices(analysis) -> list[int]:
    return [k for k, e in enumerate(analysis.program.edges)
            if any(e is f for f in analysis.live)]


def pipeline_problems(analysis, reference) -> list[str]:
    reached, live, net, upper, lower, _, _ = reference
    problems = []
    if reached != analysis.reached or sorted(live) != sorted(live_indices(analysis)):
        problems.append(f"reached {analysis.reached} / live {sorted(live_indices(analysis))} "
                        f"against the lasso pipeline's {reached} / {sorted(live)}")
        return problems
    for i, (p, x) in enumerate(net.vertices):
        lo, hi = analysis.interval(p, x)
        if not close(to_float(hi), upper[i]):
            problems.append(f"{p}.{x}: upper {to_float(hi)} against lasso formula {upper[i]}")
        if not close(to_float(lo), lower[i]):
            problems.append(f"{p}.{x}: lower {to_float(lo)} against mirror lasso {lower[i]}")
    return problems


# --- Floating Kleene iteration of the interval equations -----------------------------------


def float_transfer(statement, box):
    if box is None or statement.kind == "skip":
        return box
    new = dict(box)
    if statement.kind == "assign":
        m = float_mobius(statement)
        lo, hi = box[statement.source]
        if is_decreasing(statement):
            lo, hi = hi, lo
        new[statement.target] = (float_map(m, 0.0, None, lo), float_map(m, 0.0, None, hi))
        return new
    lo, hi = box[statement.target]
    if not float_meets(statement, lo, hi, None):
        return None
    low = max(lo, float(statement.low))
    high = hi if statement.high is None else min(hi, float(statement.high))
    new[statement.target] = (low, max(low, high))  # The tolerance may leave high just below.
    return new


def float_kleene(program, sweeps: int):
    """Snapshots after sweeps/2 and sweeps rounds of round-robin Kleene iteration.  Guards are
    tested with a small tolerance, so a bound approaching a guard constant enables it."""
    boxes = {p: None for p in program.points}
    boxes[program.entry] = {x: (float(lo), INFTY if hi is None else float(hi))
                            for x, (lo, hi) in program.initial.items()}
    half = None
    for sweep in range(1, sweeps + 1):
        changed = False
        for edge in program.edges:
            out = float_transfer(edge.statement, boxes[edge.source])
            if out is None:
                continue
            old = boxes[edge.target]
            new = out if old is None else {
                x: (min(old[x][0], out[x][0]), max(old[x][1], out[x][1])) for x in out}
            if new != old:
                boxes[edge.target], changed = new, True
        if not changed:
            return boxes, boxes
        if sweep == sweeps // 2:
            half = {p: None if b is None else dict(b) for p, b in boxes.items()}
    return half, boxes


def kleene_problems(analysis, snapshots, counts: Counter | None) -> list[str]:
    half, full = snapshots
    problems = []
    for p in analysis.program.points:
        if (full[p] is None) != (p not in analysis.reached):
            problems.append(f"{p}: Kleene reachability differs")
            continue
        if full[p] is None:
            continue
        for x in analysis.program.variables:
            lo, hi = (to_float(v) for v in analysis.interval(p, x))
            for side, exact, now, before in (("upper", hi, full[p][x][1], half[p][x][1]),
                                             ("lower", lo, full[p][x][0], half[p][x][0])):
                if exact == INFTY:
                    if not (now == INFTY or now > before + 1e-9 or now > 1e12):
                        problems.append(f"{p}.{x}: {side} is infinite, Kleene settles at {now}")
                    elif counts is not None and now != INFTY and now < 1e12:
                        counts["slow divergence"] += 1
                    continue
                if close(now, exact):
                    continue
                moving = abs(now - before) > 1e-12 * (1 + abs(now))
                beyond = now > exact if side == "upper" else now < exact
                if moving and not beyond and abs(now - exact) < 1e3 * (1 + abs(exact)):
                    if counts is not None:
                        counts["slow convergence"] += 1
                    continue
                problems.append(f"{p}.{x}: {side} {exact} against Kleene {now} (was {before})")
    return problems


# --- Su-Wagner style integer saturation ----------------------------------------------------


def integer_transfer(statement, box):
    if box is None or statement.kind == "skip":
        return box
    new = dict(box)
    if statement.kind == "assign":
        a, b = int(statement.mapping.a), int(statement.mapping.b)
        lo, hi = box[statement.source]
        new[statement.target] = (a * lo + b, a * hi + b)
        return new
    lo, hi = box[statement.target]
    lo = max(lo, int(statement.low))
    hi = hi if statement.high is None else min(hi, int(statement.high))
    if lo > hi:
        return None
    new[statement.target] = (lo, hi)
    return new


def read_variable(statement, z: str) -> str:
    return statement.source if statement.kind == "assign" and statement.target == z else z


def upper_piece(statement, z: str):
    """The upper-bound transfer of a live edge on variable z: min(K, A y + B)."""
    if statement.kind == "assign" and statement.target == z:
        return int(statement.mapping.a), int(statement.mapping.b), INFTY
    if statement.kind == "assume" and statement.target == z and statement.high is not None:
        return 1, 0, int(statement.high)
    return 1, 0, INFTY


SATURATIONS = Counter()


def su_wagner(program, limit: int = 200_000):
    """Least solution over the integers: chaotic iteration from bottom, and whenever an upper
    bound keeps rising, the closed walk that raises it is saturated at once.  With integer slopes
    at least 1, a rising closed walk h(y) = min(K', A y + B) climbs by at least 1 per turn until
    it reaches its cap K' (or forever), so jumping there only skips Kleene steps (Su and Wagner,
    Lemma 5)."""
    boxes = {p: None for p in program.points}
    boxes[program.entry] = {x: (int(lo), INFTY if hi is None else int(hi))
                            for x, (lo, hi) in program.initial.items()}
    pred: dict[tuple[str, str], tuple[int, tuple[str, str]]] = {}
    rises: Counter = Counter()
    bound = len(program.points) * len(program.variables) + 1
    for _ in range(limit):
        changed = False
        for k, edge in enumerate(program.edges):
            out = integer_transfer(edge.statement, boxes[edge.source])
            if out is None:
                continue
            old = boxes[edge.target]
            new = out if old is None else {x: (min(old[x][0], out[x][0]),
                                               max(old[x][1], out[x][1])) for x in out}
            if new == old:
                continue
            changed = True
            for z in program.variables:
                if old is None or new[z][1] > old[z][1]:
                    pred[edge.target, z] = (k, (edge.source, read_variable(edge.statement, z)))
                    rises[edge.target, z] += 1
            boxes[edge.target] = new
            for z in program.variables:
                if rises[edge.target, z] > bound:
                    saturate(program, boxes, pred, (edge.target, z))
                    rises.clear()
        if not changed:
            return boxes
    fail("the integer saturation solver did not terminate")


def saturate(program, boxes, pred, start) -> None:
    seen, vertex, trail = {}, start, []
    while vertex not in seen and vertex in pred:
        seen[vertex] = len(trail)
        k, source = pred[vertex]
        trail.append((k, source, vertex))
        vertex = source
    if vertex not in seen:
        return
    cycle = list(reversed(trail[seen[vertex]:]))  # chronological, from base back to base
    A, B, K = 1, 0, INFTY
    for k, source, target in cycle:
        a, b, cap = upper_piece(program.edges[k].statement, target[1])
        A, B, K = a * A, a * B + b, min(cap, a * K + b)
    base_point, base_variable = vertex
    lo, y = boxes[base_point][base_variable]
    if y != INFTY and min(K, A * y + B) > y:
        boxes[base_point] = {**boxes[base_point], base_variable: (lo, K)}
        SATURATIONS["to a cap" if K != INFTY else "to infinity"] += 1


def integer_problems(analysis, boxes) -> list[str]:
    problems = []
    for p in analysis.program.points:
        if (boxes[p] is None) != (p not in analysis.reached):
            problems.append(f"{p}: integer reachability differs")
            continue
        if boxes[p] is None:
            continue
        for x in analysis.program.variables:
            mine = analysis.interval(p, x)
            for side, value in zip(("lower", "upper"), boxes[p][x]):
                exact = mine[0] if side == "lower" else mine[1]
                expected = None if value == INFTY else (F(value), F(0), F(0))
                if cmp(exact, expected) != 0:
                    problems.append(f"{p}.{x}: {side} {exact} against integer saturation {value}")
    return problems


# --- Concrete executions -------------------------------------------------------------------


def apply_concrete(statement, state):
    """One concrete step in exact rationals and INFTY; None when a guard blocks.  Updates are
    extended continuously to [0, oo]: 1/0 = oo and T(oo) is the limit at infinity."""
    if statement.kind == "skip":
        return state
    if statement.kind == "assume":
        value = state[statement.target]
        if value < statement.low or (statement.high is not None and value > statement.high):
            return None
        return state
    a, b, c, d = mobius_of(statement)
    new = dict(state)
    y = state[statement.source]
    if y == INFTY:
        new[statement.target] = a / c if c > 0 else INFTY if a > 0 else b / d
    elif c * y + d == 0:
        new[statement.target] = INFTY
    else:
        new[statement.target] = (a * y + b) / (c * y + d)
    return new


def concrete(value):
    """A concrete value as an exact number: None for infinity."""
    return None if value == INFTY else (F(value), F(0), F(0))


def random_state(rng: Random, program, corner: str | None = None):
    state = {}
    for x, (lo, hi) in program.initial.items():
        top = hi if hi is not None else lo + rng.randint(0, 50)
        if corner == "lo":
            state[x] = F(lo)
        elif corner == "hi":
            state[x] = F(top)
        else:
            state[x] = F(lo) + (F(top) - F(lo)) * F(rng.randint(0, 16), 16)
    return state


def soundness_problems(analysis, rng: Random, runs: int, steps: int, counts: Counter):
    program = analysis.program
    outgoing = {p: [e for e in program.edges if e.source == p] for p in program.points}
    problems = []

    def check(point, state):
        counts["states checked"] += 1
        if point not in analysis.reached:
            problems.append(f"concrete run reaches {point}, reported unreachable")
            return
        for x, value in state.items():
            lo, hi = analysis.interval(point, x)
            if cmp(lo, concrete(value)) > 0 or cmp(concrete(value), hi) > 0:
                problems.append(f"{point}.{x} = {value} outside [{lo}, {hi}]")
    for run in range(runs):
        state = random_state(rng, program, ["lo", "hi", None][run % 3])
        point = program.entry
        check(point, state)
        for _ in range(steps):
            choices = [(e, s) for e in outgoing[point]
                       if (s := apply_concrete(e.statement, state)) is not None]
            if not choices:
                break
            edge, state = rng.choice(choices)
            point = edge.target
            check(point, state)
            if problems:
                return problems
    return problems


def run_floats(program, state, edges) -> dict | None:
    for k in edges:
        statement = program.edges[k].statement
        if statement.kind == "assume":
            value = state[statement.target]
            if value < float(statement.low) - 1e-12 or (
                    statement.high is not None and value > float(statement.high) + 1e-12):
                return None
        elif statement.kind == "assign":
            m = float_mobius(statement)
            state = dict(state)
            state[statement.target] = float_map(m, 0.0, None, state[statement.source])
    return state


def cfg_path(program, live, start: str, goal: str) -> list[int] | None:
    parent, queue = {start: None}, [start]
    for p in queue:
        if p == goal:
            break
        for k in live:
            e = program.edges[k]
            if e.source == p and e.target not in parent:
                parent[e.target] = (p, k)
                queue.append(e.target)
    if goal not in parent:
        return None
    path, p = [], goal
    while parent[p] is not None:
        p, k = parent[p]
        path.append(k)
    return path[::-1]


def positive_prefix(program, net: FloatNet, live, u: int) -> list[int] | None:
    """A run from the entry, started at the upper corner, with a positive value at vertex u."""
    entry_vertices = {v for v in range(len(net.vertices)) if net.point(v) == program.entry}
    parent: dict = {}
    queue = []
    for v in entry_vertices:
        if net.floors[v] > 0:
            parent[v] = ("seed", [])
            queue.append(v)
    for k, (s, t, m, low, high, cfg) in enumerate(net.edges):
        if t not in parent and float_map(m, low, high, 0.0) > 0:
            prefix = cfg_path(program, live, program.entry, net.point(s))
            if prefix is not None:
                parent[t] = ("seed", prefix + [cfg])
                queue.append(t)
    for v in queue:
        for k, (s, t, m, low, high, cfg) in enumerate(net.edges):
            if s == v and t not in parent and (high is None or high > 0) and (
                    low > 0 or m[0] > 0 or m[1] > 0):
                parent[t] = (v, cfg)
                queue.append(t)
    if u not in parent:
        return None
    path, v = [], u
    while parent[v][0] != "seed":
        v, cfg = parent[v]
        path.append(cfg)
    return parent[v][1] + path[::-1]


def approach_problems(analysis, reference, counts: Counter, assert_all: bool) -> list[str]:
    """Runs built from the maximizing (minimizing) lassos approach every upper (lower) bound."""
    program = analysis.program
    reached, live, net, upper, lower, up_lassos, down_lassos = reference
    problems = []
    corner = {"hi": {x: INFTY if hi is None else float(hi)
                     for x, (lo, hi) in program.initial.items()},
              "lo": {x: float(lo) for x, (lo, hi) in program.initial.items()}}
    for i, (p, x) in enumerate(net.vertices):
        for side, values, lassos in (("upper", upper, up_lassos), ("lower", lower, down_lassos)):
            u, cycle, walk = lassos[i]
            start = {k: (1e15 if v == INFTY else v) for k, v in corner[
                "hi" if side == "upper" else "lo"].items()}
            if cycle is None:
                prefix = cfg_path(program, live, program.entry, net.vertices[u][0])
                loop = []
            else:
                prefix = (positive_prefix(program, net, live, u) if side == "upper"
                          else cfg_path(program, live, program.entry, net.vertices[u][0]))
                loop = [net.edges[k][5] for k in cycle]
            if prefix is None:
                problems.append(f"{p}.{x}: no run reaches the lasso base")
                continue
            tail = [net.edges[k][5] for k in walk]
            results = []
            for turns in ((0,) if not loop else (1, 30, 300, 3000)):
                state = run_floats(program, dict(start), prefix + loop * turns + tail)
                if state is not None:
                    results.append(state[x])
            target = values[i]
            if not results:
                ok = False
            elif target == INFTY:
                ok = max(results) > 1e8 or results[-1] > results[0] + 1
            else:
                gaps = [max(0.0, (target - r) if side == "upper" else (r - target))
                        for r in results]
                ok = min(gaps) <= 1e-6 * (1 + target)
                # A holonomy with multiplier 1 at its fixed point converges like 1/turns.
                if not ok and len(gaps) == 4 and gaps[3] <= gaps[2] / 5 \
                        and gaps[3] <= 1e-2 * (1 + target):
                    ok = True
                    counts["bounds approached slowly"] += 1
            counts["bounds approached" if ok else "bounds not approached"] += 1
            if not ok and assert_all:
                problems.append(f"{p}.{x}: {side} bound {target} not approached; runs {results}")
    return problems


def doubled_approach_problems(analysis, reference, counts: Counter,
                              assert_all: bool) -> list[str]:
    """Runs built from the maximizing lassos of the two-sheet network approach every bound: on
    U the value itself, on R its reciprocal, from below.  A lasso may start on either sheet, so
    each run is tried from the upper and from the lower corner."""
    program = analysis.program
    reached, live, net, values, lassos = reference
    corners = [{x: 1e15 if hi is None else float(hi) for x, (lo, hi) in program.initial.items()},
               {x: float(lo) for x, (lo, hi) in program.initial.items()}]
    problems = []
    for v, (sheet, p, x) in enumerate(net.vertices):
        u, cycle, walk = lassos[v]
        if cycle is None:
            prefix, loop = cfg_path(program, live, program.entry, net.point(u)), []
        else:
            prefix = positive_prefix(program, net, live, u)
            loop = [net.edges[k][5] for k in cycle]
        if prefix is None:
            problems.append(f"{sheet}.{p}.{x}: no run reaches the lasso base")
            continue
        tail = [net.edges[k][5] for k in walk]
        results = []
        for turns in ((0,) if not loop else (1, 30, 300, 3000)):
            ends = [run_floats(program, dict(corner), prefix + loop * turns + tail)
                    for corner in corners]
            coordinates = [state[x] if sheet == "U" else recip(state[x])
                           for state in ends if state is not None]
            if coordinates:
                results.append(max(coordinates))
        target = values[v]
        if not results:
            ok = False
        elif target == INFTY:
            ok = max(results) > 1e8 or results[-1] > results[0] + 1
        else:
            gaps = [max(0.0, target - r) for r in results]
            ok = min(gaps) <= 1e-6 * (1 + target)
            if not ok and len(gaps) == 4 and gaps[3] <= gaps[2] / 5 \
                    and gaps[3] <= 1e-2 * (1 + target):
                ok = True
                counts["bounds approached slowly"] += 1
        counts["bounds approached" if ok else "bounds not approached"] += 1
        if not ok and assert_all:
            problems.append(f"{sheet}.{p}.{x}: bound {target} not approached; runs {results}")
    return problems


# --- One program through every check -------------------------------------------------------


def input_bits(program) -> int:
    """L: the largest bit length of a numerator or denominator in the program."""
    numbers = [F(v) for lo, hi in program.initial.values() for v in (lo, hi) if v is not None]
    for edge in program.edges:
        s = edge.statement
        if s.kind == "assign":
            numbers += list(mobius_of(s))
        elif s.kind == "assume":
            numbers += [F(s.low)] + ([F(s.high)] if s.high is not None else [])
    return max([1] + [max(abs(x.numerator).bit_length(), x.denominator.bit_length())
                      for x in numbers])


def check_program(text: str, label: str, rng: Random, counts: Counter, integer: bool = False,
                  lasso_limit: int = 8, doubled_limit: int = 5) -> None:
    program = parse_program(text)
    analysis = analyze(program, track_fields=True)
    stats = analysis.stats
    if stats.field_violations or stats.denominator_roots_inside:
        fail(f"{label}: Lemma R violated\n{text}")
    ratio = stats.largest_bits / ((len(program.points) * len(program.variables) + 1)
                                  * input_bits(program))
    if ratio > 30:
        fail(f"{label}: a number of {stats.largest_bits} bits, {ratio:.1f} n L (Lemma B)")
    counts["largest bits / nL"] = max(counts["largest bits / nL"], round(ratio, 1))
    counts["programs"] += 1
    counts["rounds > 1"] += analysis.rounds > 1
    counts["max rounds"] = max(counts["max rounds"], analysis.rounds)
    values = [v for key in analysis.upper for v in (analysis.upper[key], analysis.lower[key])]
    counts["infinite bounds"] += sum(v is ei.INF for v in values)
    counts["irrational bounds"] += sum(v is not ei.INF and v.q != 0 for v in values)
    problems = substitution_problems(analysis)
    if problems:
        fail(f"{label}: not a fixed point: {problems[:3]}\n{text}")
    snapshots = float_kleene(program, 4000)
    problems = kleene_problems(analysis, snapshots, counts)
    if problems:
        fail(f"{label}: Kleene iteration disagrees: {problems[:3]}\n{text}")
    if integer:
        problems = integer_problems(analysis, su_wagner(program))
        if problems:
            fail(f"{label}: integer saturation disagrees: {problems[:3]}\n{text}")
        counts["integer saturation agrees"] += 1
    size = len(analysis.reached) * len(program.variables)
    guard_free = all(e.statement.kind != "assume" for e in program.edges)
    if has_decreasing(program):
        if size <= doubled_limit and \
                len(analysis.live) * len(program.variables) <= 2 * doubled_limit:
            reference = doubled_rounds(program, counts)
            problems = doubled_pipeline_problems(analysis, reference)
            if problems:
                fail(f"{label}: two-sheet lasso pipeline disagrees: {problems[:3]}\n{text}")
            counts["two-sheet lasso formula agrees"] += 1
            problems = doubled_approach_problems(analysis, reference, counts, guard_free)
            if problems:
                fail(f"{label}: {problems[:3]}\n{text}")
    elif size <= lasso_limit and len(analysis.live) * len(program.variables) <= 2 * lasso_limit:
        reference = independent_rounds(program, counts)
        problems = pipeline_problems(analysis, reference)
        if problems:
            fail(f"{label}: lasso pipeline disagrees: {problems[:3]}\n{text}")
        counts["lasso formulas agree"] += 1
        problems = approach_problems(analysis, reference, counts, assert_all=guard_free)
        if problems:
            fail(f"{label}: {problems[:3]}\n{text}")
    problems = soundness_problems(analysis, rng, 24, 30, counts)
    if problems:
        fail(f"{label}: unsound: {problems[:3]}\n{text}")


# --- Examples ------------------------------------------------------------------------------

PHI = (F(1, 2), F(1, 2), F(5))
STATED = {
    "halving loop": {"head.x": ("0", "6"), "body.x": ("0", "6"), "exit.x": ("0", "6")},
    "lower guard": {"head.x": ("3", "10"), "body.x": ("4", "10"), "exit.x": ("3", "10")},
    "Mobius pair": {"head.x": ("0", PHI), "head.y": (PHI, "5"), "mid.x": ("1", PHI)},
    "nested loops": {"outer.x": ("1", "15"), "inner.y": (PHI, "20"), "step.y": (PHI, "41/21"),
                     "exit.y": ("0", "20")},
    "guard at the limit": {"head.x": ("0", "6"), "exit.x": ("6", "6")},
    "dead guard": {"head.x": ("1", "1"), "body.x": None},
    "dormant loop": {"head.x": ("0", "0"), "exit.y": ("1", "1")},
    "continued fraction": {"head.x": ("1", PHI), "mid.x": (PHI, "2")},
    "alternating limit": {"head.x": ("0", "1"), "mid.x": ("1", "2"), "exit.x": ("1", "1")},
}

# Witness runs: (start state, edge sequence as (edges, repetitions) blocks, point, variable,
# bound attained or approached).  Values are exact rationals.
WITNESSES = {
    "halving loop": [({"x": 0}, [([0], 1), ([1, 2], 60)], "head", "x", F(6))],
    "lower guard": [({"x": 10}, [([0], 1), ([1, 2], 3)], "head", "x", F(3))],
    "Mobius pair": [({"x": 0, "y": 5}, [([0], 1), ([1, 2], 40)], "head", "x", PHI),
                    ({"x": 0, "y": 5}, [([0], 1), ([1, 2], 40)], "head", "y", PHI)],
    "nested loops": [({"x": F(160, 81), "y": 0}, [([0], 1), ([1, 2, 5], 5)], "outer", "x",
                      F(15)),
                     ({"x": F(160, 81), "y": 0}, [([0], 1), ([1, 2, 5], 4), ([1, 2], 1)],
                      "inner", "y", F(20)),
                     ({"x": 1, "y": 0}, [([0, 1, 2], 1), ([3, 4], 40)], "inner", "y", PHI)],
    "continued fraction": [({"x": 1}, [([0], 1), ([1, 2], 40)], "head", "x", PHI),
                           ({"x": 1}, [([0], 1), ([1, 2], 40), ([1], 1)], "mid", "x", PHI),
                           ({"x": 1}, [([0, 1], 1)], "mid", "x", F(2))],
    "alternating limit": [({"x": 0}, [([0], 1), ([1, 2], 40)], "head", "x", F(1)),
                          ({"x": 0}, [([0], 1), ([1, 2], 40), ([1], 1)], "mid", "x", F(1)),
                          ({"x": 0}, [([0, 1], 1)], "mid", "x", F(2))],
}


def stated(value) -> tuple | None:
    if value == "inf":
        return None
    return (F(value), F(0), F(0)) if isinstance(value, str) else value


def check_stated(name: str, analysis, expected: dict) -> None:
    """Each stated interval exactly; None marks an unreachable point, "inf" an infinite end."""
    for key, interval in expected.items():
        p, x = key.split(".")
        got = analysis.interval(p, x)
        if interval is None:
            if got is not None:
                fail(f"{name}: {key} should be unreachable")
            continue
        if got is None or cmp(got[0], stated(interval[0])) or cmp(got[1], stated(interval[1])):
            fail(f"{name}: {key} is {got}, expected {interval}")


def part_examples(counts: Counter) -> None:
    for name, text in EXAMPLES.items():
        program = parse_program(text)
        analysis = analyze(program, track_fields=True)
        check_stated(name, analysis, STATED[name])
        for start, blocks, p, x, bound in WITNESSES.get(name, []):
            state = {k: F(v) for k, v in start.items()}
            point, best = program.entry, None
            for edges, times in blocks:
                for _ in range(times):
                    for k in edges:
                        edge = program.edges[k]
                        if edge.source != point:
                            fail(f"{name}: witness leaves {point} by an edge from {edge.source}")
                        state = apply_concrete(edge.statement, state)
                        if state is None:
                            fail(f"{name}: witness blocked at edge {k}")
                        point = edge.target
                        if point == p:
                            best = state[x]
            gap = abs(to_float(stated(bound) if isinstance(bound, tuple) else
                               (bound, F(0), F(0))) - float(best))
            if gap > 1e-12:
                fail(f"{name}: witness for {p}.{x} ends {gap} from the bound")
            counts["witness runs"] += 1
        check_program(text, name, Random(7), counts)
    # The comparisons printed by exact_intervals.py.
    halving = parse_program(EXAMPLES["halving loop"])
    if ei.kleene(halving, 200)[1] is not None:
        fail("Kleene iteration stabilized on the halving loop")
    if ei.widen_narrow(halving)["head"]["x"] != (0, 53):
        fail("widening and narrowing do not give [0, 53] on the halving loop")
    limit = parse_program(EXAMPLES["guard at the limit"])
    if ei.kleene(limit, 200)[0]["exit"] is not None:
        fail("Kleene iteration reached the exit of the guard at the limit")
    dead = parse_program(EXAMPLES["dead guard"])
    if projection_analysis(dead).interval("head", "x")[1] is not ei.INF:
        fail("clamps without liveness rounds should give an infinite bound on the dead guard")
    alternating = parse_program(EXAMPLES["alternating limit"])
    if ei.kleene(alternating, 200)[0]["exit"] is not None:
        fail("Kleene iteration reached the exit of the alternating limit")
    for name, head in (("continued fraction", (1, 2)), ("alternating limit", (0, 2))):
        program = parse_program(EXAMPLES[name])
        if ei.kleene(program, 200)[1] is not None:
            fail(f"Kleene iteration stabilized on the {name}")
        if ei.widen_narrow(program)["head"]["x"] != head:
            fail(f"widening and narrowing do not give {head} on the {name}")
    print(f"Examples give their stated intervals, witnesses attain or approach them, and every "
          f"check passes on them: {dict(counts)}.")


# --- Random programs -----------------------------------------------------------------------


def part_random(rng: Random, quick: bool) -> None:
    counts: Counter = Counter()
    start = time.time()
    plan = [(150, 3, 2, True, True), (60, 3, 2, False, True), (40, 5, 3, True, True)]
    if quick:
        plan = [(n // 3, *rest) for n, *rest in plan]
    for count, points, variables, guards, mobius in plan:
        for k in range(count):
            text = random_program(rng, points, variables, guards, mobius)
            check_program(text, f"random program {k}", rng, counts)
    for k in range(20 if quick else 60):
        check_program(loop_program(rng, integer=False), f"loop program {k}", rng, counts)
    print(f"Random programs pass every check ({time.time() - start:.1f} s): {dict(counts)}.")


def part_integer(rng: Random, quick: bool) -> None:
    counts: Counter = Counter()
    start = time.time()
    for k in range(40 if quick else 150):
        text = (random_program(rng, 4, 2, True, False, integer=True) if k % 2 else
                loop_program(rng, integer=True))
        check_program(text, f"integer program {k}", rng, counts, integer=True)
    print(f"Integer programs agree exactly with the integer saturation solver "
          f"({time.time() - start:.1f} s): {dict(counts)}; saturations {dict(SATURATIONS)}.")


# --- Decreasing updates --------------------------------------------------------------------

PSI = (F(-1, 2), F(1, 2), F(5))  # (sqrt 5 - 1)/2, the fixed point of y -> 1/(1 + y)
DECREASING_CASES = {
    "reciprocal loop": ("""
        var x in [0, 0]
        entry -> head: skip
        head -> head: x := 1/(1 + x)
        head -> exit: skip
    """, {"head.x": ("0", "1"), "exit.x": ("0", "1")}),
    "reciprocal loop, two steps per turn": ("""
        var x in [0, 0]
        entry -> head: skip
        head -> mid: x := 1/(1 + x)
        mid -> head: x := 1/(1 + x)
    """, {"head.x": ("0", PSI), "mid.x": (PSI, "1")}),
    "x := 1/y": ("""
        var x in [0, 0]
        var y in [0, 2]
        entry -> a: x := 1/y
        a -> b: y := (2*x + 1)/x
        b -> c: assume y <= 3
        c -> d: x := 1/y
    """, {"a.x": ("1/2", "inf"), "b.y": ("2", "4"), "c.y": ("2", "3"), "d.x": ("1/3", "1/2")}),
    "x := 1/0": ("""
        var x in [1, 1]
        var y in [0, 0]
        entry -> a: x := 1/y
        a -> b: y := (x + 1)/x
    """, {"a.x": ("inf", "inf"), "b.y": ("1", "1")}),
}


def whole_problems(analysis) -> list[str]:
    """The doubled network solved in one piece gives the bounds of the separate sheets."""
    program = analysis.program
    doubled = ei.doubled_network(program, analysis.reached, analysis.live)
    values = spn.solve(doubled.network(list(range(2 * doubled.count)))).values
    problems = []
    for (p, x), i in ei.vertex_index(program, analysis.reached).items():
        lo, hi = analysis.interval(p, x)
        if cmp(values[i], hi) or cmp(ei.reciprocal(values[doubled.count + i]), lo):
            problems.append(f"{p}.{x}: [{lo}, {hi}] against the whole network")
    return problems


def decreasing_program(rng: Random, points: int, variables: int, guards: bool) -> str:
    """A random program with at least one decreasing update."""
    while True:
        text = random_program(rng, points, variables, guards, True, decreasing=True)
        if has_decreasing(parse_program(text)):
            return text


def part_decreasing(quick: bool) -> None:
    rng = Random(20261130)
    counts: Counter = Counter()
    start = time.time()
    for name, (text, expected) in DECREASING_CASES.items():
        check_stated(name, analyze(parse_program(text)), expected)
        check_program(text, name, Random(7), counts)
    # The alternating limit: every head iterate T(T(x)) = 2(x + 1)/(x + 3) from 0 is below 1.
    x = F(0)
    for _ in range(60):
        x = 2 * (x + 1) / (x + 3)
        if x >= 1:
            fail("an iterate of the alternating limit reached 1")
    plan = [(48, 3, 2, True), (24, 3, 2, False), (15, 5, 3, True)]
    if quick:
        plan = [(n // 3, *rest) for n, *rest in plan]
    for count, points, variables, guards in plan:
        for k in range(count):
            check_program(decreasing_program(rng, points, variables, guards),
                          f"decreasing program {k}", rng, counts)
    for k in range(7 if quick else 15):
        check_program(loop_program(rng, integer=False, decreasing=True),
                      f"decreasing loop program {k}", rng, counts)
    texts = [t for t in EXAMPLES.values() if not has_decreasing(parse_program(t))]
    texts += [random_program(rng, 4, 2) for _ in range(5 if quick else 15)]
    for text in texts:
        problems = whole_problems(analyze(parse_program(text)))
        if problems:
            fail(f"solving the doubled network whole disagrees: {problems[:3]}\n{text}")
        counts["whole network agrees"] += 1
    print(f"Decreasing updates pass every check, and without them the doubled network solved "
          f"whole agrees with its two sheets ({time.time() - start:.1f} s): {dict(counts)}.")


# --- Broken variants -----------------------------------------------------------------------


def oracle_without_stabilization(net, vertex, level, stats=None) -> bool:
    """Accept as soon as the bounds after n - 1 rounds dominate the floors."""
    if stats is not None:
        stats.oracle_calls += 1
    if level is ei.INF:
        return True
    bound = [ei.INF] * len(net.vertices)
    bound[vertex] = level
    for _ in range(len(net.vertices) - 1):
        new = list(bound)
        for e in net.edges:
            candidate = e.residual(bound[e.target])
            if spn.compare_extended(candidate, new[e.source]) < 0:
                new[e.source] = candidate
        bound = new
    return all(x is not spn.NEG and ei.compare(ei.Surd(f), x) <= 0
               for f, x in zip(net.floors, bound))


def without_reduction(net):
    return net, list(range(len(net.vertices)))


def reciprocal_edge_without_cap(source, target, mapping, low, name):
    return original_reciprocal_edge(source, target, mapping, F(0), name)


original_reciprocal_edge = ei.reciprocal_edge


def no_crossed_edges(upper, lower, upper_target, lower_target, mapping, name):
    return []


def detected(text: str, integer: bool, variant) -> bool:
    program = parse_program(text)
    try:
        analysis = variant(program)
    except (RuntimeError, ZeroDivisionError, KeyError, ValueError):
        return True
    if substitution_problems(analysis):
        return True
    if kleene_problems(analysis, float_kleene(program, 2000), None):
        return True
    return integer and bool(integer_problems(analysis, su_wagner(program)))


def patched(module, name, replacement, function):
    def run(program):
        saved = getattr(module, name)
        setattr(module, name, replacement)
        try:
            return function(program)
        finally:
            setattr(module, name, saved)
    return run


def part_mutations(rng: Random, quick: bool) -> None:
    variants = {
        "M1, no positivity reduction": patched(spn, "reduce_positive", without_reduction,
                                               analyze),
        "M2, oracle without the stabilization test": patched(spn, "oracle",
                                                             oracle_without_stabilization,
                                                             analyze),
        "M3, reciprocal sheet ignoring lower-guard clamps": patched(
            ei, "reciprocal_edge", reciprocal_edge_without_cap, analyze),
        "M4, clamps without liveness rounds": projection_analysis,
        "M5, decreasing updates without crossed edges": patched(ei, "crossed_edges",
                                                                no_crossed_edges, analyze),
    }
    texts = [(t, False) for t in EXAMPLES.values()]
    for _ in range(40 if quick else 120):
        texts.append((random_program(rng, 3, 2, True, True), False))
    for _ in range(15 if quick else 40):
        texts.append((random_program(rng, 4, 2, True, False, integer=True), True))
    crossed = [(decreasing_program(rng, 3, 2, True), False) for _ in range(10 if quick else 24)]
    texts += crossed
    report = []
    for label, variant in variants.items():
        # M5 changes nothing without a decreasing update, so it runs on those programs alone.
        chosen = crossed if label.startswith("M5") else texts
        caught = sum(detected(text, integer, variant) for text, integer in chosen)
        if caught == 0:
            fail(f"{label} went undetected")
        report.append(f"{label}: caught on {caught}/{len(chosen)} programs")
    # The correct analysis is never flagged by the same detector.
    if any(detected(text, integer, analyze) for text, integer in texts[:30] + crossed[:10]):
        fail("the detector flags the correct analysis")
    print(". ".join(report) + ".")


# --- Where the method stops ----------------------------------------------------------------


def residual_relaxation(maps, floors, vertex, level, rounds):
    """Backward relaxation for affine maps max(0, a y + b) on edges (s, t, a, b): the T4 oracle.
    Returns the bounds after each round."""
    bound = [INFTY] * len(floors)
    bound[vertex] = level
    history = [list(bound)]
    for _ in range(rounds):
        new = list(bound)
        for s, t, a, b in maps:
            if bound[t] != INFTY:
                new[s] = min(new[s], (bound[t] - b) / a)
        bound = new
        history.append(list(bound))
    return history


def part_limits() -> None:
    rejected = {
        "negative shift (N1)": "var x in [1/2, 1/2]\na -> a: x := 2*x - 1",
        "negative slope": "var x in [1/3, 1/3]\na -> a: x := 1 - 2*x",
        "sum of two variables (P11, N3)": "var x in [0, 1]\nvar y in [0, 1]\na -> b: x := x + y",
        "guard between two variables": "var x in [0, 1]\nvar y in [0, 1]\na -> b: assume x <= y",
    }
    rejected["increasing update undefined at 0"] = "var x in [0, 1]\na -> b: x := (2*x)/(x)"
    for label, text in rejected.items():
        try:
            parse_program(text)
        except ProgramError:
            continue
        fail(f"the parser accepted a program with a {label}")
    for update in ("1/x", "(x + 1)/x", "2/(1 + x)", "(x + 2)/(3*x + 1)"):
        statement = parse_program(f"var x in [0, 1]\na -> b: x := {update}").edges[0].statement
        if not is_decreasing(statement):
            fail(f"the parser did not read x := {update} as a decreasing update")
    # N1 as a program: x = 1/2; while (*) { x := 2x - 1; assume x >= 0 }.  The reachable values
    # are 1/2 and 0, the upper network is x >= max(1/2, max(0, 2x - 1)) with least fixed point
    # 1/2, and the oracle at level 2 does not stabilize within n = 1 round.
    history = residual_relaxation([(0, 0, F(2), F(-1))], [F(1, 2)], 0, F(2), 3)
    if not (history[1][0] == F(3, 2) and history[1] != history[0]):
        fail("N1 replay")
    # The negative-slope loop x := 1 - 2x from [1/3, 1/3]: the interval least fixed point is
    # [1/3, 1/3].  Upper bounds U and negated lower bounds N = -Lo form one max-coupled system
    # U >= 2N + 1, N >= 2U - 1 whose holonomy 4U - 1 has the down-set {U <= 1/3} of pre-fixed
    # points; the oracle "U <= 1" relaxes 1, 1/2, 3/8, ... and never stabilizes, although
    # U* = 1/3.  Shifting N by 1/3 to a nonnegative variable gives U >= 2N' + 1/3, N' >= 2U - 2/3:
    # a negative shift on a closed walk of slope 4, as in N1.
    history = residual_relaxation([(1, 0, F(2), F(1)), (0, 1, F(2), F(-1))],
                                  [F(1, 3), F(-1, 3)], 0, F(1), 8)
    uppers = [h[0] for h in history]
    if not (all(x != y for x, y in zip(history, history[1:])) and uppers[-1] > F(1, 3)
            and all(x >= y for x, y in zip(uppers, uppers[1:]))):
        fail("negative-slope replay")
    uppers = sorted(set(uppers), reverse=True)
    interval = (F(1, 3), F(1, 3))
    image = (1 - 2 * interval[1], 1 - 2 * interval[0])
    if image != interval:
        fail("negative-slope fixed point")
    # P11 as N3: under the ceiling x <= 1, the two lax sections (1, 0, 1) and (0, 1, 1) of
    # x >= y + z have no common upper bound below the ceiling.
    if max(1, 0) + max(0, 1) <= 1:
        fail("N3 replay")
    print("Limits: the parser accepts decreasing updates with nonnegative coefficients and rejects "
          "negative shifts, negative slopes, sums, two-variable guards and increasing updates "
          "undefined at 0; the N1 and negative-slope oracles fail to stabilize (upper bounds "
          f"{', '.join(str(x) for x in uppers[:4])}, ...); N3 has no greatest lax section.")


def main() -> None:
    quick = "--quick" in sys.argv[1:]
    rng = Random(20261128)
    start = time.time()
    part_examples(Counter())
    part_random(rng, quick)
    part_integer(rng, quick)
    part_decreasing(quick)
    part_mutations(rng, quick)
    part_limits()
    print(f"All checks passed ({time.time() - start:.1f} s).")


if __name__ == "__main__":
    main()
