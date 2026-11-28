#!/usr/bin/env python3
"""Independent check of mobius_fixed_levels.py on small random networks.

The checker works in the original bounded coordinates [0, M_v], where every value is finite,
and never uses the normal form or the generator theorem. It enumerates every policy (a floor
or one incoming edge per vertex), every fixed point of every non-identity policy cycle, and,
for an identity cycle, the exact set of base values p at which the policy's vector is a fixed
point of the full operator. That set is decided exactly from the roots of the constraints'
quadratics, so continua are detected rather than sampled. Exits non-zero on any mismatch.
"""

from __future__ import annotations

import itertools
import random
import sys
import time
from collections import Counter
from dataclasses import dataclass
from decimal import Decimal, localcontext
from fractions import Fraction
from math import isqrt
from typing import Any

import max_coupled_networks as mcn
import mobius_fixed_levels as mfl

F = Fraction


# ---------------------------------------------------------------- quadratic surds, own copy

def is_square(value: F) -> F | None:
    if value < 0:
        return None
    top, bottom = isqrt(value.numerator), isqrt(value.denominator)
    return F(top, bottom) if top * top == value.numerator and bottom * bottom == value.denominator \
        else None


@dataclass(frozen=True)
class Q:
    """p + q*sqrt(r), r >= 0 not a rational square when q != 0."""

    p: F
    q: F = F(0)
    r: F = F(0)

    @staticmethod
    def of(p: F, q: F = F(0), r: F = F(0)) -> Q:
        if q == 0 or r == 0:
            return Q(F(p))
        root = is_square(r)
        return Q(p + q * root) if root is not None else Q(F(p), F(q), F(r))

    def approx(self, digits: int) -> Decimal:
        with localcontext() as context:
            context.prec = digits
            value = Decimal(self.p.numerator) / Decimal(self.p.denominator)
            if self.q:
                value += (Decimal(self.q.numerator) / Decimal(self.q.denominator)
                          * (Decimal(self.r.numerator) / Decimal(self.r.denominator)).sqrt())
            return value


def sign(value: F) -> int:
    return (value > 0) - (value < 0)


def sign1(u: F, s: F, d: F) -> int:
    """Sign of u + s sqrt(d)."""
    if s == 0 or d == 0:
        return sign(u)
    if u == 0 or sign(u) == sign(s):
        return sign(s) if u == 0 else sign(u)
    return sign(u) * sign(u * u - s * s * d)


def sign2(u: F, s: F, d: F, t: F, e: F) -> int:
    """Sign of u + s sqrt(d) + t sqrt(e)."""
    if t == 0 or e == 0:
        return sign1(u, s, d)
    if s == 0 or d == 0:
        return sign1(u, t, e)
    if d == e:
        return sign1(u, s + t, d)
    left, right = sign1(u, s, d), sign(t)
    if left == 0:
        return right
    if left == right:
        return left
    # |u + s sqrt d| versus |t| sqrt e.
    bigger = sign1(u * u + s * s * d - t * t * e, 2 * u * s, d)
    return left if bigger > 0 else right if bigger < 0 else 0


def cmp(x: Q, y: Q) -> int:
    return sign2(x.p - y.p, x.q, x.r, -y.q, y.r)


def apply(m: tuple[F, F, F, F], x: Q) -> Q:
    a, b, c, d = m
    tp, tq = a * x.p + b, a * x.q
    bp, bq = c * x.p + d, c * x.q
    if bq == 0:
        return Q.of(tp / bp, tq / bp, x.r)
    norm = bp * bp - bq * bq * x.r
    return Q.of((tp * bp - tq * bq * x.r) / norm, (tq * bp - tp * bq) / norm, x.r)


def compose(later: tuple[F, F, F, F], earlier: tuple[F, F, F, F]) -> tuple[F, F, F, F]:
    a, b, c, d = later
    e, f, g, h = earlier
    return (a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h)


def between(low: Q, high: Q) -> F:
    digits = 40
    while True:
        with localcontext() as context:
            context.prec = digits + 10
            middle = F(str((low.approx(digits) + high.approx(digits)) / 2))
        if cmp(low, Q(middle)) < 0 and cmp(Q(middle), high) < 0:
            return middle
        digits *= 2


# ---------------------------------------------------------------- enumeration of fixed points

@dataclass
class Instance:
    n: int
    tops: list[F]
    floors: list[F]
    edges: list[tuple[int, int, tuple[F, F, F, F]]]  # constant maps are (0, k, 0, 1)

    def request(self) -> dict[str, Any]:
        names = [f"v{i}" for i in range(self.n)]
        return {"vertices": names,
                "intervals": {names[i]: [0, str(self.tops[i])] for i in range(self.n)},
                "floors": {names[i]: str(self.floors[i]) for i in range(self.n)},
                "edges": [{"source": names[s], "target": names[t], "map": [str(x) for x in m]}
                          for s, t, m in self.edges]}

    def bellman_ok(self, y: list[Q]) -> bool:
        for v in range(self.n):
            best = Q(self.floors[v])
            for s, t, m in self.edges:
                if t == v:
                    value = apply(m, y[s])
                    if cmp(value, best) > 0:
                        best = value
            if cmp(best, y[v]) != 0:
                return False
        return True


class Skip(Exception):
    pass


Expr = tuple[str, Any]  # ("c", Q) constant or ("f", matrix) function of the parameter p.


def image_expr(m: tuple[F, F, F, F], expr: Expr) -> Expr:
    if m[0] == 0 and m[2] == 0:
        return ("c", Q(m[1] / m[3]))
    return ("c", apply(m, expr[1])) if expr[0] == "c" else ("f", compose(m, expr[1]))


def evaluate(expr: Expr, p: Q) -> Q:
    return expr[1] if expr[0] == "c" else apply(expr[1], p)


def roots(lhs: Expr, rhs: Expr) -> list[Q]:
    """Real p with lhs(p) = rhs(p), where denominators are positive."""
    if lhs[0] == "c" and rhs[0] == "c":
        return []
    if lhs[0] == "c":
        lhs, rhs = rhs, lhs
    a, b, c, d = lhs[1]
    if rhs[0] == "c":
        s = rhs[1]
        # (a p + b) = s (c p + d)  =>  p (a - s c) = s d - b.
        num_p, num_q = s.p * d - b, s.q * d
        den_p, den_q = a - s.p * c, -s.q * c
        if den_p == 0 and (den_q == 0 or s.r == 0):
            return []
        if den_q == 0 or s.r == 0:
            return [Q.of(num_p / den_p, num_q / den_p, s.r)]
        norm = den_p * den_p - den_q * den_q * s.r
        return [Q.of((num_p * den_p - num_q * den_q * s.r) / norm,
                     (num_q * den_p - num_p * den_q) / norm, s.r)]
    e, f, g, h = rhs[1]
    # (a p + b)(g p + h) - (e p + f)(c p + d) = A p^2 + B p + C.
    A, B, C = a * g - e * c, a * h + b * g - e * d - f * c, b * h - f * d
    if A == 0:
        return [] if B == 0 else [Q(-C / B)]
    disc = B * B - 4 * A * C
    if disc < 0:
        return []
    return [Q.of(-B / (2 * A), sgn / (2 * A), disc) for sgn in (-1, 1)]


@dataclass
class Census:
    points: list[list[Q]]
    continuum: bool
    lowest: dict[int, Q]  # parameter vertex -> infimum of the open intervals found
    identity_cycles: set[frozenset[int]]


def enumerate_fixed_points(inst: Instance, parameter_vertex: int | None) -> Census:
    incoming = [[i for i, (_, t, _) in enumerate(inst.edges) if t == v] for v in range(inst.n)]
    census = Census([], False, {}, set())

    def add(point: list[Q]) -> None:
        for known in census.points:
            if all(cmp(x, y) == 0 for x, y in zip(known, point)):
                return
        census.points.append(point)

    for policy in itertools.product(*[[None] + incoming[v] for v in range(inst.n)]):
        pred = [None if e is None else inst.edges[e][0] for e in policy]
        # Cycles of the functional graph.
        cycles, seen = [], [0] * inst.n
        for start in range(inst.n):
            path, v = [], start
            while v is not None and seen[v] == 0:
                seen[v] = 1
                path.append(v)
                v = pred[v]
            if v is not None and seen[v] == 1:
                cycles.append(path[path.index(v):])
            for w in path:
                seen[w] = 2
        options = []
        identity_cycle = None
        for cycle in cycles:
            # cycle lists v, pred(v), ...; the chronological order is reversed.
            order = list(reversed(cycle))
            maps = [inst.edges[policy[w]][2] for w in order]
            if any(m[0] == 0 and m[2] == 0 for m in maps):
                k = next(i for i, m in enumerate(maps) if m[0] == 0 and m[2] == 0)
                options.append([(order[k], Q(maps[k][1] / maps[k][3]))])
                continue
            holonomy = (F(1), F(0), F(0), F(1))
            for m in maps:
                holonomy = compose(m, holonomy)
            a, b, c, d = holonomy
            base = order[-1]  # holonomy maps the value at base around to base.
            top = inst.tops[base]
            if b == 0 and c == 0 and a == d:
                if identity_cycle is not None:
                    raise Skip
                identity_cycle = cycle
                census.identity_cycles.add(frozenset(policy[w] for w in cycle))
                continue
            values = []
            if c == 0:
                if a != d:
                    values = [Q(b / (d - a))]
            else:
                disc = (d - a) ** 2 + 4 * b * c
                if disc >= 0:
                    values = [Q.of((a - d) / (2 * c), sgn / (2 * c), disc) for sgn in (-1, 1)]
            values = [x for x in values if cmp(x, Q(F(0))) >= 0 and cmp(x, Q(top)) <= 0]
            options.append([(base, x) for x in values])
        if len(census.identity_cycles) > 1:
            raise Skip
        param = None
        if identity_cycle is not None:
            param = (parameter_vertex if parameter_vertex in identity_cycle
                     else min(identity_cycle))
        for combo in itertools.product(*options):
            expr: list[Expr | None] = [None] * inst.n
            for base, value in combo:
                expr[base] = ("c", value)
            if param is not None:
                expr[param] = ("f", (F(1), F(0), F(0), F(1)))
            for v in range(inst.n):
                if pred[v] is None:
                    expr[v] = ("c", Q(inst.floors[v]))
            changed = True
            while changed:
                changed = False
                for v in range(inst.n):
                    if expr[v] is None and expr[pred[v]] is not None:  # type: ignore[index]
                        expr[v] = image_expr(inst.edges[policy[v]][2],
                                             expr[pred[v]])  # type: ignore[index]
                        changed = True
            constraints = []
            for v in range(inst.n):
                constraints.append((("c", Q(inst.floors[v])), expr[v]))
                for i in incoming[v]:
                    s, _, m = inst.edges[i]
                    constraints.append((image_expr(m, expr[s]), expr[v]))  # type: ignore[arg-type]

            def holds(p: Q) -> bool:
                return all(cmp(evaluate(l, p), evaluate(r, p)) <= 0 for l, r in constraints)

            if param is None:
                if holds(Q(F(0))):
                    add([evaluate(e, Q(F(0))) for e in expr])  # type: ignore[arg-type]
                continue
            top = Q(inst.tops[param])
            critical = [Q(F(0)), top]
            for l, r in constraints:
                for root in roots(l, r):
                    if cmp(root, Q(F(0))) > 0 and cmp(root, top) < 0:
                        critical.append(root)
            critical.sort(key=lambda x: x.approx(60))
            unique: list[Q] = []
            for x in critical:
                if not unique or cmp(unique[-1], x) != 0:
                    unique.append(x)
            for x in unique:
                if holds(x):
                    add([evaluate(e, x) for e in expr])  # type: ignore[arg-type]
            for low, high in zip(unique, unique[1:]):
                if holds(Q(between(low, high))):
                    census.continuum = True
                    best = census.lowest.get(param)
                    if best is None or cmp(low, best) < 0:
                        census.lowest[param] = low
    return census


# ---------------------------------------------------------------- random instances

def random_map(rng: random.Random, top_s: F, top_t: F, fix: float) -> tuple[F, F, F, F]:
    if rng.random() < 0.08:
        return (F(0), rng.choice([F(0), F(1, 2), F(1)]) * top_t, F(0), F(1))
    u = F(0) if rng.random() < fix else rng.choice([F(1, 5), F(1, 3), F(1, 2)])
    w = F(1) if rng.random() < fix else u + (1 - u) * rng.choice([F(1, 3), F(1, 2), F(3, 4)])
    m = u + (w - u) * rng.choice([F(1, 5), F(1, 3), F(1, 2), F(2, 3), F(4, 5)])
    c = (2 * m - u - w) / (w - m)
    a = w * c + w - u
    # R(x) = (a x + u)/(c x + 1) on [0, 1]; T(x) = top_t R(x / top_s).
    return (top_t * a / top_s, top_t * u, c / top_s, F(1))


def random_instance(rng: random.Random, plant: bool, rich: bool) -> Instance:
    n = rng.randint(1, 5)
    tops = [rng.choice([F(1), F(1), F(2), F(3)]) for _ in range(n)]
    fix = 0.85 if rich else 0.6
    floors = [F(0) if rng.random() < (0.8 if rich else 0.5) else
              rng.choice([F(1, 4), F(1, 2), F(1)]) * tops[v]
              for v in range(n)]
    edges = []
    for _ in range(rng.randint(1, min(8, 2 * n + 1))):
        s, t = rng.randrange(n), rng.randrange(n)
        edges.append((s, t, random_map(rng, tops[s], tops[t], fix)))
    if plant:
        s, t = rng.randrange(n), rng.randrange(n)
        ratio = rng.choice([F(1), F(2), F(1, 3)])
        # Odds-linear updates p -> L p/((L - 1) p + 1), scaled to the intervals.
        def bayes(L: F, ts: F, tt: F) -> tuple[F, F, F, F]:
            return (tt * L / ts, F(0), (L - 1) / ts, F(1))
        edges.append((s, t, bayes(ratio, tops[s], tops[t])))
        if s != t:
            edges.append((t, s, bayes(1 / ratio, tops[t], tops[s])))
        elif ratio != 1:
            edges[-1] = (s, s, bayes(F(1), tops[s], tops[s]))
    return Instance(n, tops, floors, edges)


def to_q(value: Any) -> Q:
    assert isinstance(value, mcn.Surd), value
    return Q.of(value.p, value.q, value.r)


def base_value(frame: mfl.Frame, x: Q) -> mcn.Number:
    if cmp(x, Q(frame.hi)) == 0:
        return mcn.INF
    y = mfl.image(mfl.adjugate(frame.matrix), mcn.Surd.make(x.p, x.q, x.r))
    assert not isinstance(y, str)
    return y


def to_base(structure: mfl.Structure, point: list[Q]) -> list[mcn.Number]:
    return [base_value(frame, x) for frame, x in zip(structure.network.frames, point)]


def original(structure: mfl.Structure, values: list[mcn.Number]) -> list[Q]:
    return [to_q(frame.from_base(v)) for frame, v in zip(structure.network.frames, values)]


def same(first: list[Q], second: list[Q]) -> bool:
    return all(cmp(x, y) == 0 for x, y in zip(first, second))


def check(inst: Instance) -> str:
    structure = mfl.analyze(mfl.Network.from_json(inst.request()))
    parameter = structure.rays[0].base if structure.rays else None
    census = enumerate_fixed_points(inst, parameter)
    tag = repr(inst)
    if structure.finite == census.continuum:
        raise AssertionError(f"status mismatch: solver finite={structure.finite}, "
                             f"checker continuum={census.continuum}: {tag}")
    solver_points = [original(structure, structure.point_of(d)) for d in structure.downsets()]
    for point in solver_points:
        if not inst.bellman_ok(point):
            raise AssertionError(f"solver point is not a fixed point: {tag}")
    if structure.finite:
        if len(solver_points) != len(census.points) or not all(
                any(same(p, q) for q in census.points) for p in solver_points):
            raise AssertionError(f"fixed-point sets differ: solver {len(solver_points)}, "
                                 f"checker {len(census.points)}: {tag}")
    else:
        live = [ray for ray in structure.rays if ray.start is not mcn.INF]
        if len(live) != 1 or len(census.lowest) != 1:
            raise AssertionError(f"ray count mismatch: {tag}")
        ray = live[0]
        start = to_q(structure.network.frames[ray.base].from_base(ray.start))
        if ray.base not in census.lowest or cmp(census.lowest[ray.base], start) != 0:
            raise AssertionError(f"ray start mismatch: solver {start}, checker "
                                 f"{census.lowest}: {tag}")
        top = inst.tops[ray.base]
        for p in (start, Q(between(start, Q(top))), Q(top)):
            frame = structure.network.frames[ray.base]
            point = original(structure, structure.raised(ray.base, base_value(frame, p)))
            if not inst.bellman_ok(point) or cmp(point[ray.base], p) != 0:
                raise AssertionError(f"ray point at {p} fails: {tag}")
    for point in census.points:
        rebuilt = original(structure, structure.represent(to_base(structure, point)))
        if not same(rebuilt, point):
            raise AssertionError(f"fixed point not generated by the claimed generators: {tag}")
    if not structure.finite:
        return "continuum"
    return f"finite {len(census.points)}"


def check_against_least_solver(rng: random.Random) -> str:
    """On [0, oo] networks, agree with max_coupled_networks on x* and on uniqueness."""
    n = rng.randint(1, 4)
    edges, request_edges = [], []
    for index in range(rng.randint(1, 2 * n + 1)):
        while True:
            a, b, c = (rng.choice([0, 0, 1, 2, 3]) for _ in range(3))
            d = rng.choice([1, 2])
            if a * d >= b * c:
                break
        s, t = rng.randrange(n), rng.randrange(n)
        request_edges.append({"source": f"v{s}", "target": f"v{t}", "map": [a, b, c, d],
                              "id": str(index)})
    request = {"vertices": [f"v{i}" for i in range(n)], "edges": request_edges,
               "floors": {f"v{i}": rng.choice([0, 0, 1, 2]) for i in range(n)}}
    structure = mfl.analyze(mfl.Network.from_json(request))
    network = mcn.Network.from_json(request)
    solution = mcn.solve(network)
    if not all(mcn.compare(x, y) == 0 for x, y in zip(solution.values, structure.least.values)):
        raise AssertionError(f"least fixed points differ: {request}")
    verdict = mcn.decide_uniqueness(network, solution).status
    if not structure.finite:
        return "continuum"
    finite = [p for p in (structure.point_of(d) for d in structure.downsets())
              if all(v is not mcn.INF for v in p)]
    expected = {0: "no finite fixed point", 1: "unique"}.get(len(finite), "not unique")
    if verdict != expected:
        raise AssertionError(f"uniqueness verdict {verdict} but {len(finite)} finite fixed "
                             f"points: {request}")
    return expected


def targeted() -> None:
    def bayes(L: F) -> tuple[F, F, F, F]:
        return (L, F(0), L - 1, F(1))
    cases = [
        # x/(2-x) on [0, 1]: fixed points 0 and 1.
        Instance(1, [F(1)], [F(0)], [(0, 0, (F(1, 2), F(0), F(-1, 2), F(1)))]),
        # A convex and a concave loop sharing a vertex, with a floor.
        Instance(1, [F(1)], [F(1, 4)], [(0, 0, (F(1, 2), F(0), F(-1, 2), F(1))),
                                        (0, 0, bayes(F(2)))]),
        # Identity loop with a floor: a continuum from the floor.
        Instance(1, [F(1)], [F(1, 3)], [(0, 0, bayes(F(1)))]),
        # Identity loop and a growth loop: only 0 and 1.
        Instance(1, [F(1)], [F(0)], [(0, 0, bayes(F(1))), (0, 0, bayes(F(2)))]),
        # Lossless two-cycle feeding a saturating vertex.
        Instance(3, [F(1), F(2), F(1)], [F(1, 5), F(0), F(0)],
                 [(0, 1, (F(4), F(0), F(1), F(1))), (1, 0, (F(1, 4), F(0), F(-1, 4), F(1))),
                  (1, 2, (F(1, 4), F(1, 2), F(0), F(1)))]),
    ]
    for case in cases:
        check(case)


def main() -> None:
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    rng = random.Random(20261128)
    started = time.time()
    targeted()
    outcomes: Counter[str] = Counter()
    skipped = 0
    total = 3000
    for trial in range(total):
        inst = random_instance(rng, plant=trial % 3 == 2, rich=trial % 2 == 1)
        try:
            outcome = check(inst)
        except Skip:
            skipped += 1
            continue
        if outcome != "continuum":
            count = int(outcome.split()[1])
            outcome = "6+" if count >= 6 else str(count)
        outcomes[outcome] += 1
    cross: Counter[str] = Counter(check_against_least_solver(rng) for _ in range(1000))
    elapsed = time.time() - started
    print(f"Verified {total - skipped} bounded-interval networks ({skipped} skipped with two "
          f"identity cycles) in {elapsed:.1f}s.")
    print("Fixed points per network: " + ", ".join(
        f"{key}: {outcomes[key]}" for key in sorted(outcomes)))
    print("Agreement with max_coupled_networks on [0, oo] networks: " + ", ".join(
        f"{key}: {value}" for key, value in sorted(cross.items())))


if __name__ == "__main__":
    try:
        main()
    except AssertionError as error:
        print(f"MISMATCH: {error}")
        sys.exit(1)
