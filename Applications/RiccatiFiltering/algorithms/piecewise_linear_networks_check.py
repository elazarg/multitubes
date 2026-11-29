#!/usr/bin/env python3
"""Check piecewise_linear_networks.py against ground truths that share none of its logic.

Concave piecewise-linear networks (Theorem PL) are compared exactly with three ground truths:
GT1, the minimum over choices of one input piece per edge of the least fixed point of the
resulting affine network, each found by the policy iteration of max_coupled_networks.py; GT2,
the threshold lasso formula evaluated by brute force over simple walks and simple cycles, with
holonomies kept as minima of input lines; GT3, exact substitution into the Bellman operator
with an independent evaluator.  The checks also assert that every number is rational, the bit
bounds (4L + 2)n + 4L + 1 for critical values and x* and (6L + 3)n + 4L + 2 for every number,
and the comparison bound, test the decision oracle at, below and above every value, and
require five broken variants (M1-M5) to be caught.  Closure of the family under composition
is checked with additive piece counts.

Minima of Mobius maps are compared with GT1 and concave piecewise-Mobius maps with GT2, with
Lemma R asserted inside every oracle call; two more broken variants must be caught.  The
structural line is checked by brute force over Min strategies (L1, L1'), join preservation
(L2), the mean-payoff encodings (L3) and binarization (L4).  The family table's degree-2 and
monomial examples are replayed.  Any mismatch exits with status 1.

usage: python3 piecewise_linear_networks_check.py [--quick] [--scaling]
"""

from __future__ import annotations

import itertools
import math
import random
import sys
import time
from collections import Counter
from dataclasses import fields
from fractions import Fraction as F

import max_coupled_networks as policy
import mean_payoff_encoding as mpe
import min_max_networks as mmn
from max_coupled_networks import INF, ZERO, Mobius, Surd, compare
from piecewise_linear_networks import (EXAMPLES, FamilyStats, MinMobiusEdge, PiecewiseLinearEdge,
                                       PiecewiseMobiusEdge, comparison_bound, compose_lines,
                                       input_bits, mobius_slope, mobius_value,
                                       network_from_json, reduce_positive, run_request, solve,
                                       solve_single_source)
from strongly_polynomial_networks import NEG, Edge, Network, compare_extended, oracle, roots
from strongly_polynomial_networks_check import (close, float_value, near, random_map,
                                                simple_cycles_through, simple_walks_to)


def fail(message: str) -> None:
    print(f"FAILED: {message}"[:3000])
    sys.exit(1)


def bits(x: F) -> int:
    return max(abs(x.numerator).bit_length(), x.denominator.bit_length())


def rational(value):
    """A solver value as a Fraction or INF; it must be rational."""
    if value is INF:
        return INF
    if value.q != 0:
        fail(f"irrational value {value} in a piecewise-linear network")
    return value.p


def le(x, y) -> bool:
    return y is INF or (x is not INF and x <= y)


def bigger(x, y):
    return y if le(x, y) else x


def smaller(x, y):
    return x if le(x, y) else y


def recast(edge, cls):
    """The same edge as an instance of a broken subclass."""
    return cls(**{f.name: getattr(edge, f.name) for f in fields(edge)})


# --- Random piecewise-linear networks ------------------------------------------------------


def rq(rng, lo, hi, den=4) -> F:
    return F(rng.randint(lo, hi), rng.randint(1, den))


def random_lines(rng) -> list[tuple[F, F]]:
    kind = rng.choice(["affine", "affine", "capped", "capped", "concave2", "concave3",
                       "concave3", "linear", "const", "zero", "storage", "steep"])
    if kind == "affine":
        return [(rq(rng, 0, 6), rq(rng, 0, 4))]
    if kind == "capped":
        return [(rq(rng, 1, 8), rq(rng, 0, 4)), (F(0), rq(rng, 0, 12))]
    if kind == "concave2":
        return [(rq(rng, 0, 8), rq(rng, 0, 3)), (rq(rng, 0, 4), rq(rng, 0, 8))]
    if kind == "concave3":
        return [(rq(rng, 0, 8), rq(rng, 0, 6)) for _ in range(3)]
    if kind == "linear":
        return [(rq(rng, 1, 6), F(0))]
    if kind == "const":
        return [(F(0), rq(rng, 0, 5))]
    if kind == "zero":
        return [(rq(rng, 1, 4), rq(rng, 0, 3)), (F(0), F(0))]
    if kind == "storage":  # Pass y + inflow, leak above a level, spill at a capacity.
        return [(F(1), rq(rng, 0, 3)), (rq(rng, 0, 2, 3), rq(rng, 1, 6)), (F(0), rq(rng, 2, 15))]
    return [(rq(rng, 4, 12), F(0)), (rq(rng, 0, 3, 8), rq(rng, 1, 8))]  # Steep, saturating.


def pl_network(n: int, arcs, floors) -> Network:
    edges = [PiecewiseLinearEdge.make(u, w, lines, str(i)) for i, (u, w, lines) in enumerate(arcs)]
    return Network([str(v) for v in range(n)], edges, list(floors))


def random_pl_network(rng, largest: int) -> Network:
    n = rng.randint(1, largest)
    arcs = [(rng.randrange(n), rng.randrange(n), random_lines(rng))
            for _ in range(rng.randint(0, min(2 * n + 2, 3 * n)))]
    floors = [F(0) if rng.random() < 0.5 else rq(rng, 1, 6, 3) for _ in range(n)]
    return pl_network(n, arcs, floors)


# --- Ground truths for piecewise-linear networks -------------------------------------------


def evaluate_lines(lines, y):
    if y is INF:
        caps = [b for a, b in lines if a == 0]
        return min(caps) if caps else INF
    return min(a * y + b for a, b in lines)


def bellman_raw(net: Network, x) -> list:
    """GT3: the Bellman operator evaluated on the input lines, not the solver's envelopes."""
    out = []
    for w in range(len(net.vertices)):
        best = net.floors[w]
        for e in net.edges:
            if e.target == w:
                best = bigger(best, evaluate_lines(e.raw, x[e.source]))
        out.append(best)
    return out


def gt1_piece_choices(net: Network, cap: int = 600):
    """GT1: B <= B_tau for every choice tau of one input piece per edge, with equality at x*
    for the pieces attaining the minimum there, so x* = min over tau of lfp(B_tau)."""
    choices = [e.raw for e in net.edges]
    if math.prod(len(c) for c in choices) > cap:
        return None
    best = None
    for tau in itertools.product(*choices):
        edges = [policy.Edge(e.source, e.target, Mobius.make(a, b, 0, 1), e.name)
                 for e, (a, b) in zip(net.edges, tau)]
        values = policy.solve(policy.Network(net.vertices, edges, net.floors)).values
        values = [rational(v) for v in values]
        best = values if best is None else [smaller(x, y) for x, y in zip(values, best)]
    return best


def positive_by_iteration(net: Network) -> list[bool]:
    positive = [f > 0 for f in net.floors]
    changed = True
    while changed:
        changed = False
        for e in net.edges:
            at_zero = min(b for _, b in e.raw) > 0
            on_positives = all(a > 0 or b > 0 for a, b in e.raw)
            if not positive[e.target] and (at_zero or (positive[e.source] and on_positives)):
                positive[e.target] = changed = True
    return positive


def threshold_of_lines(lines):
    """pi(h) = inf{t > 0 : min_i (A_i t + B_i) <= t} = min over the lines of their thresholds."""
    best = INF
    for a, b in lines:
        p = b / (1 - a) if a < 1 else F(0) if (a == 1 and b == 0) else INF
        best = smaller(p, best)
    return best


def gt2_lasso(net: Network) -> list:
    """GT2: x*_v = max over simple walks W: u -> v of T_W(s_u), where s_u joins the floor with
    the thresholds of the simple cycles through u when x*_u > 0."""
    n, edges = len(net.vertices), net.edges
    positive = positive_by_iteration(net)
    seeds = []
    for u in range(n):
        seed = net.floors[u]
        if positive[u]:
            for cycle in simple_cycles_through(n, edges, u):
                lines = [(F(1), F(0))]
                for i in cycle:
                    lines = compose_lines(edges[i].raw, lines)
                seed = bigger(seed, threshold_of_lines(lines))
        seeds.append(seed)
    values = []
    for v in range(n):
        best = F(0)
        for u, walk in simple_walks_to(n, edges, v):
            y = seeds[u]
            for i in walk:
                y = evaluate_lines(edges[i].raw, y)
            best = bigger(best, y)
        values.append(best)
    return values


def check_pl_network(net: Network, label: str, rng, counts: Counter) -> None:
    stats = FamilyStats(track_fields=True)
    x = [rational(v) for v in solve(net, stats).values]
    if bellman_raw(net, x) != x:
        fail(f"{label}: B(x*) != x* for {x}")
    g1 = gt1_piece_choices(net)
    if g1 is not None:
        counts["GT1 piece-choice enumeration"] += 1
        if g1 != x:
            fail(f"{label}: solver {x} against GT1 {g1}")
    if len(net.vertices) <= 5 and len(net.edges) <= 10:
        counts["GT2 lasso formula"] += 1
        g2 = gt2_lasso(net)
        if g2 != x:
            fail(f"{label}: solver {x} against GT2 {g2}")
    # Theorem PL: d = 1, rational numbers, and the explicit bit and comparison bounds.
    L, n = input_bits(net), max(1, len(net.vertices))
    if stats.irrational_points or stats.field_violations:
        fail(f"{label}: an irrational number arose")
    if stats.critical_bits > (4 * L + 2) * n + 4 * L + 1:
        fail(f"{label}: a critical value has {stats.critical_bits} bits")
    if stats.largest_bits > (6 * L + 3) * n + 4 * L + 2:
        fail(f"{label}: a number has {stats.largest_bits} bits")
    if any(v is not INF and bits(v) > (4 * L + 2) * n + 4 * L + 1 for v in x):
        fail(f"{label}: x* has too many bits")
    reduced, kept = reduce_positive(net)
    if stats.most_comparisons > comparison_bound(reduced):
        fail(f"{label}: {stats.most_comparisons} comparisons > {comparison_bound(reduced)}")
    if stats.oracle_calls > stats.comparisons:
        fail(f"{label}: more oracle calls than comparisons")
    counts["largest bits / nL"] = max(counts["largest bits / nL"],
                                      round(stats.largest_bits / (n * L), 2))
    counts["largest x* bits / nL"] = max(counts["largest x* bits / nL"], round(
        max([bits(v) for v in x if v is not INF] + [0]) / (n * L), 2))
    counts["most oracle calls"] = max(counts["most oracle calls"], stats.oracle_calls)
    for i, v in enumerate(kept):
        levels = [rq(rng, 1, 60, 7) for _ in range(3)]
        if x[v] is not INF:
            levels += [x[v], x[v] + F(1, 10**6), x[v] + F(1, 10)]
            levels += [t for t in (x[v] - F(1, 10**6), x[v] - F(1, 10)) if t > 0]
        for level in levels:
            if oracle(reduced, i, Surd(level)) != le(x[v], level):
                fail(f"{label}: oracle at {v}, level {level}, x* = {x[v]}")
            counts["oracle tests"] += 1
    counts["networks"] += 1
    counts["infinite values"] += sum(v is INF for v in x)
    counts["zero values"] += sum(v is not INF and v == 0 for v in x)
    counts["edges with several pieces"] += sum(len(e.pieces) > 1 for e in net.edges)


def part_pl(rng, quick: bool) -> None:
    counts: Counter = Counter()
    start = time.time()
    for count, largest in ((250, 6), (60, 9)) if quick else ((900, 6), (200, 9)):
        for k in range(count):
            check_pl_network(random_pl_network(rng, largest), f"PL network {k}", rng, counts)
    print(f"Theorem PL: networks agree with GT1, GT2 and GT3 ({time.time() - start:.1f} s): "
          f"{dict(counts)}.")


# --- Broken variants M1-M5 -----------------------------------------------------------------


class FirstPiece(PiecewiseLinearEdge):
    """M3: the residual always inverts the first piece."""

    def piece_for(self, reached) -> int:
        return 0


class AnyPiece(PiecewiseLinearEdge):
    """M4: positivity on (0, oo) from some input piece instead of every piece."""

    def positive_on_positives(self) -> bool:
        return any(a > 0 or b > 0 for a, b in self.raw)


def oracle_variant(net: Network, vertex: int, level, rounds: int, stabilize: bool) -> bool:
    """M2 (stabilize=False): accept bounds that dominate the floors after n rounds even if
    they still move.  M5 (rounds = n - 1): one round too few."""
    bound = [INF] * len(net.vertices)
    bound[vertex] = level
    for _ in range(rounds):
        new = list(bound)
        for e in net.edges:
            candidate = e.residual(bound[e.target])
            if compare_extended(candidate, new[e.source]) < 0:
                new[e.source] = candidate
        if any(value is NEG for value in new):
            return False
        if all(compare_extended(a, b) == 0 for a, b in zip(new, bound)):
            return all(compare_extended(Surd(f), b) <= 0 for f, b in zip(net.floors, bound))
        bound = new
    if stabilize:
        return False
    return all(compare_extended(Surd(f), b) <= 0 for f, b in zip(net.floors, bound))


def part_mutants(rng, quick: bool) -> None:
    trials = 120 if quick else 400
    wrong: Counter = Counter()
    for _ in range(trials):
        net = random_pl_network(rng, 6)
        truth = solve(net).values
        variants = {
            "M1 no positivity reduction": lambda: solve(net, reduce=False).values,
            "M3 residual inverts the first piece": lambda: solve(Network(
                net.vertices, [recast(e, FirstPiece) for e in net.edges], net.floors)).values,
            "M4 positivity from some piece": lambda: solve(Network(
                net.vertices, [recast(e, AnyPiece) for e in net.edges], net.floors)).values,
        }
        for name, run in variants.items():
            try:
                bad = any(compare(a, b) != 0 for a, b in zip(truth, run()))
            except (RuntimeError, ZeroDivisionError):
                bad = True
            wrong[name] += bad
        reduced, kept = reduce_positive(net)
        n = len(reduced.vertices)
        for name, rounds, stabilize in (("M2 no stabilization test", n, False),
                                        ("M5 one round too few", n - 1, True)):
            for i, v in enumerate(kept):
                levels = [F(k, 2) for k in range(1, 40)]
                if truth[v] is not INF:
                    levels += [truth[v].p, truth[v].p + F(1, 10)]
                if any(oracle_variant(reduced, i, Surd(t), rounds, stabilize)
                       != (compare(truth[v], Surd(t)) <= 0) for t in levels):
                    wrong[name] += 1
                    break
    for name in ("M1 no positivity reduction", "M2 no stabilization test",
                 "M3 residual inverts the first piece", "M4 positivity from some piece",
                 "M5 one round too few"):
        if wrong[name] == 0:
            fail(f"broken variant not caught: {name}")
    print(f"Broken variants, wrong on networks out of {trials}: {dict(sorted(wrong.items()))}.")


# --- Closure of the piecewise-linear family ------------------------------------------------


def random_closure_lines(rng, most: int = 5):
    lines = [(rq(rng, 0, 9, 5), rq(rng, 0, 9, 5)) for _ in range(rng.randint(1, most))]
    if rng.random() < 0.3:
        lines.append((F(0), rq(rng, 1, 20, 5)))
    return lines


def part_closure(rng, quick: bool) -> None:
    counts: Counter = Counter()
    for _ in range(800 if quick else 3000):
        f = PiecewiseLinearEdge.make(0, 0, random_closure_lines(rng))
        g = PiecewiseLinearEdge.make(0, 0, random_closure_lines(rng))
        h = f.after(g)
        kf, kg, kh = len(f.pieces), len(g.pieces), len(h.pieces)
        if kh > kf + kg - 1:
            fail(f"closure: {kh} pieces > {kf} + {kg} - 1")
        counts["pairs attaining kf + kg - 1"] += kh == kf + kg - 1
        allowed = set(g.breakpoints())
        for level in f.breakpoints():
            if g.at_zero() < level and (g.top is None or level < g.top):
                y = g.residual(Surd(level))  # g is strictly increasing below its cap.
                allowed.add(y.p)
        if not set(h.breakpoints()) <= allowed:
            fail("closure: a breakpoint of f o g outside bp(g) and g^-1(bp(f))")
        points = allowed | {F(0)} | {rq(rng, 0, 60, 5) for _ in range(8)}
        for t in list(points) + [t + F(1, 7) for t in points] + [INF]:
            value = INF if t is INF else Surd(t)
            if compare(h(value), f(g(value))) != 0:
                fail("closure: (f o g)(t) != f(g(t))")
        for _ in range(6):
            y, z = rq(rng, 0, 40, 5), rq(rng, 0, 40, 5)
            r = f.residual(Surd(z))
            if (compare(f(Surd(y)), Surd(z)) <= 0) != (r is INF or (r is not NEG and
                                                               compare(Surd(y), r) <= 0)):
                fail("closure: the residual is not a Galois inverse")
            if compare_extended(h.residual(Surd(z)), g.residual(f.residual(Surd(z)))) != 0:
                fail("closure: (f o g)# != g# o f#")
            if z < f.at_zero():
                want = NEG
            elif f.top is not None and z >= f.top:
                want = INF
            else:
                want = Surd(max((z - b) / a for a, b in f.pieces if a > 0))
            if compare_extended(r, want) != 0:
                fail("closure: the residual is not the maximum of (z - b)/a")
            counts["residual tests"] += 1
        counts["pairs"] += 1
    for _ in range(80 if quick else 300):
        maps = [PiecewiseLinearEdge.make(0, 0, random_closure_lines(rng, 4))
                for _ in range(rng.randint(2, 8))]
        h = maps[0]
        for m in maps[1:]:
            h = m.after(h)
        if len(h.pieces) > sum(len(m.pieces) for m in maps) - (len(maps) - 1):
            fail("closure: a chain has more than sum k_i - (k - 1) pieces")
        counts["chains"] += 1
    f = PiecewiseLinearEdge.make(0, 0, [(2, 0), (1, 1), (F(1, 2), 3)])
    h, chain = f, [3]
    for _ in range(5):
        h = f.after(h)
        chain.append(len(h.pieces))
    if chain != [3, 5, 7, 8, 9, 10]:
        fail(f"closure: iterates of min(2y, y + 1, y/2 + 3) have {chain} pieces")
    # The lax region {(s, t) : t >= min(2s, s/2 + 3)} is not convex.
    e = PiecewiseLinearEdge.make(0, 0, [(2, 0), (F(1, 2), 3)])
    inside = [compare(Surd(t), e(Surd(s))) >= 0 for s, t in ((F(0), F(0)), (F(4), F(5)),
                                                             (F(2), F(5, 2)))]
    if inside != [True, True, False]:
        fail("the lax region example does not behave as stated")
    print(f"Closure under composition, pieces add: {dict(counts)}, iterates {chain}; the lax "
          "region is not convex.")


# --- Minima of Mobius maps and piecewise-Mobius maps ---------------------------------------


def substitution_holds(net: Network, x) -> bool:
    return all(compare(a, b) == 0 for a, b in zip(net.bellman(x), x))


def check_family_oracle(net: Network, x, rng, counts: Counter) -> None:
    reduced, kept = reduce_positive(net)
    for i, v in enumerate(kept):
        levels = [Surd(F(rng.randint(1, 40), rng.randint(1, 5))) for _ in range(2)]
        if x[v] is not INF:
            levels.append(x[v])
            for eps in (F(1, 10**6), F(1, 10)):
                levels += [Surd(near(x[v]) - eps), Surd(near(x[v]) + eps)]
        for level in levels:
            if compare(level, ZERO) > 0:
                if oracle(reduced, i, level) != (compare(x[v], level) <= 0):
                    fail(f"oracle at {v}, level {level}, x* = {x[v]}")
                counts["oracle tests"] += 1


def random_min_mobius_network(rng, largest: int) -> Network:
    n = rng.randint(1, largest)
    edges = [MinMobiusEdge(rng.randrange(n), rng.randrange(n),
                           tuple(random_map(rng) for _ in range(rng.choice([1, 1, 2, 2, 3]))),
                           str(i))
             for i in range(rng.randint(0, 2 * n + 1))]
    floors = [F(0) if rng.random() < 0.5 else F(rng.randint(1, 6), rng.randint(1, 3))
              for _ in range(n)]
    return Network([str(v) for v in range(n)], edges, floors)


def gt1_min_mobius(net: Network, cap: int = 400):
    choices = [e.maps for e in net.edges]
    if math.prod(len(c) for c in choices) > cap:
        return None
    best = None
    for tau in itertools.product(*choices):
        edges = [policy.Edge(e.source, e.target, m, e.name) for e, m in zip(net.edges, tau)]
        values = policy.solve(policy.Network(net.vertices, edges, net.floors)).values
        best = values if best is None else [a if compare(a, b) <= 0 else b
                                            for a, b in zip(values, best)]
    return best


def random_pwm(rng, pieces: int) -> PiecewiseMobiusEdge:
    """A first nonnegative Mobius piece, then pieces through the previous value at a rational
    knot with a smaller slope sigma and curvature parameter kappa."""
    while True:
        a, b, c, d = rq(rng, 1, 6), rq(rng, 0, 4), rq(rng, 0, 3), rq(rng, 1, 4)
        if a * d >= b * c:
            break
    maps, knots, t = [(a, b, c, d)], [], F(0)
    for _ in range(pieces - 1):
        t += rq(rng, 1, 6, 3)
        y, slope = mobius_value(maps[-1], t), mobius_slope(maps[-1], t)
        if slope == 0:
            break
        sigma, kappa = slope * F(rng.randint(0, 9), 10), rq(rng, 0, 3, 4)
        maps.append((sigma + y * kappa, y - sigma * t - y * kappa * t, kappa, 1 - kappa * t))
        knots.append(t)
        if sigma == 0:
            break
    return PiecewiseMobiusEdge.make(0, 0, knots, maps)


def random_pwm_network(rng, largest: int) -> Network:
    n = rng.randint(1, largest)
    edges = []
    for i in range(rng.randint(0, 2 * n + 1)):
        e = (PiecewiseMobiusEdge.make(0, 0, [], [(0, F(rng.randint(0, 6), 2), 0, 1)])
             if rng.random() < 0.1 else random_pwm(rng, rng.randint(1, 3)))
        edges.append(PiecewiseMobiusEdge(rng.randrange(n), rng.randrange(n), e.knots, e.maps,
                                         e.values, e.top, str(i)))
    floors = [F(0) if rng.random() < 0.5 else F(rng.randint(1, 6), rng.randint(1, 3))
              for _ in range(n)]
    return Network([str(v) for v in range(n)], edges, floors)


def threshold_pwm(h: PiecewiseMobiusEdge):
    """pi(h) for a concave piecewise-Mobius holonomy: 0 if h(0) = 0 and h'(0) <= 1, else the
    smallest positive fixed point, a root of c t^2 + (d - a) t - b on its piece, or INF."""
    if h.values[0] == 0 and mobius_slope(h.maps[0], F(0)) <= 1:
        return ZERO
    ends = [F(0)] + list(h.knots)
    for j, (a, b, c, d) in enumerate(h.maps):
        left, right = ends[j], ends[j + 1] if j + 1 < len(ends) else None
        if b == c == 0 and a == d:
            return Surd(left)
        candidates = [r for r in roots(c, d - a, -b) if compare(r, ZERO) > 0
                      and compare(r, Surd(left)) >= 0
                      and (right is None or compare(r, Surd(right)) <= 0)]
        if candidates:
            return min(candidates, key=lambda r: near(r))
    return INF


def gt2_pwm_lasso(net: Network) -> list:
    n, edges = len(net.vertices), net.edges
    positive = [f > 0 for f in net.floors]
    changed = True
    while changed:  # Each edge is zero on (0, oo) or positive there, so test it at 1.
        changed = False
        for e in edges:
            fires = e(ZERO).p > 0 or (positive[e.source] and compare(e(Surd(F(1))), ZERO) > 0)
            if not positive[e.target] and fires:
                positive[e.target] = changed = True
    seeds = []
    for u in range(n):
        seed = Surd(net.floors[u])
        if positive[u]:
            for cycle in simple_cycles_through(n, edges, u):
                h = edges[cycle[0]]
                for i in cycle[1:]:
                    h = edges[i].after(h)
                p = threshold_pwm(h)
                seed = p if p is INF or compare(p, seed) > 0 else seed
        seeds.append(seed)
    values = []
    for v in range(n):
        best = ZERO
        for u, walk in simple_walks_to(n, edges, v):
            y = seeds[u]
            for i in walk:
                y = edges[i](y)
            best = y if compare(y, best) > 0 else best
        values.append(best)
    return values


class MinOfResiduals(MinMobiusEdge):
    """Broken: the residual of a minimum taken as the minimum of the residuals."""

    def residual(self, value):
        best = INF
        for part in self.parts:
            candidate = part.residual(value)
            best = candidate if compare_extended(candidate, best) < 0 else best
        return best

    def symbolic_residual(self, search, f):
        best = INF
        for part in self.parts:
            best = search.smaller(best, search.residual(part, f))
        return best


class FirstMobiusPiece(PiecewiseMobiusEdge):
    """Broken: the residual always inverts the first piece."""

    def piece_for(self, reached) -> int:
        return 0


def family_input_bits(net: Network) -> int:
    numbers = list(net.floors)
    for e in net.edges:
        if isinstance(e, MinMobiusEdge):
            numbers += [x for m in e.maps for x in (m.a, m.b, m.c, m.d)]
        elif isinstance(e, PiecewiseMobiusEdge):
            numbers += list(e.knots) + [x for m in e.maps for x in m]
        elif isinstance(e, PiecewiseLinearEdge):
            numbers += [x for line in e.raw for x in line]
        else:
            numbers += [e.mapping.a, e.mapping.b, e.mapping.c, e.mapping.d, e.floor]
            numbers += [] if e.cap is None else [e.cap]
    return max([1] + [bits(F(x)) for x in numbers])


def check_family_network(net: Network, truth, label: str, rng, counts: Counter) -> None:
    stats = FamilyStats(track_fields=True)
    x = solve(net, stats).values
    if not substitution_holds(net, x):
        fail(f"{label}: B(x*) != x*")
    if stats.field_violations:
        fail(f"{label}: a value outside the field of its level (Lemma R)")
    if stats.denominator_roots_inside:
        fail(f"{label}: a bound's denominator vanished inside the search interval")
    scale = len(net.vertices) * family_input_bits(net)
    if stats.largest_bits > 30 * scale:
        fail(f"{label}: a number has {stats.largest_bits} bits, above 30 nL")
    counts["largest bits / nL"] = max(counts["largest bits / nL"],
                                      round(stats.largest_bits / scale, 2))
    if truth is not None:
        expected = truth(net)
        if expected is not None:
            counts["ground truth"] += 1
            if any(compare(a, b) != 0 for a, b in zip(expected, x)):
                fail(f"{label}: solver {x} against ground truth {expected}")
    check_family_oracle(net, x, rng, counts)
    counts["networks"] += 1
    counts["irrational values"] += sum(v is not INF and v.q != 0 for v in x)
    counts["infinite values"] += sum(v is INF for v in x)


def part_mobius_families(rng, quick: bool) -> None:
    start = time.time()
    count = 120 if quick else 450
    minimum: Counter = Counter()
    for k in range(count):
        check_family_network(random_min_mobius_network(rng, 5), gt1_min_mobius,
                             f"min-of-Mobius network {k}", rng, minimum)
    pieces: Counter = Counter()
    for k in range(count):
        net = random_pwm_network(rng, 5)
        check_family_network(net, gt2_pwm_lasso if len(net.edges) <= 9 else None,
                             f"piecewise-Mobius network {k}", rng, pieces)
    # Piecewise-linear networks through the min-of-Mobius code path.
    for _ in range(30 if quick else 100):
        net = random_pl_network(rng, 6)
        as_min = Network(net.vertices, [MinMobiusEdge(e.source, e.target, tuple(
            Mobius.make(a, b, 0, 1) for a, b in e.raw), e.name) for e in net.edges], net.floors)
        if any(compare(a, b) != 0 for a, b in zip(solve(net).values, solve(as_min).values)):
            fail("a piecewise-linear network disagrees with its min-of-Mobius form")
        minimum["piecewise-linear networks solved as minima"] += 1
    # Closure of the piecewise-Mobius family.
    closure: Counter = Counter()
    for _ in range(300 if quick else 1000):
        f, g = random_pwm(rng, rng.randint(1, 4)), random_pwm(rng, rng.randint(1, 4))
        h = f.after(g)  # make() rejects a composite that is not concave and nondecreasing.
        if len(h.knots) > len(f.knots) + len(g.knots):
            fail("piecewise-Mobius closure: knot count not additive")
        for _ in range(10):
            t = Surd(rq(rng, 0, 50, 5))
            if compare(h(t), f(g(t))) != 0:
                fail("piecewise-Mobius closure: (f o g)(t) != f(g(t))")
        closure["pairs"] += 1
        closure["most knots"] = max(closure["most knots"], len(h.knots))
    caught: Counter = Counter()
    for name, make, truth, cls in (
            ("minimum of residuals", random_min_mobius_network, gt1_min_mobius, MinOfResiduals),
            ("first piece only", random_pwm_network, gt2_pwm_lasso, FirstMobiusPiece)):
        for _ in range(40 if quick else 150):
            net = make(rng, 5)
            if cls is FirstMobiusPiece and len(net.edges) > 9:
                continue
            expected = truth(net)
            if expected is None:
                continue
            broken = Network(net.vertices, [recast(e, cls) for e in net.edges], net.floors)
            try:
                bad = any(compare(a, b) != 0 for a, b in zip(expected, solve(broken).values))
            except (RuntimeError, ZeroDivisionError):
                bad = True
            caught[name] += bad
        if caught[name] == 0:
            fail(f"broken variant not caught: {name}")
    print(f"Mobius families ({time.time() - start:.1f} s): minima {dict(minimum)}; "
          f"piecewise {dict(pieces)}; closure {dict(closure)}; broken variants caught "
          f"{dict(caught)}.")


# --- Networks mixing every family ----------------------------------------------------------


def float_edge(e, t: float) -> float:
    """An independent floating-point evaluation of any edge, from its input data."""
    t = math.inf if t > 1e300 else t
    if isinstance(e, Edge):
        return float_value(e, t)
    if isinstance(e, PiecewiseLinearEdge):
        if t == math.inf:
            caps = [float(b) for a, b in e.raw if a == 0]
            return min(caps) if caps else math.inf
        return min(float(a) * t + float(b) for a, b in e.raw)
    if isinstance(e, MinMobiusEdge):
        return min(float_value(Edge(0, 0, m, ""), t) for m in e.maps)
    if t == math.inf:
        return math.inf if e.top is None else float(e.top)
    a, b, c, d = (float(x) for x in e.maps[sum(t >= float(k) for k in e.knots)])
    return (a * t + b) / (c * t + d)


def float_threshold(cycle, big: float = 1e7) -> float:
    """inf{t > 0 : h(t) <= t} by bisection, valid because that set is an up-set (T1)."""
    def h(t):
        for e in cycle:
            t = float_edge(e, t)
        return t
    if h(big) > big:
        return math.inf
    lo, hi = 0.0, big
    for _ in range(200):
        mid = (lo + hi) / 2
        if mid > 0 and h(mid) <= mid:
            hi = mid
        else:
            lo = mid
    return hi


def float_lasso(net: Network) -> list[float]:
    """The threshold lasso formula T3 in floating point, with the positive support found from
    evaluations at 0 and 1 (an edge map is zero on (0, oo) or positive there)."""
    n, edges = len(net.vertices), net.edges
    positive = [f > 0 for f in net.floors]
    changed = True
    while changed:
        changed = False
        for e in edges:
            if not positive[e.target] and (float_edge(e, 0.0) > 0 or (
                    positive[e.source] and float_edge(e, 1.0) > 0)):
                positive[e.target] = changed = True
    seeds = []
    for u in range(n):
        seed = float(net.floors[u])
        if positive[u]:
            for cycle in simple_cycles_through(n, edges, u):
                seed = max(seed, float_threshold([edges[i] for i in cycle]))
        seeds.append(seed)
    values = []
    for v in range(n):
        best = 0.0
        for u, walk in simple_walks_to(n, edges, v):
            t = seeds[u]
            for i in walk:
                t = float_edge(edges[i], t)
            best = max(best, t)
        values.append(best)
    return values


def random_mixed_network(rng, largest: int) -> Network:
    n = rng.randint(1, largest)
    edges = []
    for i in range(rng.randint(0, 2 * n + 1)):
        u, w, kind = rng.randrange(n), rng.randrange(n), rng.randrange(4)
        if kind == 0:
            edges.append(PiecewiseLinearEdge.make(u, w, random_lines(rng), str(i)))
        elif kind == 1:
            edges.append(MinMobiusEdge(u, w, tuple(random_map(rng) for _ in range(
                rng.randint(1, 3))), str(i)))
        elif kind == 2:
            e = random_pwm(rng, rng.randint(1, 3))
            edges.append(PiecewiseMobiusEdge(u, w, e.knots, e.maps, e.values, e.top, str(i)))
        else:
            low = F(0) if rng.random() < 0.7 else F(rng.randint(0, 4), rng.randint(1, 3))
            cap = None if rng.random() < 0.5 else F(rng.randint(0, 12), rng.randint(1, 3))
            if cap is not None and cap < low:
                low, cap = cap, low
            edges.append(Edge(u, w, random_map(rng), str(i), low, cap))
    floors = [F(0) if rng.random() < 0.5 else F(rng.randint(1, 6), rng.randint(1, 3))
              for _ in range(n)]
    return Network([str(v) for v in range(n)], edges, floors)


def part_mixed(rng, quick: bool) -> None:
    counts: Counter = Counter()
    start = time.time()
    for k in range(50 if quick else 200):
        net = random_mixed_network(rng, 5)
        check_family_network(net, None, f"mixed network {k}", rng, counts)
        if len(net.edges) <= 9:
            values = solve(net).values
            claimed = [math.inf if v is INF else float(near(v, 60)) for v in values]
            if not all(close(a, b) for a, b in zip(claimed, float_lasso(net))):
                fail(f"mixed network {k}: numeric lasso disagrees with {claimed}")
            counts["numeric lasso agrees"] += 1
    print(f"Networks mixing every family ({time.time() - start:.1f} s): {dict(counts)}.")


# --- The structural line -------------------------------------------------------------------


def minmax_network(n: int, is_min, constants, arcs) -> mmn.Network:
    edges = [mmn.Edge(u, v, Mobius.make(a, b, 0, 1), str(i))
             for i, (u, v, a, b) in enumerate(arcs)]
    return mmn.Network([str(v) for v in range(n)], edges, is_min, constants)


def gt_min_strategies(net: mmn.Network, cap: int = 3000):
    """lfp B = min over Min strategies tau of lfp B_tau, each by policy iteration."""
    options = []
    for v in range(len(net.vertices)):
        if net.is_min[v]:
            opts = list(net.incoming[v])
            if net.constants[v] is not INF:
                opts.append(None)
            options.append(opts)
        else:
            options.append(["max"])
    if math.prod(len(o) for o in options) > cap:
        return None
    best = None
    for tau in itertools.product(*options):
        floors, edges = [], []
        for v in range(len(net.vertices)):
            if not net.is_min[v]:
                floors.append(net.constants[v].p)
            else:
                floors.append(net.constants[v].p if tau[v] is None else F(0))
        for i, e in enumerate(net.edges):
            if not net.is_min[e.target] or tau[e.target] == i:
                edges.append(policy.Edge(e.source, e.target, e.mapping, e.name))
        values = policy.solve(policy.Network(net.vertices, edges, floors)).values
        best = values if best is None else [a if compare(a, b) <= 0 else b
                                            for a, b in zip(values, best)]
    return best


def random_minmax(rng, largest: int, single: bool = True, outside: bool = False):
    n = rng.randint(1, largest)
    is_min = [rng.random() < 0.45 for _ in range(n)]
    constants, arcs = [], []
    for v in range(n):
        if not is_min[v]:
            constants.append(Surd(F(0) if rng.random() < 0.5 else rq(rng, 1, 6, 3)))
            arcs += [(rng.randrange(n), v, rq(rng, 0, 7), rq(rng, 0, 4))
                     for _ in range(rng.randint(0, 3))]
        else:
            constants.append(INF if rng.random() < 0.6 else Surd(rq(rng, 0, 12, 2)))
            u = rng.randrange(n)
            arcs += [(u, v, rq(rng, 0, 7), rq(rng, 0, 4)) for _ in range(rng.randint(1, 3))]
            if not single or (outside and rng.random() < 0.6):
                arcs += [(rng.randrange(n), v, rq(rng, 0, 7), rq(rng, 0, 4))
                         for _ in range(rng.randint(1, 2))]
    return minmax_network(n, is_min, constants, arcs)


def check_line_network(net: mmn.Network, label: str, counts: Counter) -> bool:
    try:
        x = solve_single_source(net)
    except ValueError:
        counts["two sources inside a component, rejected"] += 1
        return False
    if any(compare(a, b) != 0 for a, b in zip(net.bellman(x), x)):
        fail(f"{label}: B(x*) != x*")
    truth = gt_min_strategies(net)
    if truth is not None:
        counts["brute force over Min strategies"] += 1
        if any(compare(a, b) != 0 for a, b in zip(truth, x)):
            fail(f"{label}: single-source solver {x} against brute force {truth}")
    if mmn.condition_k(net) is None:  # The nested strategy iteration applies too.
        result = mmn.solve(net)
        counts["min-max solver applies"] += 1
        if (result.status == "finite") != all(v is not INF for v in x) or (
                result.status == "finite"
                and any(compare(a, b) != 0 for a, b in zip(result.values, x))):
            fail(f"{label}: single-source solver {x} against min_max_networks {result.status}")
    counts["networks"] += 1
    return True


def part_line(rng, quick: bool) -> None:
    start = time.time()
    l1: Counter = Counter()
    for k in range(150 if quick else 500):
        net = random_minmax(rng, 6)
        check_line_network(net, f"L1 network {k}", l1)
        l1["Min vertices with level-dependent piece choice"] += sum(
            1 for v in range(len(net.vertices)) if net.is_min[v] and len(
                PiecewiseLinearEdge.make(0, 0, [(net.edges[i].mapping.a, net.edges[i].mapping.b)
                                                for i in net.incoming[v]]
                                         + ([] if net.constants[v] is INF
                                            else [(F(0), net.constants[v].p)])).pieces) > 1)
    l1s: Counter = Counter()
    for k in range(150 if quick else 500):
        net = random_minmax(rng, 6, outside=True)
        if check_line_network(net, f"L1' network {k}", l1s):
            l1s["Min vertices with sources in earlier components"] += sum(
                1 for v in range(len(net.vertices)) if net.is_min[v]
                and len({net.edges[i].source for i in net.incoming[v]}) >= 2)
    print(f"L1 single-source Min vertices: {dict(l1)}.")
    print(f"L1' sources in earlier components: {dict(l1s)}.")
    # L2: floors -> x* preserves joins for max-networks of unary maps; a binary min does not.
    l2: Counter = Counter()
    for _ in range(60 if quick else 200):
        net = random_pl_network(rng, 6)
        for _ in range(3):
            fa = [bigger(f, rq(rng, 0, 6, 3)) if rng.random() < 0.5 else f for f in net.floors]
            fb = [bigger(f, rq(rng, 0, 6, 3)) if rng.random() < 0.5 else f for f in net.floors]
            xa, xb, xj = (solve(Network(net.vertices, net.edges, fl)).values
                          for fl in (fa, fb, [max(p, q) for p, q in zip(fa, fb)]))
            if any(compare(j, a if compare(a, b) >= 0 else b) != 0
                   for a, b, j in zip(xa, xb, xj)):
                fail("L2: a piecewise-linear max-network does not preserve joins")
            l2["join tests"] += 1

    def binary_min(f1, f2):
        return gt_min_strategies(minmax_network(3, [False, False, True], [Surd(f1), Surd(f2), INF],
                                                [(0, 2, F(1), F(0)), (1, 2, F(1), F(0))]))[2]
    pair = [binary_min(F(1), F(0)), binary_min(F(0), F(1)), binary_min(F(1), F(1))]
    if [str(v) for v in pair] != ["0", "0", "1"]:
        fail(f"L2: the binary min gives {pair}")
    for _ in range(60 if quick else 200):
        net = random_minmax(rng, 5, single=False)
        n = len(net.vertices)
        if n < 3:
            continue
        is_min = list(net.is_min)
        is_min[:3] = [True, False, False]
        arcs = [(e.source, e.target, e.mapping.a, e.mapping.b) for e in net.edges]
        arcs += [(1, 0, rq(rng, 1, 4), rq(rng, 0, 2)), (2, 0, rq(rng, 1, 4), rq(rng, 0, 2))]
        base = [c if not m else None for c, m in zip(net.constants, is_min)]
        base[0], base[1], base[2] = None, ZERO, ZERO
        side = [rng.random() < 0.5 for _ in range(n)]
        side[1], side[2] = True, False
        raise_a = [Surd(bigger(b.p, rq(rng, 1, 9, 2))) if b is not None and s else b
                   for b, s in zip(base, side)]
        raise_b = [Surd(bigger(b.p, rq(rng, 1, 9, 2))) if b is not None and not s else b
                   for b, s in zip(base, side)]
        both = [None if p is None else (p if compare(p, q) >= 0 else q)
                for p, q in zip(raise_a, raise_b)]

        def with_floors(fl):
            constants = [fl[v] if not is_min[v] else
                         (INF if v == 0 else net.constants[v]) for v in range(n)]
            return gt_min_strategies(minmax_network(n, is_min, constants, arcs))
        xa, xb, xj = with_floors(raise_a), with_floors(raise_b), with_floors(both)
        if xa is None or xb is None or xj is None:
            continue
        l2["min-max networks tested"] += 1
        l2["min-max violations"] += any(
            compare(j, a if compare(a, b) >= 0 else b) != 0 for a, b, j in zip(xa, xb, xj))
    if l2["min-max violations"] == 0:
        fail("L2: no join violation found with two-source Min vertices")
    print(f"L2 join preservation: {dict(l2)}; binary min x(1,0), x(0,1), x(1,1) = "
          f"{', '.join(str(v) for v in pair)}.")
    part_games(rng, quick)
    print(f"Structural line checked in {time.time() - start:.1f} s.")


def random_game(rng, n: int, most: int, weight: int) -> mpe.Game:
    owner = [mpe.MIN if rng.random() < 0.5 else mpe.MAX for _ in range(n)]
    edges = []
    for v in range(n):
        k = rng.randint(1, most)
        targets = (rng.sample(range(n), min(k, n)) if rng.random() < 0.8
                   else [rng.randrange(n) for _ in range(k)])
        edges += [(v, u, rng.randint(-weight, weight)) for u in targets]
    return mpe.Game(n, owner, edges)


def single_successor_game(rng, n: int, owner_single: int) -> mpe.Game:
    owner = [mpe.MIN if rng.random() < 0.5 else mpe.MAX for _ in range(n)]
    edges = []
    for v in range(n):
        if owner[v] == owner_single:
            u = rng.randrange(n)
            edges += [(v, u, rng.randint(-6, 6)) for _ in range(rng.randint(1, 3))]
        else:
            edges += [(v, u, rng.randint(-6, 6)) for u in rng.sample(range(n), rng.randint(
                1, min(3, n)))]
    return mpe.Game(n, owner, edges)


def binarize(game: mpe.Game) -> mpe.Game:
    """Min vertices with k >= 3 moves become chains of Min vertices joined by moves of weight 0;
    the original vertices keep their indices."""
    n, owner, edges = game.n, list(game.owner), []
    for v in range(game.n):
        moves = [game.edges[e] for e in game.out[v]]
        if game.owner[v] != mpe.MIN or len(moves) < 3:
            edges += moves
            continue
        current = v
        for i, (_, u, w) in enumerate(moves[:-2]):
            edges += [(current, u, w), (current, n, 0)]
            owner.append(mpe.MIN)
            current, n = n, n + 1
        edges += [(current, u, w) for _, u, w in moves[-2:]]
    return mpe.Game(n, owner, edges)


def part_games(rng, quick: bool) -> None:
    l3: Counter = Counter()
    for _ in range(200 if quick else 800):
        game = random_game(rng, rng.randint(1, 6), rng.randint(1, 3), rng.choice([1, 3, 10]))
        request = mpe.network_request(game, mpe.polynomial_slopes(game)[0])
        sources = {name: set() for name in request["min_vertices"]}
        for e in request["edges"]:
            if e["target"] in sources:
                sources[e["target"]].add(e["source"])
        for v in range(game.n):
            if game.owner[v] == mpe.MIN:
                if len(sources[f"v{v}"]) != len({game.edges[e][1] for e in game.out[v]}):
                    fail("L3: network sources differ from game successors")
        l3["encodings classified"] += 1
        l3["with a two-source Min vertex"] += any(len(s) >= 2 for s in sources.values())
    for owner_single in (mpe.MIN, mpe.MAX):
        for _ in range(150 if quick else 600):
            game = single_successor_game(rng, rng.randint(1, 6), owner_single)
            if game.strategy_count(mpe.MAX) * game.strategy_count(mpe.MIN) > 3000:
                continue
            val = mpe.values(game)
            # The single-successor player keeps a best move: one-player collapse.
            keep = [e for v in range(game.n) for e in (
                [(min if owner_single == mpe.MIN else max)(game.out[v],
                                                           key=lambda i: game.edges[i][2])]
                if game.owner[v] == owner_single else game.out[v])]
            if mpe.values(mpe.Game(game.n, game.owner, [game.edges[e] for e in keep])) != val:
                fail("L3: a single-successor game differs from its one-player collapse")
            if owner_single == mpe.MIN:
                slopes = mpe.polynomial_slopes(game)[0]
                edges = []
                for v in range(game.n):
                    if game.owner[v] == mpe.MAX:
                        edges += [PiecewiseLinearEdge.make(game.edges[e][1], v,
                                                           [(slopes[e], 1)]) for e in game.out[v]]
                    else:
                        u = game.edges[game.out[v][0]][1]
                        edge = PiecewiseLinearEdge.make(u, v, [(slopes[e], 1)
                                                               for e in game.out[v]])
                        if len(edge.pieces) != 1:
                            fail("L3: equal shifts did not collapse to one affine piece")
                        edges.append(edge)
                x = solve(Network([str(v) for v in range(game.n)], edges,
                                  [F(0)] * game.n)).values
                if any((x[v] is not INF) != (val[v] < 0) for v in range(game.n)):
                    fail("L3: piecewise-linear finiteness disagrees with the winner")
                l3["single-successor Min games decided by Theorem PL"] += 1
            else:
                l3["single-successor Max games"] += 1
    l4: Counter = Counter()
    for _ in range(150 if quick else 500):
        game = random_game(rng, rng.randint(1, 5), 4, rng.choice([1, 3, 10]))
        binary = binarize(game)
        if any(binary.owner[v] == mpe.MIN and len(binary.out[v]) > 2 for v in range(binary.n)):
            fail("L4: a Min vertex keeps more than two moves")
        if binary.strategy_count(mpe.MAX) * binary.strategy_count(mpe.MIN) > 2000:
            continue
        val, val_binary = mpe.values(game), mpe.values(binary)
        if any((val[v] >= 0) != (val_binary[v] >= 0) for v in range(game.n)):
            fail("L4: binarization changed a winner")
        slopes = mpe.polynomial_slopes(binary)[0]
        y = mpe.network_lfp(binary, slopes, [F(1)] * len(binary.edges))
        if any((y[v] is not mpe.INF) != (val_binary[v] < 0) for v in range(binary.n)):
            fail("L4: Result A1 fails on a binarized game")
        l4["games"] += 1
        l4["chain vertices added"] += binary.n - game.n
    print(f"L3 mean-payoff encodings: {dict(l3)}.")
    print(f"L4 binarization keeps winners and Result A1: {dict(l4)}.")


# --- The family table ----------------------------------------------------------------------


def poly_add(p, q):
    size = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(size)]


def poly_mul(p, q):
    out = [F(0)] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i + j] += x * y
    return out


def trim(p):
    while len(p) > 1 and p[-1] == 0:
        p = p[:-1]
    return p


def compose_rational(outer, inner):
    """outer o inner for rational functions given as (numerator, denominator) coefficient lists."""
    (p1, q1), (p2, q2) = outer, inner
    degree = max(len(p1), len(q1)) - 1
    top, bottom = [F(0)], [F(0)]
    for k in range(degree + 1):
        term = [F(1)]
        for _ in range(k):
            term = poly_mul(term, p2)
        for _ in range(degree - k):
            term = poly_mul(term, q2)
        if k < len(p1):
            top = poly_add(top, [p1[k] * x for x in term])
        if k < len(q1):
            bottom = poly_add(bottom, [q1[k] * x for x in term])
    return trim(top), trim(bottom)


def mod_trim(p):
    while p and p[-1] == 0:
        p.pop()
    return p


def mod_rem(a, b, p):
    a = a[:]
    inverse = pow(b[-1], p - 2, p)
    while len(a) >= len(b) and a:
        factor, shift = a[-1] * inverse % p, len(a) - len(b)
        for i, y in enumerate(b):
            a[shift + i] = (a[shift + i] - factor * y) % p
        mod_trim(a)
    return a


def mod_mulmod(a, b, f, p):
    out = [0] * (len(a) + len(b) - 1) if a and b else []
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] = (out[i + j] + x * y) % p
    return mod_rem(mod_trim(out), f, p)


def irreducible_mod(coefficients, p: int) -> bool:
    """Ben-Or's test: f of degree N is irreducible mod p iff gcd(x^(p^i) - x, f) = 1 for every
    i <= N/2; irreducibility mod p implies irreducibility over Q when p keeps the degree."""
    if coefficients[-1] % p == 0:
        return False
    inverse = pow(coefficients[-1] % p, p - 2, p)
    f = [c * inverse % p for c in coefficients]
    power = [0, 1]
    for _ in range((len(f) - 1) // 2):
        result, base, e = [1], mod_rem(power, f, p), p
        while e:
            if e & 1:
                result = mod_mulmod(result, base, f, p)
            base, e = mod_mulmod(base, base, f, p), e >> 1
        power = result
        a, b = f[:], mod_trim([(power[i] if i < len(power) else 0) - (i == 1)
                               for i in range(max(len(power), 2))])
        a, b = [x % p for x in a], [x % p for x in b]
        mod_trim(b)
        while b:
            a, b = b, mod_rem(a, b, p)
        if len(a) > 1:
            return False
    return True


def part_table() -> None:
    # Degree-2 concave maps a y + b - c/(y + d): a cycle of k of them has a holonomy of degree
    # 2^k and, for these coefficients, an irreducible fixed-point polynomial of degree 2^k.
    params = [(F(1, 2), F(3), F(1), F(1)), (F(2, 3), F(2), F(1), F(2)),
              (F(1, 2), F(5, 2), F(2), F(3)), (F(3, 4), F(1), F(1, 2), F(1)),
              (F(1, 3), F(4), F(3), F(2))]
    primes = [p for p in range(3, 60000) if all(p % q for q in range(2, math.isqrt(p) + 1))]
    h = ([F(0), F(1)], [F(1)])
    rows = []
    for k, (a, b, c, d) in enumerate(params, start=1):
        if not (a > 0 and c > 0 and d > 0 and c / d <= b):
            fail("degree-2 example: a map is not concave, increasing and nonnegative at 0")
        h = compose_rational(([b * d - c, a * d + b, a], [d, F(1)]), h)
        top, bottom = h
        fixed = trim(poly_add(top, [F(0)] + [-x for x in bottom]))
        scale = math.lcm(*(x.denominator for x in fixed))
        integers = [int(x * scale) for x in fixed]
        g = math.gcd(*integers)
        integers = [x // g for x in integers]
        if max(len(top), len(bottom)) - 1 != 2 ** k or len(integers) - 1 != 2 ** k:
            fail(f"degree-2 example: degree is not 2^{k}")
        witness = next((p for p in primes if irreducible_mod(integers, p)), None)
        if witness is None:
            fail(f"degree-2 example: no irreducibility certificate for k = {k}")
        y = 0.0  # The positive fixed point around the cycle, by Kleene iteration in floats.
        for _ in range(4000):
            for a2, b2, c2, d2 in params[:k]:
                y = float(a2) * y + float(b2) - float(c2) / (y + float(d2))
        if abs(sum(float(x) * y ** i for i, x in enumerate(integers))) > 1e-9 * sum(
                abs(float(x)) * y ** i for i, x in enumerate(integers)):
            fail(f"degree-2 example: the cycle's fixed point is not a root for k = {k}")
        rows.append(f"k={k}: degree {2 ** k}, irreducible mod {witness}")
    # Proposition Q': k - 1 copies of f(y) = y(y + 5)/(2y + 1), then
    # g(y) = (y^2 + 4y + 2)/(5(y + 1)).
    # Modulo 5 the fixed-point polynomial is a unit times 2(y + 1)^n - y^n with n = 2^k, which is
    # irreducible because T^n - 2 is.
    f_map, g_map = (F(1, 2), F(9, 4), F(9, 8), F(1, 2)), (F(1, 5), F(3, 5), F(1, 5), F(1))
    if not all(a > 0 and c > 0 and d > 0 and c / d <= b for a, b, c, d in (f_map, g_map)):
        fail("Proposition Q': a map is not concave, increasing and nonnegative at 0")
    for k in range(1, 8):
        n = 2 ** k
        h = ([F(0), F(1)], [F(1)])
        for a, b, c, d in [f_map] * (k - 1) + [g_map]:
            h = compose_rational(([b * d - c, a * d + b, a], [d, F(1)]), h)
        fixed = trim(poly_add(h[0], [F(0)] + [-x for x in h[1]]))
        scale = math.lcm(*(x.denominator for x in fixed))
        integers = [int(x * scale) for x in fixed]
        g = math.gcd(*integers)
        integers = [x // g for x in integers]
        if len(integers) - 1 != n or integers[-1] % 5 == 0:
            fail(f"Proposition Q': degree is not 2^{k} modulo 5")
        target = [(2 * math.comb(n, i) - (i == n)) % 5 for i in range(n + 1)]
        unit = integers[-1] % 5
        if any((x - unit * t) % 5 for x, t in zip(integers, target)):
            fail(f"Proposition Q': the reduction mod 5 is not 2(y + 1)^n - y^n for k = {k}")
        if not irreducible_mod(integers, 5):
            fail(f"Proposition Q': not irreducible mod 5 for k = {k}")
        y = 0.0
        for _ in range(4000):
            for a2, b2, c2, d2 in [f_map] * (k - 1) + [g_map]:
                y = float(a2) * y + float(b2) - float(c2) / (y + float(d2))
        if abs(sum(float(x) * y ** i for i, x in enumerate(integers))) > 1e-9 * sum(
                abs(float(x)) * y ** i for i, x in enumerate(integers)):
            fail(f"Proposition Q': the cycle's fixed point is not a root for k = {k}")
    for j in range(8):
        if not irreducible_mod([-2] + [0] * (2 ** j - 1) + [1], 5):
            fail(f"T^(2^{j}) - 2 is not irreducible mod 5")
        if j >= 1 and irreducible_mod([-4] + [0] * (2 ** j - 1) + [1], 5):
            fail(f"broken variant: T^(2^{j}) - 4 passed as irreducible mod 5")
    rows.append("Proposition Q' k<=7: degree 2^k, reduction 2(y+1)^n-y^n irreducible mod 5")
    # Monomials: the loop x >= 2 x^(1 - 2^-L) with floor 1 has x* = 2^(2^L).
    for L in (3, 5, 8, 12):
        p = 1 - F(1, 2 ** L)
        if 1 + 2 ** L * p != 2 ** L:  # log2 of 2 (x*)^p equals log2 x*.
            fail("monomial example: 2^(2^L) is not fixed")
        level = F(0)  # Kleene iteration from the floor, in base-2 logarithms.
        for _ in range(60):
            level = max(F(0), 1 + p * level)
        if level != 2 ** L * (1 - p ** 60):
            fail("monomial example: Kleene iterates do not approach 2^L from below")
        rows.append(f"L={L}: input {bits(p)} bits, x* = 2^{2 ** L} has {2 ** L + 1} bits")
    print("Family table: " + "; ".join(rows) + ".")


# --- Examples and scaling ------------------------------------------------------------------


def part_examples() -> None:
    expected = {
        "reservoirs": ["2", "7/2", "10/3", "16/3"],
        "better of two sensors": ["-1/4 + 1/4*sqrt(17)", "1/4 + 1/4*sqrt(17)",
                                  "12/19 + 2/19*sqrt(17)"],
        "two-regime regrowth": ["11/9 + 1/9*sqrt(265)", "1"],
        "single-source designer": ["4", "6", "5"],
    }
    for name, request in EXAMPLES.items():
        got = [v["exact"] for v in run_request(request)["values"].values()]
        if got != expected[name]:
            fail(f"example {name} gives {got}")
        if "min_vertices" not in request:
            net = network_from_json(request)
            if not substitution_holds(net, solve(net).values):
                fail(f"example {name} is not a fixed point")
    print("Examples give their stated values.")


def part_scaling(rng) -> None:
    print("Operation counts on larger piecewise-linear networks, m = 3n:")
    for n, most in ((8, 4), (12, 4), (16, 6), (24, 6)):
        worst_calls = worst_comparisons = bound = 0
        for _ in range(4):
            arcs = []
            for _ in range(3 * n):
                lines = [(rq(rng, 0, 8), rq(rng, 0, 8)) for _ in range(rng.randint(1, most))]
                if rng.random() < 0.4:
                    lines.append((F(0), rq(rng, 1, 30)))
                arcs.append((rng.randrange(n), rng.randrange(n), lines))
            net = pl_network(n, arcs, [F(0) if rng.random() < 0.6 else rq(rng, 1, 6, 3)
                                       for _ in range(n)])
            stats = FamilyStats()
            x = solve(net, stats).values
            if not substitution_holds(net, x):
                fail("scaling: B(x*) != x*")
            reduced, kept = reduce_positive(net)
            if kept:
                worst_calls = max(worst_calls, -(-stats.oracle_calls // len(kept)))
                bound = max(bound, comparison_bound(reduced))
            worst_comparisons = max(worst_comparisons, stats.most_comparisons)
        print(f"  n = {n:2d}, up to {most} pieces: at most {worst_calls} oracle calls and "
              f"{worst_comparisons} comparisons per vertex, bound {bound}")


def main() -> None:
    quick = "--quick" in sys.argv
    rng = random.Random(20261128)
    start = time.time()
    part_examples()
    part_pl(rng, quick)
    part_mutants(rng, quick)
    part_closure(rng, quick)
    part_mobius_families(rng, quick)
    part_mixed(rng, quick)
    part_line(rng, quick)
    part_table()
    if "--scaling" in sys.argv:
        part_scaling(rng)
    print(f"All checks passed in {time.time() - start:.1f} s.")


if __name__ == "__main__":
    main()
