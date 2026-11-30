#!/usr/bin/env python3
"""Check the inequalities behind the greedy jump bound (Theorem 4 of lasso-selection.md).

A jump count polynomial in n and m cannot be tested at fixed size, so this checks the inequalities
the proof rests on, along actual runs of the greedy rule of lasso_selection.py.

- Prescribed families: four rational families on two vertices in which the greedy rule visits 14
  thresholds one by one, every return sharing one nonlinear edge. Along each run, the loss at
  the common reference level and the edge charge obey the block inequalities, and in the
  near-unit regime every threshold lies within a constant factor of B/|A|, |A|/C or sqrt(B/C).
- Random ladders: the same construction with random step sizes and growth, chains of up to four
  vertices and random detours, checked against a general layered implementation of the proof's
  quantities in 110-digit decimals. Along every run: the slopes s_i do not increase and the step
  inequalities F_i/s_i <= z_{i+1} - z_i <= (F_i - F_{i+1})/s_{i+1} hold. For every block of
  tests i..j (j >= i + 2) under condition (i) or (ii) of the block lemma: F_{i+1}/2 <= D_i <=
  5 F_{i+1}; sum w delta <= D_i <= 4 sum w delta over the layered edges of W_i; and the suffix
  derivative w of a layered edge does not decrease when the edge recurs in the block.

usage: python3 lasso_selection_check_greedy.py [--quick]
"""

from __future__ import annotations

import math
import sys
import time
from decimal import Decimal, getcontext
from fractions import Fraction as Q
from random import Random

import lasso_selection as ls
from max_coupled_networks import INF, Mobius, Surd, compare
from strongly_polynomial_networks import Edge, Network

getcontext().prec = 110
IDENTITY = Mobius.make(1, 0, 0, 1)
TOLERANCE = Decimal(10) ** -50


# --- Prescribed families ------------------------------------------------------------------------

def value(h, x):
    return (h.a * x + h.b) / (h.c * x + h.d)


def derivative_in_chart(h, x):
    """Derivative of -1/h(-1/z) at z = -1/x."""
    return (h.a * h.d - h.b * h.c) / (h.a + h.b / x) ** 2


def ladder_maps(k, rho, delta0, growth, octave):
    """Map i contracts, in z = -1/x, toward the level r_i with slope 1 - rho^i delta0."""
    maps, levels = [], []
    for i in range(1, k + 1):
        drop = rho ** i * delta0
        if octave:
            # Conjugate the affine map (1 - drop) x + drop r by x / (1 - x/8).
            r = 2 - (1 / growth) ** i
            a, b, scale = 1 - drop, drop * r, Q(1, 8)
            raw = (a + scale * b, b, scale * (1 - a - scale * b), 1 - scale * b)
            levels.append(r / (1 - scale * r))
        else:
            # In -1/x the map is (1 - drop) z - drop / r; translating x by -1/8 gives it a
            # positive intercept.
            r, shift = growth ** i, Q(1, 8)
            a, c = 1 / (1 - drop), drop / ((1 - drop) * r)
            raw = (a - shift * c, (a - 1) * shift - c * shift * shift, c, 1 + c * shift)
            levels.append(r - shift)
        maps.append(Mobius.make(*raw))
    return maps, levels


def shared_suffix(maps):
    """A nonlinear edge S with S^-1 h nonnegative for every map h, and those prefixes."""
    eta = min([Q(1, 4)] + [v for h in maps for v in (h.a / h.c, h.b / h.d, h.c / h.a, h.d / h.b)
                           if v > 0]) / 2
    prefixes = [Mobius.make(h.a - eta * h.c, h.b - eta * h.d, h.c - eta * h.a, h.d - eta * h.b)
                for h in maps]
    return Mobius.make(1, eta, eta, 1), prefixes


def family(kind, size):
    small = kind.startswith("small")
    maps, levels = ladder_maps(size, Q(99, 100), Q(1, 4096) if small else Q(1, 4), Q(256),
                               kind.endswith("octave"))
    suffix, prefixes = shared_suffix(maps)
    edges = [Edge(0, 1, prefix, str(i)) for i, prefix in enumerate(prefixes)]
    edges.append(Edge(1, 0, suffix, "shared suffix"))
    return Network(["base", "middle"], edges, [Q(1), Q(0)]), levels


def check_family(kind):
    """The prescribed run, its block inequalities, and the near-unit root scales."""
    net, levels = family(kind, 14)
    t, steps = Q(1, 2), []
    suffix = net.edges[-1].mapping
    for i, r in enumerate(levels):
        image, walk = ls.best_walk(net, 0, Surd(t))
        assert walk.indices() == [i, len(levels)]
        assert walk.level() == Surd(r) and image.p > t
        s = 1 - derivative_in_chart(walk.raw, t)
        f = 1 / t - 1 / image.p
        steps.append((t, s, f, walk.raw))
        t = r
    assert ls.best_walk(net, 0, Surd(t))[0] == Surd(t)
    assert ls.greedy_cycle_threshold(net, 0).level() == Surd(levels[-1])
    n = len(net.vertices)
    checks = 0
    for i in range(1, len(steps)):
        t, s, f, h = steps[i]
        prefix = net.edges[i].mapping
        x = value(prefix, t)
        for j in range(i + 2, len(steps)):
            r, slope, excess, _ = steps[j]
            if s > 2 * slope:
                continue
            if r > 2 * t and (t < 256 * n * levels[0] or slope < Q(1, 16 * n)):
                continue
            reference_mid = max(value(e.mapping, r) for e in net.edges[:-1])
            gap = (1 / value(h, r) - 1 / r) + excess
            assert steps[i + 1][2] / 2 <= gap <= 5 * steps[i + 1][2]
            slack = 1 / value(prefix, r) - 1 / reference_mid
            contribution = derivative_in_chart(suffix, x) * slack
            assert contribution <= gap <= 4 * contribution
            checks += 1

    def linear(h, x):
        return n * h.b <= h.a * x and n * h.c * x <= h.d

    def signature(q):
        mid = max(value(e.mapping, q) for e in net.edges[:-1])
        return [linear(e.mapping, q) for e in net.edges[:-1]], linear(suffix, mid)

    scale_checks = 0
    for i in range(1, len(steps)):
        t, s, _, _ = steps[i]
        r = levels[i]
        if s >= Q(1, 16 * n):
            continue
        at_start = signature(t)
        assert at_start[0][i] and at_start[1]
        if signature(r) != at_start:
            continue
        p = max(e.mapping.a / e.mapping.d
                for e, live in zip(net.edges[:-1], at_start[0]) if live)
        h = net.edges[i].mapping
        b_sum = h.b / h.a + suffix.b / (suffix.a * p)
        c_sum = h.c / h.d + suffix.c * p / suffix.d
        product = h.a / h.d * (suffix.a / suffix.d)
        # On [1/2, 2], |product - 1| and |log(product)| differ by at most a factor two.
        assert Q(1, 2) <= product <= 2
        a_abs = abs(product - 1)
        assert ((a_abs and b_sum / (256 * a_abs) <= r <= 256 * b_sum / a_abs) or
                (a_abs and c_sum and a_abs / (256 * c_sum) <= r <= 256 * a_abs / c_sum) or
                (b_sum and c_sum and b_sum / (256 ** 2 * c_sum) <= r * r
                 <= 256 ** 2 * b_sum / c_sum))
        scale_checks += 1
    return len(levels), checks, scale_checks


# --- Random ladders against a general layered implementation ------------------------------------

def dec(x):
    def frac(f):
        return Decimal(f.numerator) / Decimal(f.denominator)
    return frac(x.p) + frac(x.q) * frac(x.r).sqrt() if isinstance(x, Surd) else frac(Q(x))


def evaluate(m, y):
    a, b, c, d = (dec(v) for v in (m.a, m.b, m.c, m.d))
    return (a * y + b) / (c * y + d)


def compose(maps):
    """The matrix of the composite, first map applied first."""
    a, b, c, d = Q(1), Q(0), Q(0), Q(1)
    for m in maps:
        a, b, c, d = (m.a * a + m.b * c, m.a * b + m.b * d, m.c * a + m.d * c,
                      m.c * b + m.d * d)
    return a, b, c, d


def chart_slope(matrix, y):
    """Derivative of -1/h(-1/z) at z = -1/y, for the map h of `matrix`."""
    a, b, c, d = (dec(v) for v in matrix)
    return (a * d - b * c) / (a + b / y) ** 2


def layered(net, base, t):
    """Best prefix values Y[k][v] over k layers of nonconstant edges and waits."""
    labels = [{base: t}]
    for _ in net.vertices:
        nxt = dict(labels[-1])
        for e in net.edges:
            m = e.mapping
            if m.a * m.d == m.b * m.c or e.source not in labels[-1]:
                continue
            y = evaluate(m, labels[-1][e.source])
            if e.target not in nxt or y > nxt[e.target]:
                nxt[e.target] = y
        labels.append(nxt)
    return labels


def greedy_run(net, base):
    """The levels and selected closed walks of the greedy rule from its rational start."""
    height = 2
    for e in net.edges:
        entries = (e.mapping.a, e.mapping.b, e.mapping.c, e.mapping.d)
        scale = math.lcm(*(v.denominator for v in entries))
        height = max(height, *(int(v * scale) for v in entries))
    point = Surd(Q(1, 4 * (2 * height) ** len(net.vertices) + 2))
    walks, levels = [], []
    while True:
        image, walk = ls.best_walk(net, base, point)
        if compare(image, point) <= 0:
            break
        walks.append(walk.indices())
        levels.append(point)
        point = walk.level()
        if point is INF:
            break
    if walks:
        assert walks[-1] == ls.greedy_cycle_threshold(net, base).indices()
    return walks, levels


def dyadic(x):
    return math.floor(math.log2(float(x)))


def layered_path(net, base, walk):
    """The walk's edges followed by waits at the base: (layer, edge or None, source, target)."""
    steps = [(k, e, net.edges[e].source, net.edges[e].target) for k, e in enumerate(walk)]
    return steps + [(k, None, base, base) for k in range(len(walk), len(net.vertices))]


def edge_terms(net, path, at_reference, at_test):
    """(layered edge, slack at the reference level, suffix derivative at the test level)."""
    out = []
    for position, (k, e, u, v) in enumerate(path):
        mapping = IDENTITY if e is None else net.edges[e].mapping
        slack = -1 / at_reference[k + 1][v] + 1 / evaluate(mapping, at_reference[k][u])
        suffix = compose([IDENTITY if x is None else net.edges[x].mapping
                          for _, x, _, _ in path[position + 1:]])
        out.append(((k, e, u), slack, chart_slope(suffix, at_test[k + 1][v])))
    return out


def check_run(net, base, counts):
    n = len(net.vertices)
    walks, levels = greedy_run(net, base)
    counts["longest run"] = max(counts["longest run"], len(walks))
    if len(walks) < 4:
        return
    t = [dec(x) for x in levels]
    prefix_values = [layered(net, base, x) for x in t]
    best = [prefix_values[i][n][base] for i in range(len(t))]
    excess = [1 / t[i] - 1 / best[i] for i in range(len(t))]
    raws = [compose([net.edges[e].mapping for e in walk]) for walk in walks]
    slope = [1 - chart_slope(raws[i], t[i]) for i in range(len(t))]
    for i in range(1, len(t) - 1):     # The first jump is discarded, as in the proof.
        step = 1 / t[i] - 1 / t[i + 1]
        assert slope[i + 1] <= slope[i] * (1 + TOLERANCE), "the slopes increase"
        assert excess[i] / slope[i] <= step * (1 + TOLERANCE), "step, lower"
        assert step <= (excess[i] - excess[i + 1]) / slope[i + 1] * (1 + TOLERANCE), "step, upper"
        counts["steps"] += 1
    for j in range(3, len(t)):
        for i in range(1, j - 1):
            block = range(i, j + 1)
            if len({dyadic(slope[k]) for k in block}) != 1:
                continue
            case_i = len({dyadic(t[k]) for k in block}) == 1
            case_ii = all(t[k] >= 256 * n * t[1] and slope[k] >= Decimal(1) / (16 * n)
                          for k in block)
            if not (case_i or case_ii):
                continue
            loss = 1 / evaluate(Mobius.make(*raws[i]), t[j]) - 1 / best[j]
            assert excess[i + 1] / 2 <= loss * (1 + TOLERANCE), "loss, lower"
            assert loss <= 5 * excess[i + 1] * (1 + TOLERANCE), "loss, upper"
            terms = edge_terms(net, layered_path(net, base, walks[i]), prefix_values[j],
                               prefix_values[i])
            charge = sum(w * slack for _, slack, w in terms)
            assert all(slack >= -TOLERANCE for _, slack, _ in terms), "negative slack"
            assert charge <= loss * (1 + TOLERANCE) and loss <= 4 * charge * (1 + TOLERANCE), \
                "edge charge"
            first = {edge: w for edge, _, w in terms}
            for k in range(i + 1, j + 1):
                later = edge_terms(net, layered_path(net, base, walks[k]), prefix_values[j],
                                   prefix_values[k])
                for edge, _, w in later:
                    if edge in first:
                        assert w >= first[edge] * (1 - TOLERANCE), "suffix derivative decreased"
                        counts["recurrences"] += 1
            counts["blocks (ii)" if case_ii and not case_i else "blocks (i)"] += 1


def random_ladder(rng):
    maps, _ = ladder_maps(rng.randint(5, 16), rng.choice([Q(1, 2), Q(9, 10), Q(99, 100)]),
                          rng.choice([Q(1, 4), Q(1, 64), Q(1, 4096)]),
                          rng.choice([Q(2), Q(16), Q(256)]), rng.random() < 0.5)
    suffix, prefixes = shared_suffix(maps)
    n = 2 + rng.randint(0, 2)
    edges = [Edge(0, 1, prefix, str(i)) for i, prefix in enumerate(prefixes)
             if prefix.a * prefix.d > prefix.b * prefix.c]
    chain = list(range(1, n)) + [0]
    for u, v in zip(chain, chain[1:]):
        near_identity = Mobius.make(1, Q(rng.randint(0, 2), 1000), Q(rng.randint(0, 2), 1000), 1)
        edges.append(Edge(u, v, suffix if v == 0 else near_identity, f"chain {u}"))
    for _ in range(rng.randint(0, 3)):
        while True:
            a, b, c, d = (Q(rng.randint(0, 9), rng.randint(1, 9)) for _ in range(4))
            if a * d > b * c:
                break
        edges.append(Edge(rng.randrange(n), rng.randrange(n), Mobius.make(a, b, c, d),
                          f"detour {len(edges)}"))
    return Network(list(range(n)), edges, [Q(0)] * n)


def main() -> int:
    quick = "--quick" in sys.argv
    start = time.time()
    failures = []
    for kind in ("octave", "large", "small", "small-octave"):
        try:
            jumps, checks, scales = check_family(kind)
            print(f"{kind}: {jumps} prescribed jumps, {checks} block inequalities, "
                  f"{scales} root-scale checks")
        except AssertionError as error:
            failures.append((kind, str(error)))
    counts = {"longest run": 0, "steps": 0, "blocks (i)": 0, "blocks (ii)": 0, "recurrences": 0}
    rng = Random(77)
    ladders = 150 if quick else 600
    for _ in range(ladders):
        net = random_ladder(rng)
        try:
            check_run(net, 0, counts)
        except AssertionError as error:
            failures.append(("ladder", str(error), [(e.source, e.target, e.mapping)
                                                    for e in net.edges]))
    print(f"{ladders} random ladders (runs of up to {counts['longest run']} jumps): "
          f"{counts['steps']} step inequalities; {counts['blocks (i)']} blocks under (i) and "
          f"{counts['blocks (ii)']} under (ii) alone obey the loss and edge-charge bounds; "
          f"{counts['recurrences']} recurring edges keep their suffix derivative.")
    for failure in failures[:10]:
        print("FAILURE", failure)
    print(f"All checks passed in {time.time() - start:.1f} s." if not failures
          else f"FAILURES: {len(failures)}")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
