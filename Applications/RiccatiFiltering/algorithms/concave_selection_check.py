#!/usr/bin/env python3
"""Independent check of concave_selection.py and of the theorems of concave-selection.md.

Every finite fixed point of each random network is found without the solver: every policy (a
floor or one incoming edge per vertex) is enumerated, each policy cycle's composite is solved
for all its fixed points by bracketing, cross-checked by a dense logarithmic sign scan, refined
by Newton's method in 50-digit decimals, propagated along the trees and kept when it satisfies
the full Bellman equation to 1e-40 (relative). Each point is classified without the zero-set
theorem: by the one-sided slope products of all simple cycles of edges tight at it, and by
simulation in deviation coordinates (x = y + d evaluated without cancellation), with an
occasional direct simulation in decimals. The checker compares the solver's least fixed point,
greatest finite fixed point, generators, listed fixed points and classes with these, checks the
lemmas (multiplier bound, zero-set structure, Corollary 4), the selection theorem, the bound on
the number of fixed points, global attraction or unbounded orbits from random positive starts,
and the algebraic decay at gain exactly one. Three broken variants of the solver must be caught.
Exits non-zero on any mismatch.

Usage: python3 concave_selection_check.py [--quick] [--count N] [--workers W] [--seed S]
"""

from __future__ import annotations

import argparse
import collections
import itertools
import json
import math
import multiprocessing as mp
import os
import random
import sys
import time
import traceback
from decimal import Decimal as D
from fractions import Fraction as Fr

import concave_selection as cs
from concave_selection import (INF, Affine, Exp, Hill, Log, Mobius, PiecewiseLinear, Sqrt,
                               dec)

TOL_FIX = D(10) ** -40      # Bellman residual of an enumerated point (relative)
TOL_TIGHT = D(10) ** -35    # tightness (relative)
TOL_DEDUP = D(10) ** -30    # two points are the same
TOL_ONE = D(10) ** -30      # a decimal product equal to 1
NAMES = {"stable": "exponentially stable", "degenerate": "gain one", "unstable": "unstable"}


# ------------------------------------------------------------------------------- networks

def make_net(n, floors, triples, label=""):
    edges = [cs.Edge(u, v, m, f"e{k}") for k, (u, v, m) in enumerate(triples)]
    net = cs.Net([f"v{i}" for i in range(n)], floors, edges)
    net.label = label
    return net


def bellman_float(net, x):
    out = list(net.ff)
    for e in net.edges:
        value = e.mapping.f(x[e.source])
        if value > out[e.target]:
            out[e.target] = value
    return out


def describe(net):
    return net.to_json()


# --------------------------------------------------------------------- cycles and products

def simple_cycles(n, arcs):
    """arcs: (u, v, payload). Vertex-simple cycles as lists of arc positions, each once."""
    out = []
    by_source = [[] for _ in range(n)]
    for k, (u, _, _) in enumerate(arcs):
        by_source[u].append(k)
    for s in range(n):
        stack = [(s, [], frozenset([s]))]
        while stack:
            w, path, seen = stack.pop()
            for k in by_source[w]:
                t = arcs[k][1]
                if t == s:
                    out.append(path + [k])
                elif t > s and t not in seen:
                    stack.append((t, path + [k], seen | {t}))
    return out


def gain_prod(gs):
    """Exact product of slopes at 0 (Fractions or INF); a zero factor wins (zero map)."""
    if any(g == 0 for g in gs):
        return Fr(0)
    if any(g == INF for g in gs):
        return INF
    p = Fr(1)
    for g in gs:
        p *= g
    return p


def cmp1(p):
    """Compare a product (Fraction, INF or Decimal) with 1."""
    if p == INF:
        return 1
    if isinstance(p, Fr):
        return (p > 1) - (p < 1)
    if abs(p - 1) <= TOL_ONE:
        return 0
    return 1 if p > 1 else -1


# ----------------------------------------------------------- fixed points of a cycle composite

class CycleInfo:
    ray = False


def bisect(g, lo, hi):
    glo = g(lo)
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        if mid in (lo, hi):
            break
        gm = g(mid)
        if (gm > 0) == (glo > 0):
            lo, glo = mid, gm
        else:
            hi = mid
    return 0.5 * (lo + hi)


def cycle_roots(net, edge_ids, stats, fails):
    """All fixed points in [0, oo) of the composite h of the given edges (a closed walk from its
    base), in floats and refined in decimals; or a ray (identity near 0)."""
    maps = [net.edges[k].mapping for k in edge_ids]
    info = CycleInfo()

    def h(x):
        for m in maps:
            x = m.f(x)
        return x

    def hD(x):
        for m in maps:
            x = m.fD(x)
        return x

    def hpD(x):
        d = D(1)
        for m in maps:
            d *= m.dRD(x)
            x = m.fD(x)
        return d

    zero = True
    for m in maps:  # exact: does h fix 0?
        if m.zero_map:
            zero = True
        elif not (zero and m.zero_pres):
            zero = False
    s_inf = Fr(1)
    for m in maps:
        s_inf *= m.asym
    roots = []
    if zero:
        roots.append(0.0)
        g0 = Fr(0) if any(m.zero_map for m in maps) else gain_prod([m.slope0 for m in maps])
        c = cmp1(g0)
        if c == 0:
            if all(m.init_linear for m in maps):
                info.ray = True
                return None, None, info
            stats["cycle composites tangent to the identity at 0"] += 1
        if c > 0 and s_inf < 1:  # exactly one positive root: h > id before it, < after
            top = 1.0
            while h(top) - top >= 0:
                top *= 2
                if top > 1e200:
                    raise RuntimeError("no upper bracket")
            lo = top
            for _ in range(1100):
                if h(lo) - lo > 0:
                    break
                lo /= 2
            else:
                raise RuntimeError("no lower bracket")
            roots.append(bisect(lambda t: h(t) - t, lo, min(2 * lo, top)))
    elif s_inf < 1:
        top = max(1.0, 2 * h(0.0))
        while h(top) - top >= 0:
            top *= 2
            if top > 1e200:
                raise RuntimeError("no upper bracket")
        roots.append(bisect(lambda t: h(t) - t, 0.0, top))
    positive = [r for r in roots if r > 0]
    if positive or s_inf < 1:  # independent cross-check: dense sign scan of h - id
        top = 4 * max([1.0] + positive)
        xs = [top * 10 ** (-14 + 14 * i / 1999) for i in range(2000)]
        signs = [h(t) - t for t in xs]
        changes = sum(1 for a, b in zip(signs, signs[1:]) if (a > 0) != (b > 0) and a and b)
        if changes != len([r for r in positive if r > top * 1e-14]):
            fails.append(("sign scan disagrees with bracketing", [str(m) for m in maps]))
        else:
            stats["sign scans agreeing with bracketing"] += 1
    rootsD = []
    for r in roots:
        if r == 0.0:
            rootsD.append(D(0))
            continue
        xD = D(repr(r))
        for _ in range(60):
            gp = hpD(xD) - 1
            if gp >= 0:
                raise RuntimeError("nonnegative slope of h - id at a positive root")
            step = (hD(xD) - xD) / gp
            xD -= step
            if abs(step) <= D(10) ** -46 * max(D(1), xD):
                break
        if abs(hD(xD) - xD) > D(10) ** -44 * max(D(1), xD):
            fails.append(("Newton residual large", [str(m) for m in maps], str(xD)))
        rootsD.append(xD)
    return roots, rootsD, info


def enumerate_fixed_points(net, stats, fails):
    """All finite fixed points by policy enumeration, or ray=True."""
    n = net.n
    options = [[-1] + net.incoming[v] for v in range(n)]
    cache = {}
    found = []
    count = 0
    for policy in itertools.product(*options):
        count += 1
        pred = [None if policy[v] == -1 else net.edges[policy[v]].source for v in range(n)]
        state = [0] * n
        cycles = []
        for s in range(n):
            if state[s]:
                continue
            path, w = [], s
            while w is not None and state[w] == 0:
                state[w] = 1
                path.append(w)
                w = pred[w]
            if w is not None and state[w] == 1:
                cycles.append(path[path.index(w):])
            for q in path:
                state[q] = 2
        data, dead = [], False
        for cycle in cycles:
            base = min(cycle)
            forward, w = [], base
            while True:
                nxt = [q for q in cycle if pred[q] == w][0]
                forward.append(policy[nxt])
                w = nxt
                if w == base:
                    break
            key = tuple(forward)
            if key not in cache:
                cache[key] = cycle_roots(net, forward, stats, fails)
            rf, rD, info = cache[key]
            if info.ray:
                return None, True
            if not rf:
                dead = True
                break
            data.append((base, forward, rf, rD))
        if dead:
            continue
        for choice in itertools.product(*[range(len(c[2])) for c in data]):
            x = [None] * n
            for (base, forward, rf, _), ci in zip(data, choice):
                x[base] = value = rf[ci]
                for k in forward[:-1]:
                    value = net.edges[k].mapping.f(value)
                    x[net.edges[k].target] = value

            def value_of(v):
                if x[v] is None:
                    x[v] = (net.ff[v] if policy[v] == -1 else
                            net.edges[policy[v]].mapping.f(value_of(net.edges[policy[v]].source)))
                return x[v]
            for v in range(n):
                value_of(v)
            bx = bellman_float(net, x)
            if all(abs(bx[v] - x[v]) <= 1e-9 * max(1.0, abs(x[v])) for v in range(n)):
                if not any(all(abs(a - b) <= 1e-8 * max(1.0, abs(a)) for a, b in zip(x, y))
                           for y, _ in found):
                    found.append((x, (policy, data, choice)))
    stats["policies enumerated"] += count
    points = []
    for _, (policy, data, choice) in found:
        xD = [None] * n
        for (base, forward, _, rD), ci in zip(data, choice):
            xD[base] = value = rD[ci]
            for k in forward[:-1]:
                value = net.edges[k].mapping.fD(value)
                xD[net.edges[k].target] = value

        def value_ofD(v):
            if xD[v] is None:
                xD[v] = (net.fD[v] if policy[v] == -1 else
                         net.edges[policy[v]].mapping.fD(value_ofD(net.edges[policy[v]].source)))
            return xD[v]
        for v in range(n):
            value_ofD(v)
        bx = net.bellman(xD)
        if max(abs(bx[v] - xD[v]) / max(D(1), xD[v]) for v in range(n)) > TOL_FIX:
            stats["float candidates failing the decimal check"] += 1
            continue
        if any(deq(xD, y) for y in points):
            continue
        points.append(xD)
    return points, False


def dle(a, b, tol=TOL_DEDUP):
    return all(x <= y + tol * max(D(1), abs(y)) for x, y in zip(a, b))


def deq(a, b, tol=TOL_DEDUP):
    return all(abs(x - y) <= tol * max(D(1), abs(y)) for x, y in zip(a, b))


# ---------------------------------------------------------------------------- classification

def classify(net, y, stats, fails):
    """Class of a finite fixed point from the slope products of its tight simple cycles (right
    slopes; left slopes also tried on cycles through positive values), checking the multiplier
    bound (S2) at every base, Lemma 2, and, separately, the zero-set class from simple cycles."""
    n = net.n
    pos = [v > 0 for v in y]
    tight, fy, min_gap = [], [], None
    for k, e in enumerate(net.edges):
        u, v, m = e.source, e.target, e.mapping
        value = m.fD(y[u])
        fy.append(value)
        gap = (y[v] - value) / max(D(1), y[v])
        if gap < -TOL_TIGHT:
            raise RuntimeError("not a lax section")
        if gap <= TOL_TIGHT:
            tight.append(k)
        else:
            min_gap = gap if min_gap is None else min(min_gap, gap)
    arcs = []
    for k in tight:
        e = net.edges[k]
        if not pos[e.source]:
            arcs.append((e.source, e.target, (e.mapping.slope0, None)))
        else:
            arcs.append((e.source, e.target, (e.mapping.dRD(y[e.source]),
                                              e.mapping.dLD(y[e.source]))))
    worst_right = worst_left = -1
    witness = None
    for cycle in simple_cycles(n, arcs):
        vertices = [arcs[k][0] for k in cycle]
        if not any(pos[w] for w in vertices):
            stats["tight simple cycles inside the zero set"] += 1
            c_right = c_left = cmp1(gain_prod([arcs[k][2][0] for k in cycle]))
        elif all(pos[w] for w in vertices):
            stats["tight simple cycles through positive values"] += 1
            p_right = p_left = D(1)
            for k in cycle:
                p_right *= arcs[k][2][0]
                p_left *= arcs[k][2][1]
            c_right, c_left = cmp1(p_right), cmp1(p_left)
            for r in range(len(cycle)):  # S2: multiplier <= 1 - h(0)/p at every base
                rotation = cycle[r:] + cycle[:r]
                base = arcs[rotation[0]][0]
                x = D(0)
                for k in rotation:
                    x = net.edges[tight[k]].mapping.fD(x)
                if p_left > 1 - x / y[base] + D(10) ** -30:
                    fails.append(("multiplier bound S2 violated", describe(net),
                                  [str(t) for t in y]))
                else:
                    stats["multiplier bound S2 checked (cycle, base)"] += 1
        else:  # Lemma 2: a mixed tight cycle has a zero map from a positive value into Z
            if not any(pos[arcs[k][0]] and not pos[arcs[k][1]]
                       and net.edges[tight[k]].mapping.zero_map for k in cycle):
                fails.append(("mixed tight cycle without a zero map", describe(net)))
            c_right = c_left = -1
        if max(c_right, c_left) > max(worst_right, worst_left):
            witness = [tight[k] for k in cycle]
        worst_right, worst_left = max(worst_right, c_right), max(worst_left, c_left)
    cls = ("unstable" if worst_right > 0 else "stable" if max(worst_right, worst_left) < 0
           else "degenerate")
    positive_arcs = []  # Lemma 2(1) on every simple cycle through positive values, tight or not
    for k, e in enumerate(net.edges):
        u, v, m = e.source, e.target, e.mapping
        if pos[u] and pos[v]:
            slope = m.dLD(y[u])
            chord = (fy[k] - m.fD(D(0))) / y[u]
            if slope > chord + D(10) ** -30 or chord > y[v] / y[u] + D(10) ** -30:
                fails.append(("edge slope bound violated", describe(net)))
            positive_arcs.append((u, v, slope))
    for cycle in simple_cycles(n, positive_arcs):
        p = D(1)
        for k in cycle:
            p *= positive_arcs[k][2]
        if p > 1 + D(10) ** -30:
            fails.append(("Lemma 2(1) violated", describe(net)))
        else:
            stats["simple cycles through positive values (all edges) checked"] += 1
    zero_arcs = []
    for k, e in enumerate(net.edges):
        if not pos[e.source] and not pos[e.target]:
            if k not in tight:
                fails.append(("zero-set edge not tight", describe(net)))
            zero_arcs.append((e.source, e.target, e.mapping.slope0))
    worst_zero = -1
    for cycle in simple_cycles(n, zero_arcs):
        worst_zero = max(worst_zero, cmp1(gain_prod([zero_arcs[k][2] for k in cycle])))
    zcls = "unstable" if worst_zero > 0 else "degenerate" if worst_zero == 0 else "stable"
    return {"class": cls, "zclass": zcls, "witness": witness, "tight": tight, "fy": fy,
            "min_gap": min_gap}


# --------------------------------------------------------------------------------- simulation

def deviation_system(net, y, cl):
    tight = set(cl["tight"])
    edges = []
    for k, e in enumerate(net.edges):
        defect = 0.0 if k in tight else float(cl["fy"][k] - y[e.target])
        edges.append((e.source, e.target, defect, e.mapping.delta_at(y[e.source])))
    floors = [0.0 if abs(net.fD[v] - y[v]) <= TOL_TIGHT * max(D(1), y[v]) else
              float(net.fD[v] - y[v]) for v in range(net.n)]
    return edges, floors


def step_deviation(edges, floors, d):
    out = list(floors)
    for u, v, defect, delta in edges:
        value = defect + delta(d[u])
        if value > out[v]:
            out[v] = value
    return out


def simulate_dev(net, y, cl, rng, eps=1e-40, max_sweeps=20000, patterns=6):
    """Fate of perturbations of relative size eps in deviation coordinates: 'stable' if all
    decay, 'unstable' if one escapes or settles away, else 'inconclusive'."""
    n = net.n
    edges, floors = deviation_system(net, y, cl)
    scale = [max(1.0, float(t)) for t in y]
    zero = [t == 0 for t in y]
    pats = [[1] * n, [-1] * n]
    while len(pats) < patterns:
        pats.append([rng.choice((-1, 1)) for _ in range(n)])
    verdicts = []
    for pat in pats:
        d = [eps * scale[v] * (max(p, 0) if zero[v] else p) for v, p in enumerate(pat)]
        if not any(d):
            continue
        fate, norm = "inconclusive", 0.0
        for _ in range(max_sweeps):
            nd = step_deviation(edges, floors, d)
            settled = all(abs(a - b) <= 1e-13 * max(scale[v], abs(a))
                          for v, (a, b) in enumerate(zip(nd, d)))
            d = nd
            norm = max(abs(d[v]) / scale[v] for v in range(n))
            if norm >= 1e6 or (norm >= 1e-3 and settled):
                fate = "escaped"
                break
            if norm <= eps * 1e-12:
                fate = "decayed"
                break
        if fate == "inconclusive" and norm >= 1e-6:
            fate = "escaped"
        verdicts.append(fate)
    if "escaped" in verdicts:
        return "unstable"
    if verdicts and all(v == "decayed" for v in verdicts):
        return "stable"
    return "inconclusive"


def simulate_decimal(net, y, rng, eps=D(10) ** -15, max_sweeps=3000):
    """Direct iteration of x <- B(x) in 50-digit decimals from two perturbations."""
    n = net.n
    scale = [max(D(1), t) for t in y]
    verdicts = []
    for pat in ([1] * n, [rng.choice((-1, 1)) for _ in range(n)]):
        x = [max(D(0), y[v] + eps * scale[v] * pat[v]) for v in range(n)]
        fate, norm = "inconclusive", D(0)
        for _ in range(max_sweeps):
            nx = net.bellman(x)
            settled = all(abs(a - b) <= D(10) ** -30 * max(D(1), abs(a)) for a, b in zip(nx, x))
            x = nx
            norm = max(abs(x[v] - y[v]) / scale[v] for v in range(n))
            if norm >= D(10) ** 6 or (norm >= D(10) ** -3 and settled):
                fate = "escaped"
                break
            if norm <= D(10) ** -35:
                fate = "decayed"
                break
        if fate == "inconclusive" and norm >= D(10) ** -6:
            fate = "escaped"
        verdicts.append(fate)
    if "escaped" in verdicts:
        return "unstable"
    if all(v == "decayed" for v in verdicts):
        return "stable"
    return "inconclusive"


def degenerate_decay(net, y, cl, base, stages=(2500, 10000, 40000)):
    """Norms of a perturbation 1e-3 at the base of a gain-one zero-set walk at the stages."""
    edges, floors = deviation_system(net, y, cl)
    scale = [max(1.0, float(t)) for t in y]
    d = [0.0] * net.n
    d[base] = 1e-3
    out, t = [], 0
    for stage in stages:
        while t < stage:
            d = step_deviation(edges, floors, d)
            t += 1
        out.append(max(abs(d[v]) / scale[v] for v in range(net.n)))
    return out


def orbit_fate(net, x0, target, sweeps=50000):
    """'converged' to a point, 'diverged', or the distances to target at half and full time."""
    x, half = x0, None
    for t in range(sweeps):
        nx = bellman_float(net, x)
        if max(nx) > 1e12:
            return "diverged", None
        if all(abs(a - b) <= 1e-14 * max(1.0, abs(a)) for a, b in zip(nx, x)):
            return "converged", nx
        x = nx
        if t + 1 == sweeps // 2:
            half = list(x)
    return "slow", (half, x)


def distance(x, y):
    return max(abs(a - b) / max(1.0, b) for a, b in zip(x, y))


# ------------------------------------------------------------------------- random networks

def rq(rng, lo, hi, den=12):
    return Fr(rng.randint(math.ceil(lo * den), math.floor(hi * den)), den)


def rand_gain(rng, mode):
    return (rq(rng, 1.25, 4.0, 16) if mode == "grow" else rq(rng, 0.2, 0.8, 16)
            if mode == "decay" else Fr(1))


def make_map(rng, fam, zero_pres, mode="grow"):
    g = rand_gain(rng, mode) if zero_pres else None
    if fam == "sqrt":
        if zero_pres and mode != "one" and rng.random() < 0.15:
            return Sqrt(rq(rng, 0.3, 3), 0, 0)  # infinite gain at 0
        s = rng.choice([Fr(1, 4), Fr(1, 2), Fr(1), Fr(2)])
        return Sqrt(2 * s * g, s, 0) if zero_pres else Sqrt(rq(rng, 0.2, 3), s, rq(rng, 0.1, 2))
    if fam == "exp":
        k = rq(rng, 0.25, 3)
        return Exp(g / k, k, 0) if zero_pres else Exp(rq(rng, 0.2, 4), k, rq(rng, 0.1, 2))
    if fam == "log":
        k = rq(rng, 0.25, 3)
        return Log(g / k, k, 0) if zero_pres else Log(rq(rng, 0.2, 3), k, rq(rng, 0.1, 2))
    if fam in ("hill", "hill1"):
        h = Fr(1) if (fam == "hill1" or mode == "one") else rng.choice(
            [Fr(1, 3), Fr(1, 2), Fr(2, 3), Fr(3, 4), Fr(1)])
        K = rq(rng, 0.3, 3)
        if h == 1 and zero_pres:
            return Hill(g * K, K, 1, 0)
        return Hill(rq(rng, 0.5, 5), K, h, 0 if zero_pres else rq(rng, 0.1, 1.5))
    if fam == "mob":
        if zero_pres:
            return Mobius(g, 0, rq(rng, 0.1, 2), 1)
        a, c, b = rq(rng, 0.2, 3), rq(rng, 0, 2), rq(rng, 0.1, 2)
        return Mobius(a, min(b, a / c) if c > 0 else b, c, 1)
    if fam == "aff":
        if zero_pres:
            return Affine(g, 0)
        return Affine(rq(rng, 0, 0.85) if rng.random() < 0.8 else rq(rng, 1, 2), rq(rng, 0.1, 2))
    if fam == "pl":
        if zero_pres:
            a2, b2 = rq(rng, 0, float(g) * 0.8, 16), rq(rng, 0.1, 3)
            pieces = [(g, Fr(0)), (a2, b2)]
            if rng.random() < 0.4:
                pieces.append((rq(rng, 0, float(a2) * 0.8, 16), b2 + rq(rng, 0.1, 2)))
            return PiecewiseLinear(pieces)
        b1, a1 = rq(rng, 0.1, 2), rq(rng, 0.2, 3)
        return PiecewiseLinear([(a1, b1), (rq(rng, 0, float(a1) * 0.8, 16), b1 + rq(rng, 0.1, 3))])
    raise ValueError(fam)


FAMS = {"mixed": ["sqrt", "exp", "log", "hill", "mob", "aff", "pl"],
        "smooth": ["sqrt", "exp", "log", "hill"], "pl": ["pl", "pl", "aff"], "mobius": ["mob"]}


def gen_random(rng, kind):
    n = rng.randint(2, 5)
    pairs = [(u, v) for u in range(n) for v in range(n)]
    rng.shuffle(pairs)
    p = rng.uniform(0.2, 0.45)
    chosen = [pr for pr in pairs if rng.random() < p][: 2 * n + 1] or [pairs[0]]
    triples = []
    for u, v in chosen:
        zp, fam = rng.random() < 0.55, rng.choice(FAMS[kind])
        mode = rng.choices(["grow", "decay", "one"], [0.55, 0.35, 0.10])[0]
        if mode == "one" and fam not in ("sqrt", "exp", "log", "hill", "mob"):
            mode = "grow"
        triples.append((u, v, make_map(rng, fam, zp, mode)))
    floors = [Fr(0) if rng.random() < 0.6 else rq(rng, 0.1, 2) for _ in range(n)]
    return make_net(n, floors, triples, kind)


def gen_dormant(rng):
    """Weakly linked dormant saturating cycles: many finite fixed points; some uncapped, some
    with gain exactly one."""
    n = rng.randint(3, 5)
    verts = list(range(n))
    rng.shuffle(verts)
    groups, i = [], 0
    while i < n:
        size = 1 if (n - i == 1 or rng.random() < 0.5) else 2
        groups.append(verts[i:i + size])
        i += size
    triples, sat = [], ["sqrt", "exp", "log", "hill", "mob", "pl"]
    for grp in groups:
        r = rng.random()
        mode = "grow" if r < 0.7 else ("decay" if r < 0.8 else "one")
        uncapped = rng.random() < 0.12
        cyc = grp + [grp[0]] if len(grp) > 1 else [grp[0], grp[0]]
        for k in range(len(cyc) - 1):
            u, v = cyc[k], cyc[k + 1]
            if uncapped and k == 0:
                triples.append((u, v, Affine(rand_gain(rng, "grow"), 0)))
                continue
            fam = rng.choice(sat)
            m = mode if k == 0 else ("grow" if mode == "grow" else "decay")
            if m == "one":
                fam = rng.choice(["sqrt", "exp", "log", "hill1", "mob"])
            if m == "decay" and mode == "one":
                m = "one"
            triples.append((u, v, make_map(rng, fam, True, m)))
    for _ in range(rng.randint(1, n)):
        u, v = rng.randrange(n), rng.randrange(n)
        if u == v:
            continue
        if rng.random() < 0.7:
            triples.append((u, v, make_map(rng, rng.choice(sat + ["aff"]), True, "decay")))
        else:
            triples.append((u, v, make_map(rng, rng.choice(sat), False)))
    floors = [Fr(0) if rng.random() < 0.8 else rq(rng, 0.1, 1.5) for _ in range(n)]
    return make_net(n, floors, triples, "dormant")


def gen_plkink(rng):
    """A planted fixed point y with a tight cycle of PL maps whose kinks sit at the cycle values
    (left slope alpha > right slope beta), plus dormant zero-set loops and links."""
    n = rng.randint(2, 5)
    npos = rng.randint(1, n - 1) if n > 2 else 1
    y = [rq(rng, 0.5, 3, 8) if v < npos else Fr(0) for v in range(n)]
    triples = []
    order = list(range(npos))
    rng.shuffle(order)
    cyc = order + [order[0]]
    for k in range(len(cyc) - 1):
        u, v = cyc[k], cyc[k + 1]
        alpha = y[v] / y[u] * rq(rng, 0.3, 0.97, 32)
        beta = alpha * rq(rng, 0, 0.9, 16)
        triples.append((u, v, PiecewiseLinear([(alpha, y[v] - alpha * y[u]),
                                               (beta, y[v] - beta * y[u])])))
    zs = list(range(npos, n))
    for z in zs:
        if rng.random() < 0.8:
            mode = rng.choices(["grow", "decay"], [0.75, 0.25])[0]
            fam = rng.choice(["pl", "sqrt", "exp", "log", "hill", "mob"])
            triples.append((z, z, make_map(rng, fam, True, mode)))
    for _ in range(rng.randint(0, 2)):
        if not zs:
            break
        z, v = rng.choice(zs), rng.randrange(npos)
        b0 = y[v] * rq(rng, 0.2, 1, 8)
        triples.append((z, v, PiecewiseLinear([(rq(rng, 0.2, 2), b0),
                                               (Fr(0), b0 + rq(rng, 0.1, 1))])))
    for _ in range(rng.randint(0, 2)):
        if len(zs) < 2:
            break
        a, b = rng.sample(zs, 2)
        triples.append((a, b, make_map(rng, rng.choice(["pl", "log", "exp"]), True, "decay")))
    floors = [y[v] * rq(rng, 0, 1, 4) if v < npos else Fr(0) for v in range(n)]
    net = make_net(n, floors, triples, "plkink")
    net.planted = y
    return net


def acceptable(net):
    """Reject networks violating NR0 (a simple cycle of edges linear near 0 with gain product
    exactly 1) and networks with a zero-preserving simple cycle of gain product within 6% of 1
    but not 1 (their simulations are slow)."""
    arcs = [(e.source, e.target, e.mapping) for e in net.edges
            if e.mapping.zero_pres and not e.mapping.zero_map]
    for cycle in simple_cycles(net.n, arcs):
        ms = [arcs[k][2] for k in cycle]
        p = gain_prod([m.slope0 for m in ms])
        if p != INF and p != 1 and Fr(94, 100) < p < Fr(106, 100):
            return False
        if p == 1 and all(m.init_linear for m in ms):
            return False
    return True


def generate(seed):
    rng = random.Random(seed)
    for _ in range(1000):
        r = rng.random()
        net = (gen_random(rng, "mixed") if r < 0.28 else gen_dormant(rng) if r < 0.65 else
               gen_random(rng, "smooth") if r < 0.80 else gen_random(rng, "pl") if r < 0.86 else
               gen_plkink(rng) if r < 0.94 else gen_random(rng, "mobius"))
        if acceptable(net):
            return net
    raise RuntimeError("generator failed")


# --------------------------------------------------------------------------------- analysis

def analyse(net, seed, options):
    st = collections.Counter()
    fails = []
    rng = random.Random(seed * 7 + 1)
    st["networks"] += 1
    st[f"networks: {net.label}"] += 1
    pts, ray = enumerate_fixed_points(net, st, fails)
    result = cs.analyze(net)
    if ray:
        st["networks violating NR0 (selection not claimed)"] += 1
        if result.status != "NR0 fails":
            fails.append(("solver missed an NR0 violation", describe(net)))
        return st, fails
    if result.status == "NR0 fails":
        fails.append(("solver reports an NR0 violation that enumeration does not see",
                      describe(net)))
        return st, fails
    if not pts:
        st["networks without a finite fixed point"] += 1
        if result.status != "no finite fixed point":
            fails.append(("solver finds a finite least fixed point, enumeration none",
                          describe(net)))
        return st, fails
    if result.status != "finite":
        fails.append(("solver finds no finite fixed point, enumeration does", describe(net)))
        return st, fails
    k, n = len(pts), net.n
    st[f"networks with {k if k < 4 else '4+'} finite fixed points"] += 1
    least = [p for p in pts if all(dle(p, q) for q in pts)]
    if len(least) != 1:
        fails.append(("no least enumerated point", describe(net)))
        return st, fails
    xs = least[0]
    if not deq(xs, result.least):
        fails.append(("least fixed point differs", describe(net), [str(v) for v in xs],
                      [str(v) for v in result.least]))
    ymax = [max(p[v] for p in pts) for v in range(n)]
    found = [i for i, p in enumerate(pts) if deq(p, ymax)]
    if not found:
        fails.append(("join of the finite fixed points is not one of them", describe(net)))
        return st, fails
    imax = found[0]
    if not deq(result.candidate, ymax):
        fails.append(("greatest finite fixed point differs", describe(net),
                      [str(v) for v in ymax], [str(v) for v in result.candidate]))
    st["greatest finite fixed point = x* joined with seeded raised majorants"] += 1
    for i in range(k):
        for j in range(i + 1, k):
            if not any(deq([max(a, b) for a, b in zip(pts[i], pts[j])], p) for p in pts):
                fails.append(("join of two finite fixed points missing", describe(net)))
    finite_gens = [g for g in result.generators if g.finite]
    for g in finite_gens:  # Theorem T(1): every seed in (0, A_K(c)] gives A_K
        base = net.edges[g.cycle[0]].source
        for seed in (g.seed / 7, g.values[base]):
            lower = list(net.fD)
            lower[base] = max(lower[base], seed)
            if not deq(cs.least_fixed_point(net, lower), g.values):
                fails.append(("another seed gives another raised majorant", describe(net)))
            else:
                st["generators reproduced from another seed"] += 1
        for p in pts:  # Theorem T(2): A_K <= y exactly when y is positive on K
            if dle(g.values, p) != any(p[v] > 0 for v in g.component):
                fails.append(("A_K <= y does not match positivity on K", describe(net)))
    zeros_star = sum(1 for v in xs if v == 0)
    if k > 2 ** len(finite_gens) or k > 2 ** zeros_star:
        fails.append(("more finite fixed points than 2^generators", describe(net)))
    listed = list(cs.finite_fixed_points(net, result))
    if len(listed) != k or not all(any(deq(p, q) for _, q, _ in listed) for p in pts):
        fails.append(("solver's list of finite fixed points differs", describe(net), k,
                      len(listed)))
    else:
        st["solver lists agreeing with enumeration"] += 1
    st["finite fixed points"] += k
    cls = []
    for p in pts:
        c = classify(net, p, st, fails)
        cls.append(c)
        st[f"finite fixed points: {NAMES[c['class']]}"] += 1
        if c["class"] != c["zclass"]:
            fails.append(("Corollary 4: multiplier class differs from zero-set class",
                          describe(net), [str(v) for v in p], c["class"], c["zclass"]))
        zero = [v for v in range(n) if p[v] == 0]
        if cs.zero_set_test(net, zero).status != c["class"]:
            fails.append(("solver zero-set test differs", describe(net), [str(v) for v in p]))
        if cs.multiplier_test(net, p).status != c["class"]:
            fails.append(("solver multiplier test differs", describe(net), [str(v) for v in p]))
        if cs.multiplier_test(net, p, slopes_at_point=False).status != c["class"]:
            st["mutant caught: slopes at 0"] += 1
        if cs.zero_set_test(net, zero, gain_one=False).status != c["class"]:
            st["mutant caught: gain exactly one ignored"] += 1
        for kk in c["tight"]:
            e = net.edges[kk]
            if p[e.source] > 0 and e.mapping.kind == "pl" and \
                    e.mapping.dRD(p[e.source]) != e.mapping.dLD(p[e.source]):
                st["tight edges at a kink"] += 1
    top = cls[imax]["class"]
    st[f"greatest finite fixed point: {NAMES[top]}"] += 1
    if result.zero_set.status != top or result.multiplier.status != top:
        fails.append(("solver class of the greatest point differs", describe(net), top,
                      result.zero_set.status, result.multiplier.status))
    mutant = cs.analyze(net, least_candidate=True)
    if not deq(mutant.candidate, ymax) or mutant.zero_set.status != top:
        st["mutant caught: least fixed point offered"] += 1
    if getattr(net, "planted", None) is not None:
        planted = [dec(q) for q in net.planted]
        if not any(deq(p, planted) for p in pts):
            fails.append(("planted fixed point not enumerated", describe(net)))
    stable = [i for i in range(k) if cls[i]["class"] != "unstable"]
    if stable and stable != [imax]:
        fails.append(("a finite fixed point other than the greatest is not unstable",
                      describe(net)))
    tight_max = set(cls[imax]["tight"])
    for i in range(k):  # activating witness: a cycle in Z(y_i), tight and positive at y_max
        if i == imax:
            continue
        y = pts[i]
        arcs = [(e.source, e.target, e.mapping) for kk, e in enumerate(net.edges)
                if kk in tight_max and y[e.source] == 0 and y[e.target] == 0
                and ymax[e.source] > 0 and ymax[e.target] > 0]
        if any(cmp1(gain_prod([arcs[q][2].slope0 for q in cyc])) > 0
               for cyc in simple_cycles(n, arcs)):
            st["other points with an activating witness"] += 1
        else:
            fails.append(("no activating witness", describe(net), [str(v) for v in y]))
    for i, p in enumerate(pts):
        c = cls[i]
        if c["class"] == "degenerate":
            if st["degenerate decay runs"] < options["decay_runs"] and c["witness"]:
                base = net.edges[c["witness"][0]].source
                a, b, z = degenerate_decay(net, p, c, base)
                st["degenerate decay runs"] += 1
                if not (z < b < a and 1.2 < b / z < 8 and z > 1e-12):
                    fails.append(("decay at gain one is not algebraic", describe(net), a, b, z))
            continue
        verdict = simulate_dev(net, p, c, rng)
        if verdict == "inconclusive":
            st["simulations inconclusive"] += 1
        elif verdict == c["class"]:
            st["simulations agreeing (deviation coordinates)"] += 1
        else:
            fails.append(("simulation disagrees", describe(net), [str(v) for v in p],
                          c["class"], verdict))
        if rng.random() < options["decimal_simulations"]:
            dv = simulate_decimal(net, p, rng)
            if dv == c["class"]:
                st["simulations agreeing (decimal)"] += 1
            elif dv != "inconclusive":
                fails.append(("decimal simulation disagrees", describe(net),
                              [str(v) for v in p], c["class"], dv))
    target = [float(v) for v in ymax]
    for _ in range(3):  # Theorem G from random positive starts
        x0 = [10 ** rng.uniform(-3, 2) for _ in range(n)]
        fate, data = orbit_fate(net, x0, target)
        if fate == "converged":
            ok = distance(data, target) <= 1e-7 and top != "unstable"
            tag = "converged to the greatest" if ok else "converged elsewhere"
        elif fate == "diverged":
            ok, tag = top == "unstable", "diverged"
        else:
            half, end = data
            if top == "unstable":
                ok = max(end) > 1.5 * max(half) and max(end) > 2 * max(target + [1.0])
                tag = "still growing"
            else:
                ok = distance(end, target) < distance(half, target)
                tag = "slowly approaching the greatest"
        st[f"random positive orbits (greatest {NAMES[top]}): {tag}"] += 1
        if not ok:
            fails.append(("orbit contradicts Theorem G", describe(net), top, tag))
    return st, fails


def work(job):
    seed, options = job
    try:
        net = generate(seed)
        return seed, *analyse(net, seed, options)
    except Exception as exc:  # report, do not hide
        return seed, collections.Counter({"errors": 1}), [("exception", repr(exc),
                                                           traceback.format_exc())]


# ---------------------------------------------------------------------------- targeted cases

class InverseLog(cs.EdgeMap):
    """1 / log(1/x) near 0, continued by its tangent at e^-3: concave, fixes 0, infinite slope
    at 0 and Hoelder of no positive order."""

    kind = "inverse-log"

    def __init__(self):
        self.x0 = math.exp(-3.0)
        self.zero_map, self.slope0, self.asym, self.top = False, INF, Fr(0), INF
        self.setup(Fr(0))

    def params(self):
        return ()

    def _f(self, x):
        if x <= self.x0:
            return 1 / math.log(1 / x)
        return 1 / 3 + (x - self.x0) / (self.x0 * 9)


def targeted(stats, fails, options):
    expectations = {"regions": (3, "stable"), "runaway": (3, "unstable"),
                    "log loop": (1, "degenerate"), "dormant gain one": (1, "degenerate"),
                    "kinks": (2, "stable")}
    for name, request in cs.DEMOS.items():
        net = cs.Net.from_json(request)
        net.label = name
        if name in expectations:
            st, fl = analyse(net, 1, dict(options, decay_runs=10 ** 9))
            stats.update(st)
            fails.extend(fl)
            result = cs.analyze(net)
            count, top = expectations[name]
            listed = list(cs.finite_fixed_points(net, result))
            if len(listed) != count or result.zero_set.status != top:
                fails.append((f"demo {name}: expected {count} points, class {top}",
                              len(listed), result.zero_set.status))
            else:
                stats["demos as described"] += 1
    # Outside NR: min(x, x/2 + 1/2) with floor 1 has left multiplier 1, yet is stable.
    net = cs.Net.from_json(cs.DEMOS["identity near 0"])
    y = [D(1)]
    c = classify(net, y, collections.Counter(), fails)
    if cs.analyze(net).status != "NR0 fails" or c["class"] != "degenerate" or \
            simulate_dev(net, y, c, random.Random(2)) != "stable":
        fails.append(("NR counterexample (floor 1) not as described",))
    else:
        stats["NR counterexample: multiplier 1, stable"] += 1
    # The same loop with floor 0: a continuum of fixed points [0, 1].
    request = {"edges": [{"source": "u", "target": "u", "pl": [[1, 0], ["1/2", "1/2"]]}]}
    net = cs.Net.from_json(request)
    if cs.analyze(net).status != "NR0 fails" or not all(
            net.bellman([D(t)]) == [D(t)] for t in ("0.25", "0.5", "1")):
        fails.append(("identity loop with floor 0 should be a continuum violating NR0",))
    else:
        stats["NR counterexample: continuum"] += 1
    # Infinite gain at 0: 2 sqrt(x) has fixed points 0 (unstable) and 4 (stable).
    net = cs.Net.from_json({"edges": [{"source": "u", "target": "u", "sqrt": [2, 0, 0]}]})
    net.label = "sqrt loop"
    st, fl = analyse(net, 2, options)
    stats.update(st)
    fails.extend(fl)
    result = cs.analyze(net)
    if abs(result.candidate[0] - 4) > D(10) ** -40 or result.zero_set.status != "stable":
        fails.append(("2 sqrt(x) loop: greatest point 4, exponentially stable",))
    # A tight closed walk through 0 need not fix 0 edge by edge: x + 1 then the zero map.
    net = cs.Net.from_json({"edges": [
        {"id": "up", "source": "c", "target": "w", "affine": [1, 1]},
        {"id": "reset", "source": "w", "target": "c", "affine": [0, 0]}]})
    net.label = "zero-map closed walk"
    st, fl = analyse(net, 3, options)
    stats.update(st)
    fails.extend(fl)
    # Unbounded least fixed point: no finite fixed point.
    net = cs.Net.from_json({"floors": {"u": 1}, "edges": [
        {"source": "u", "target": "u", "affine": [2, 0]}]})
    if cs.analyze(net).status != "no finite fixed point":
        fails.append(("2x with floor 1 has no finite fixed point",))
    # Positivity at one vertex of a 2-cycle is not enough for Theorem G: the orbit alternates.
    net = cs.Net.from_json({"edges": [
        {"source": "u", "target": "v", "mobius": [2, 0, 1, 1]},
        {"source": "v", "target": "u", "mobius": [2, 0, 1, 1]}]})
    x = [0.5, 0.0]
    for _ in range(2000):
        x = bellman_float(net, x)
    if min(x) != 0.0 or abs(max(x) - 1) > 1e-12:
        fails.append(("2-cycle started at one vertex should alternate", x))
    else:
        stats["alternating orbit from one positive vertex of a 2-cycle"] += 1
    # Exponential attraction needs Hoelder maps: x/2 at u, then 1/log(1/x) to v, decays as 1/t.
    net = cs.Net(["u", "v"], [0, 0], [cs.Edge(0, 0, Affine(Fr(1, 2)), "half"),
                                      cs.Edge(0, 1, InverseLog(), "slow")])
    x, norms = [1e-3, 0.0], {}
    for t in range(1, 601):  # (u stays above the float underflow)
        x = bellman_float(net, x)
        if t in (300, 600):
            norms[t] = max(x)
    if not 1.5 < norms[300] / norms[600] < 2.5:
        fails.append(("1/log(1/x) after a contracting loop should decay like 1/t", norms))
    else:
        stats["non-Hoelder edge: decay like 1/t with every zero-set gain below one"] += 1
    net = cs.Net(["u", "v"], [0, 0], [cs.Edge(0, 0, Affine(Fr(1, 2)), "half"),
                                      cs.Edge(0, 1, Sqrt(1, 0), "root")])
    x = [1e-3, 0.0]
    for _ in range(200):
        x = bellman_float(net, x)
    if not 0 < max(x) < 1e-30:
        fails.append(("sqrt after a contracting loop should decay geometrically", x))
    else:
        stats["Hoelder edge (sqrt): geometric decay"] += 1


# ---------------------------------------------------------------------------------- driver

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--quick", action="store_true")
    parser.add_argument("--count", type=int)
    parser.add_argument("--workers", type=int, default=min(4, os.cpu_count() or 1))
    parser.add_argument("--seed", type=int, default=1)
    args = parser.parse_args()
    count = args.count or (240 if args.quick else 5000)
    options = {"decimal_simulations": 0.03 if args.quick else 0.06,
               "decay_runs": 1 if args.quick else 2}
    started = time.time()
    stats, failures = collections.Counter(), []
    targeted(stats, failures, options)
    first = args.seed * 1000003
    jobs = [(seed, options) for seed in range(first, first + count)]
    with mp.Pool(args.workers) as pool:
        for seed, st, fl in pool.imap_unordered(work, jobs, chunksize=4):
            stats.update(st)
            failures.extend((seed,) + tuple(f) for f in fl)
    print(f"Checked in {time.time() - started:.1f}s:")
    for key in sorted(stats):
        print(f"  {key}: {stats[key]}")
    for name in ("slopes at 0", "gain exactly one ignored", "least fixed point offered"):
        if stats[f"mutant caught: {name}"] == 0:
            failures.append((f"broken variant '{name}' was not caught",))
    if failures:
        print(f"{len(failures)} mismatches")
        for f in failures[:30]:
            print("MISMATCH:", json.dumps(f, default=str)[:3000])
        sys.exit(1)
    print("All checks passed.")


if __name__ == "__main__":
    main()
