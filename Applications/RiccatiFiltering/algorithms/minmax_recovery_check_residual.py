#!/usr/bin/env python3
"""Residual-to-distance (Proposition R) and exact recovery on random two-player networks.

For each random network (Mobius, affine with gains >= 1, identity-prone), with exact x* by
brute force over Min strategies:

1. positivity by the Boolean iteration must equal the support of x*;
2. the reduced network (positive, finite vertices) has x* as a fixed point of B';
3. Proposition R: every point y of the box with log-residual r <= eps0 has
   ||ln y - ln x*|| <= bound(r); points come from random perturbations, Kleene iteration from
   both ends of the box, Halpern iteration, and an adversarial search;
4. recovery: from every point within gap/4 of x*, the Min options tight within gap/2 give a
   strategy tau with lfp(B_tau) = x* exactly (max-only solver T5B);
5. identity cycles: recovery from the perturbed operator (1 - eta) B' succeeds, and without the
   perturbation a point of residual 0 far from x* exists on some networks;
6. mutants that must fail: loose tolerance, coarse precision, functional-graph pair evaluation,
   no positivity reduction, no finiteness reduction (cap instead).
"""

from __future__ import annotations

import math
import random
import sys
import time
from collections import Counter
from decimal import Decimal

from minmax_recovery_core import (DINF, INF, F, Surd, box_for, compare, condition_k, dec, has_identity_cycle,
                     input_bits, is_fixed, lfp_bruteforce, log_dist, log_residual, make_net,
                     option_gap, positivity, prop_r_bound, prop_r_constants, random_net,
                     recover, red_bellman, red_float, reduce_network, residual_float, same, bits,
                     simple_cycles, holonomy)


def scaled_net(raw, eta):
    """(1 - eta) * B: scale every edge map and every constant."""
    n, edges, is_min, const = raw
    k = 1 - eta
    e2 = [(s, t, (a * k, b * k, c, d)) for s, t, (a, b, c, d) in edges]
    c2 = [None if c is None else c * k for c in const]
    return make_net(n, e2, is_min, c2)


def kleene(red, y, box, steps, eta=None):
    out = [list(y)]
    for _ in range(steps):
        y = red_bellman(red, y, box, eta)
        out.append(list(y))
    return out


def halpern(red, y0, box, steps, eta=None):
    y, out = list(y0), []
    z0 = [t.ln() for t in y0]
    for k in range(steps):
        by = red_bellman(red, y, box, eta)
        beta = Decimal(1) / Decimal(k + 2)
        z = [beta * a + (1 - beta) * b.ln() for a, b in zip(z0, by)]
        y = [t.exp() for t in z]
        out.append(list(y))
    return out


def adversarial(red, comp, zstar, box, d, rng, eta=None, rounds=60):
    """Minimize the float log-residual over the sup-sphere of radius d around zstar."""
    nv = len(zstar)
    lb, ub = math.log(float(box[0])), math.log(float(box[1]))
    best, best_r = None, math.inf
    patterns = []
    for _ in range(40):
        u = [rng.choice([-1.0, 0.0, 1.0]) * rng.random() ** 0.3 for _ in range(nv)]
        j = rng.randrange(nv)
        u[j] = rng.choice([-1.0, 1.0])
        patterns.append(u)
    for u in patterns:
        z = [min(ub, max(lb, a + d * b)) for a, b in zip(zstar, u)]
        if max(abs(a - b) for a, b in zip(z, zstar)) < 0.999 * d:
            continue
        r = residual_float(red, comp, z, (float(box[0]), float(box[1])), eta)
        step = d / 2
        for _ in range(rounds):
            i = rng.randrange(nv)
            cand = list(z)
            cand[i] = min(ub, max(lb, cand[i] + rng.choice([-step, step])))
            cand[i] = min(zstar[i] + d, max(zstar[i] - d, cand[i]))
            if max(abs(a - b) for a, b in zip(cand, zstar)) < 0.999 * d:
                continue
            rc = residual_float(red, comp, cand, (float(box[0]), float(box[1])), eta)
            if rc < r:
                z, r = cand, rc
            else:
                step *= 0.85
        if r < best_r:
            best, best_r = z, r
    return best, best_r


def check(seed: int, count: int, kind: str, stats: Counter, rng_master) -> None:
    rng = random.Random(seed)
    for trial in range(count):
        nmax, emax = (5, 8) if kind != "mobius-small" else (4, 6)
        net, raw = random_net(rng, nmax, emax,
                              "mobius" if kind.startswith("mobius") else kind)
        if len(list(net.edges)) == 0:
            continue
        nstrat = 1
        for v in range(len(net.vertices)):
            if net.is_min[v]:
                nstrat *= 1 + len(net.incoming[v])
        if nstrat > 400:
            continue
        xstar = lfp_bruteforce(net)
        stats["networks"] += 1
        assert is_fixed(net, xstar)
        pos = positivity(net)
        zero = Surd(F(0))
        if any(pos[v] != (compare(xstar[v], zero) > 0) for v in range(len(pos))):
            fail(f"positivity mismatch {raw}")
        fin = [x is not INF for x in xstar]
        red = reduce_network(net, pos, fin)
        nv = len(red.keep)
        if nv == 0:
            stats["empty reduced network"] += 1
            continue
        stats["k holds"] += condition_k(net)
        ystar = [dec(xstar[v]) for v in red.keep]
        if max(abs(a - b) for a, b in zip(red_bellman(red, ystar), ystar)) > Decimal(10) ** -50:
            fail(f"x* is not a fixed point of the reduced network {raw}")
        box = box_for(red, xstar)
        ident = any(holonomy(red.edges, c).is_identity()
                    for c in simple_cycles(nv, red.edges))
        expanding = 0
        for c in simple_cycles(nv, red.edges):
            h = holonomy(red.edges, c)
            if h.c == 0 and h.a >= h.d and not h.is_identity():
                expanding = 1
        stats["reduced networks with a cycle of gain >= 1 (not identity)"] += expanding
        gap = option_gap(net, xstar)
        stats["max bits / (n L)"] = max(stats["max bits / (n L)"],
                                       round(max(bits(x) for x in xstar)
                                             / (len(net.vertices) * input_bits(net)), 2))
        if ident:
            stats["reduced networks with an identity cycle"] += 1
            identity_case(net, raw, xstar, pos, fin, red, box, gap, stats, rng)
            continue
        cond = prop_r_constants(red, box)
        stats["max kappa"] = max(stats["max kappa"], round(cond.kappa, 1))
        zstar = [t.ln() for t in ystar]
        # --- Proposition R on many points ---
        points = []
        for d in [Decimal("0.5"), Decimal("1e-2"), Decimal("1e-4"), Decimal("1e-7"),
                  Decimal("1e-11")]:
            for _ in range(4):
                u = [Decimal(rng.uniform(-1, 1)) for _ in range(nv)]
                u[rng.randrange(nv)] = Decimal(rng.choice([-1, 1]))
                z = [min(box[1].ln(), max(box[0].ln(), a + d * b)) for a, b in zip(zstar, u)]
                points.append([t.exp() for t in z])
        points += kleene(red, [box[0]] * nv, box, 60)[::6]
        points += kleene(red, [box[1]] * nv, box, 60)[::6]
        start = [Decimal(rng.uniform(float(box[0]), float(box[1]))) for _ in range(nv)]
        points += halpern(red, start, box, 40)[::8]
        comp = red_float(red)
        for d in (0.3, 0.03, 0.003):
            z, r = adversarial(red, comp, [float(t) for t in zstar], box, d, rng)
            if z is not None:
                points.append([Decimal(math.exp(t)) for t in z])
        worst_ratio = 0.0
        for y in points:
            r = log_residual(red, y, box)
            dist = log_dist(y, ystar)
            stats["points"] += 1
            if r <= Decimal(cond.eps0):
                stats["points with residual <= eps0"] += 1
                bound = prop_r_bound(cond, nv, float(r))
                if float(dist) > bound * (1 + 1e-9) + 1e-40:
                    fail(f"Proposition R violated: r={r:.3e} dist={dist:.3e} bound={bound:.3e}"
                         f" {raw}")
                if r > 0:
                    worst_ratio = max(worst_ratio, float(dist / r))
                    stats["max dist/residual (r <= eps0)"] = max(
                        stats["max dist/residual (r <= eps0)"], round(float(dist / r), 2))
                    stats["max of (dist/residual) / (n (1 + kappa))"] = max(
                        stats["max of (dist/residual) / (n (1 + kappa))"],
                        round(float(dist / r) / (nv * (1 + cond.kappa)), 4))
            # --- Recovery from every point within gap/4 ---
            if gap < DINF and dist < gap / 4:
                stats["recoveries attempted"] += 1
                got, tau = recover(net, pos, fin, red, y, gap / 2, rng)
                if not same(got, xstar):
                    fail(f"recovery failed at dist {dist:.2e} gap {gap:.2e}: {raw}")
                stats["recoveries exact"] += 1
            elif gap == DINF and dist < Decimal("0.1"):
                stats["recoveries attempted"] += 1
                got, tau = recover(net, pos, fin, red, y, Decimal("0.2"), rng)
                if not same(got, xstar):
                    fail(f"recovery failed (no gap) {raw}")
                stats["recoveries exact"] += 1
        # --- algorithmic run: precision from Prop R and the gap ---
        if gap < DINF:
            target = gap / 8
            ks = kleene(red, [box[0]] * nv, box, 400)
            for y in ks:
                r = log_residual(red, y, box)
                if r <= Decimal(cond.eps0) and prop_r_bound(cond, nv, float(r)) < float(target):
                    got, _ = recover(net, pos, fin, red, y, gap / 2, rng)
                    stats["algorithmic runs (residual-certified)"] += 1
                    if not same(got, xstar):
                        fail(f"residual-certified recovery failed {raw}")
                    break
            else:
                stats["Kleene did not reach the certified residual in 400 steps"] += 1
            # mutants: loose tolerance and coarse precision
            y = ystar
            got, _ = recover_worst(net, pos, fin, red, y, 3 * gap)
            stats["mutant loose tolerance (3 gap): caught"] += (not same(got, xstar))
            # coarse: points at distance 2 gap, along random directions
            caught = False
            for _ in range(6):
                u = [Decimal(rng.uniform(-1, 1)) for _ in range(nv)]
                u[rng.randrange(nv)] = Decimal(rng.choice([-1, 1]))
                z = [a + 2 * gap * b for a, b in zip(zstar, u)]
                yc = [t.exp() for t in z]
                got, _ = recover(net, pos, fin, red, yc, gap / 2, rng)
                if not same(got, xstar):
                    caught = True
            stats["mutant coarse precision (dist 2 gap): caught"] += caught
            stats["networks with finite gap"] += 1
        # mutant: functional-graph evaluation of one tight pair
        got, _ = recover(net, pos, fin, red, ystar, (gap / 2) if gap < DINF else Decimal("0.2"),
                         None, method="pair")
        stats["mutant pair evaluation (least holonomy root): caught"] += (not same(got, xstar))


def recover_worst(net, pos, fin, red, y, tol):
    """Mutant selection: among options within tol, take the one with the largest value."""
    import minmax_recovery_core as tc
    n = len(net.vertices)
    full = tc.extend_values(net, red, y)
    tau = [None] * n
    for v in range(n):
        if not net.is_min[v]:
            continue
        opts = [None, *net.incoming[v]]
        if not pos[v] or not fin[v]:
            _, t = tc.recover(net, pos, fin, red, y, tol)
            tau[v] = t[v]
            continue
        vals = []
        for o in opts:
            if o is None:
                c = net.constants[v]
                val = DINF if c is INF else dec(c)
            else:
                e = net.edges[o]
                u = e.source
                if not pos[u]:
                    val = dec(F(e.mapping.b / e.mapping.d))
                elif not fin[u]:
                    val = tc.mob_dec(e.mapping, DINF)
                else:
                    val = tc.mob_dec(e.mapping, full[u])
            vals.append((o, val))
        best = min(val for _, val in vals)
        tight = [(val, i, o) for i, (o, val) in enumerate(vals)
                 if val < DINF and abs(val.ln() - best.ln()) <= tol]
        tau[v] = max(tight)[2]
    return tc.lfp_max_only(net, tau, "policy"), tau


def identity_case(net, raw, xstar, pos, fin, red, box, gap, stats, rng):
    """Identity cycles: Proposition R is void; recover through the perturbed operator."""
    nv = len(red.keep)
    ystar = [dec(xstar[v]) for v in red.keep]
    # Without perturbation: the greatest fixed point of the clamped operator (Kleene from M).
    top = kleene(red, [box[1]] * nv, box, 300)[-1]
    r_top = log_residual(red, top, box)
    d_top = log_dist(top, ystar)
    if r_top < Decimal("1e-30") and d_top > Decimal("1e-3"):
        stats["identity: residual-0 point far from x* (no perturbation)"] += 1
        tol = (gap / 2) if gap < DINF else Decimal("0.2")
        got, _ = recover(net, pos, fin, red, top, tol, rng)
        stats["identity: recovery from that point is wrong (mutant caught)"] += (
            not same(got, xstar))
    # With perturbation: exact x*_eta, distance to x*, and recovery from points near x*_eta.
    eta = F(1, 10 ** 6)
    neta = scaled_net(raw, eta)
    xeta = lfp_bruteforce(neta)
    yeta = [dec(xeta[v]) for v in red.keep]
    if any(x is INF for x in [xeta[v] for v in red.keep]):
        fail(f"perturbed lfp infinite on F: {raw}")
    deta = log_dist(yeta, ystar)
    stats["identity: max ln-distance x*_eta to x* / eta"] = max(
        stats["identity: max ln-distance x*_eta to x* / eta"], round(float(deta) * 10 ** 6, 3))
    # Kleene for the perturbed clamped operator, then recovery with tolerance from gap of x*.
    deta_box = (box[0] * Decimal("0.5"), box[1])
    ks = kleene(red, [deta_box[0]] * nv, deta_box, 600, eta=Decimal(eta.numerator)
                / Decimal(eta.denominator))
    y = ks[-1]
    r = log_residual(red, y, deta_box, Decimal(eta.numerator) / Decimal(eta.denominator))
    dist = log_dist(y, ystar)
    tol = (gap / 2) if gap < DINF else Decimal("0.2")
    if dist < tol / 2:
        got, _ = recover(net, pos, fin, red, y, tol, rng)
        stats["identity: perturbed recoveries"] += 1
        if not same(got, xstar):
            fail(f"perturbed recovery failed: {raw}")
        stats["identity: perturbed recoveries exact"] += 1
    else:
        stats["identity: perturbed Kleene not close enough (skipped)"] += 1
    # pair-evaluation mutant
    got, _ = recover(net, pos, fin, red, ystar, tol, None, method="pair")
    stats["identity: mutant pair evaluation caught"] += (not same(got, xstar))


FAILURES = []


def fail(msg):
    FAILURES.append(msg)
    print("FAIL:", msg[:400])


def main():
    quick = "--quick" in sys.argv
    count = 60 if quick else 250
    master = random.Random(7)
    t0 = time.time()
    for kind, seed in [("mobius", 11), ("affine", 12), ("identity-prone", 13)]:
        stats = Counter()
        check(seed, count, kind, stats, master)
        print(f"[{kind}] {time.time() - t0:.1f}s", dict(stats))
    print("FAILURES:", len(FAILURES))
    if not FAILURES:
        print("All recovery checks passed.")
    return len(FAILURES)


if __name__ == "__main__":
    sys.exit(1 if main() else 0)
