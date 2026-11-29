#!/usr/bin/env python3
"""Finiteness as a by-product: cap every positive vertex at a huge M instead of solving a game.

Claims tested (Claims A and B of minmax-recovery.md), on random networks with infinite values:
A. on J = {x* = oo}, the least fixed point x^M of min(M, B) on P satisfies x^M_v >= 2^{-2nL} M;
B. on F = {x* < oo}, |ln x^M_v - ln x*_v| <= C/M (reported as M * max error);
then recovery from x^M (and from points of small residual near it): Min options tight within
gap/2 give tau with lfp(B_tau) = x* exactly, infinite values included, by the max-only solver.
Proposition R is checked on the capped operator as well.  Mutant: a small cap (4 max finite x*)
must give wrong answers on some networks.
"""

from __future__ import annotations

import math
import random
import sys
import time
from collections import Counter
from decimal import Decimal

from minmax_recovery_core import (DINF, INF, F, Surd, compare, dec, input_bits, lfp_bruteforce, log_dist,
                     log_residual, make_net, option_gap, positivity, prop_r_bound,
                     prop_r_constants, random_net, recover, red_bellman, reduce_network, same,
                     simple_cycles, holonomy)


def capped_network(raw, M):
    """Each vertex v -> (v_in with v's options, v_cap = min(M, v_in)); edges leave v_cap."""
    n, edges, is_min, const = raw
    # vertices 0..n-1: v_in ; n..2n-1: v_cap
    new_edges = [(n + s, t, m) for s, t, m in edges]
    new_edges += [(v, n + v, (F(1), F(0), F(0), F(1))) for v in range(n)]
    return make_net(2 * n, new_edges, list(is_min) + [True] * n, list(const) + [M] * n)


def main():
    quick = "--quick" in sys.argv
    count = 120 if quick else 400
    t0 = time.time()
    failures = 0
    for kind, seed in [("mobius", 41), ("affine", 42)]:
        rng = random.Random(seed)
        stats = Counter()
        for _ in range(count):
            net, raw = random_net(rng, 4, 7, kind)
            n = len(net.vertices)
            nmin = 1
            for v in range(n):
                nmin *= (1 + len(net.incoming[v])) if net.is_min[v] else 1
            if nmin * 2 ** n > 600:
                continue
            xstar = lfp_bruteforce(net)
            J = [v for v in range(n) if xstar[v] is INF]
            if not J:
                continue
            pos = positivity(net)
            Fset = [v for v in range(n) if pos[v] and xstar[v] is not INF]
            if not Fset:
                stats["all positive vertices infinite"] += 1
            allfin = [True] * n
            red = reduce_network(net, pos, allfin)
            if any(simple_cycles(len(red.keep), red.edges)) and any(
                    holonomy(red.edges, c).is_identity()
                    for c in simple_cycles(len(red.keep), red.edges)):
                stats["skipped: identity cycle"] += 1
                continue
            stats["networks with infinite values"] += 1
            L = input_bits(net)
            big = max([dec(xstar[v]) for v in Fset] + [Decimal(1)])
            M = F(10 ** 15) * F(int(big) + 1)
            capped = capped_network(raw, M)
            xm_full = lfp_bruteforce(capped)
            xm = xm_full[n:]  # values of v_cap = min(M, v_in) = the capped least fixed point
            # Claim A
            ratio = min(dec(xm[v]) / dec(M) for v in J if pos[v]) if any(pos[v] for v in J) \
                else Decimal(1)
            stats["min over J of x^M/M (claim A: >= 2^(-2nL))"] = min(
                stats.get("min over J of x^M/M (claim A: >= 2^(-2nL))", 1.0), float(ratio))
            if ratio < Decimal(2) ** (-2 * n * L):
                failures += 1
                print("FAIL claim A", raw)
            # Claim B
            if Fset:
                err = max(abs(dec(xm[v]).ln() - dec(xstar[v]).ln()) for v in Fset)
                stats["max over F of M*|ln x^M - ln x*| (claim B)"] = max(
                    stats.get("max over F of M*|ln x^M - ln x*| (claim B)", 0.0),
                    float(err * dec(M)))
            # recovery from x^M and from nearby points
            gap = option_gap(net, xstar)
            tol = gap / 2 if gap < DINF else Decimal("0.2")
            y = [dec(xm[v]) for v in red.keep]
            got, _ = recover(net, pos, allfin, red, y, tol, rng)
            stats["recoveries from x^M"] += 1
            if not same(got, xstar):
                failures += 1
                print("FAIL recovery from x^M", raw)
            mbox = min([dec(xm[v]) for v in red.keep]) / 2
            box = (mbox, dec(M))
            cond = prop_r_constants(red, box)
            for d in (Decimal("1e-3"), Decimal("1e-8"), Decimal("1e-14")):
                u = [Decimal(rng.uniform(-1, 1)) for _ in red.keep]
                z = [min(box[1].ln(), max(box[0].ln(), t.ln() + d * s)) for t, s in zip(y, u)]
                yp = [t.exp() for t in z]
                r = log_residual(red, yp, box)
                dist = log_dist(yp, y)
                stats["capped points"] += 1
                if r <= Decimal(cond.eps0):
                    stats["capped points with residual <= eps0"] += 1
                    if float(dist) > prop_r_bound(cond, len(red.keep), float(r)) * (1 + 1e-9):
                        failures += 1
                        print("FAIL Prop R (capped)", raw)
                if dist < tol / 4:
                    got, _ = recover(net, pos, allfin, red, yp, tol, rng)
                    stats["recoveries near x^M"] += 1
                    if not same(got, xstar):
                        failures += 1
                        print("FAIL recovery near x^M", raw)
            # Kleene from the top of the capped box, then recovery
            yk = [box[1]] * len(red.keep)
            for _ in range(300):
                yk = red_bellman(red, yk, box)
            if log_dist(yk, y) < tol / 4:
                got, _ = recover(net, pos, allfin, red, yk, tol, rng)
                stats["recoveries from Kleene (top)"] += 1
                if not same(got, xstar):
                    failures += 1
                    print("FAIL recovery from Kleene", raw)
            else:
                stats["Kleene (top) not converged in 300 steps"] += 1
            # mutant: small cap
            Msmall = F(4) * F(int(big) + 1)
            cs = capped_network(raw, Msmall)
            xs = lfp_bruteforce(cs)[n:]
            ys = [dec(xs[v]) for v in red.keep]
            got, _ = recover(net, pos, allfin, red, ys, tol, rng)
            stats["mutant small cap: caught"] += (not same(got, xstar))
        print(f"[{kind}] {time.time() - t0:.1f}s", dict(stats))
    print("FAILURES:", failures)
    if failures == 0:
        print("All capping checks passed.")
    return failures


if __name__ == "__main__":
    sys.exit(1 if main() else 0)
