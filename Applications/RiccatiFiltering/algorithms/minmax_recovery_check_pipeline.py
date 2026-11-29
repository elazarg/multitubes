#!/usr/bin/env python3
"""End-to-end test of the uniform algorithm of Theorem A (Theorem 8 replaced by stand-ins).

Algorithm, on every network (no (K), no finiteness oracle, no identity-cycle detection):
  1. P = positivity (Boolean iteration); edges from zero vertices become constants T(0);
  2. on P: B~ = min(M, max(m, (1 - eta) B'))  with M = 1e30, m = 1e-30, eta = 1e-30;
  3. an approximate fixed point y of B~ in log coordinates (stand-in for Theorem 8):
       (a) points around the exact fixed point x~ whose residual is <= eps_req, and
       (b) Kleene iteration from the top of the box;
  4. Min options tight within gap/2 at y -> tau  (zero vertices: options worth 0);
  5. x-hat = lfp(B_tau) by the strongly polynomial max-only solver (T5B).
Checks: x-hat = x* exactly (zeros and infinities included), Proposition R on B~, and the
uniqueness certificate when it applies (x-hat finite, fixed, zero exactly off P, no identity
cycle on P).
"""

from __future__ import annotations

import random
import sys
import time
from collections import Counter
from decimal import Decimal, getcontext

from minmax_recovery_core import (DINF, INF, F, Surd, compare, dec, holonomy, is_fixed, lfp_bruteforce,
                     log_dist, log_residual, make_net, option_gap, positivity, prop_r_bound,
                     prop_r_constants, random_net, recover, red_bellman, reduce_network, same,
                     simple_cycles)

getcontext().prec = 110

M = F(10) ** 30
MLOW = F(1, 10 ** 30)
ETA = F(1, 10 ** 30)


def transformed(raw, pos):
    """The exact network of B~ restricted to P: scaled by (1 - eta), capped at M, floored at m.

    Vertex v -> v_in (original options scaled), v_lo = max(m, v_in) (Max), v_hi = min(M, v_lo)
    (Min); edges leave v_hi.  Zero vertices are kept (they stay 0 and their edges carry b/d).
    """
    n, edges, is_min, const = raw
    k = 1 - ETA
    e2 = [(2 * n + s, t, (a * k, b * k, c, d)) for s, t, (a, b, c, d) in edges]
    ident = (F(1), F(0), F(0), F(1))
    e2 += [(v, n + v, ident) for v in range(n)] + [(n + v, 2 * n + v, ident) for v in range(n)]
    c2 = [None if c is None else c * k for c in const]
    lo = [MLOW if pos[v] else F(0) for v in range(n)]
    hi = [M] * n
    return make_net(3 * n, e2, list(is_min) + [False] * n + [True] * n, c2 + lo + hi)


def main():
    quick = "--quick" in sys.argv
    count = 100 if quick else 300
    t0 = time.time()
    failures = 0
    for kind, seed in [("mobius", 51), ("affine", 52), ("identity-prone", 53)]:
        rng = random.Random(seed)
        stats = Counter()
        for _ in range(count):
            net, raw = random_net(rng, 4, 6, kind)
            n = len(net.vertices)
            nmin = 1
            for v in range(n):
                nmin *= (1 + len(net.incoming[v])) if net.is_min[v] else 1
            if nmin * 2 ** n > 500:
                continue
            xstar = lfp_bruteforce(net)
            pos = positivity(net)
            if not any(pos):
                stats["no positive vertex (x* = 0, nothing to approximate)"] += 1
                continue
            stats["networks"] += 1
            stats["with infinite values"] += any(x is INF for x in xstar)
            allfin = [True] * n
            red = reduce_network(net, pos, allfin)
            nv = len(red.keep)
            ident = any(holonomy(red.edges, c).is_identity()
                        for c in simple_cycles(nv, red.edges))
            stats["with an identity cycle on P"] += ident
            xt = lfp_bruteforce(transformed(raw, pos))[2 * n:]
            yt = [dec(xt[v]) for v in red.keep]
            box = (dec(MLOW), dec(M))
            eta = dec(ETA)
            if log_residual(red, yt, box, eta) > Decimal(10) ** -90:
                failures += 1
                print("FAIL: x~ is not a fixed point of B~", raw)
            gap = option_gap(net, xstar)
            tol = gap / 2 if gap < DINF else Decimal("0.2")
            # Proposition R constants of the perturbed capped network (edges scaled by 1 - eta)
            scaled = type(red)(red.keep, red.is_min,
                               [None if c is None else c * (1 - ETA) for c in red.const],
                               [(s, t, type(m).make(m.a * (1 - ETA), m.b * (1 - ETA), m.c, m.d))
                                for s, t, m in red.edges])
            cond = prop_r_constants(scaled, box)
            eps_req = min(cond.eps0, float(tol) / (8.1 * nv * (1 + cond.kappa)))
            stats["min eps_req (log10)"] = min(stats.get("min eps_req (log10)", 0),
                                               round(float(Decimal(eps_req).log10()), 1))
            # (a) points around x~ with residual <= eps_req
            for _ in range(3):
                u = [Decimal(rng.uniform(-1, 1)) for _ in range(nv)]
                u[rng.randrange(nv)] = Decimal(rng.choice([-1, 1]))
                z = [min(box[1].ln(), max(box[0].ln(), t.ln() + Decimal(eps_req) * s / 4))
                     for t, s in zip(yt, u)]
                y = [t.exp() for t in z]
                r = log_residual(red, y, box, eta)
                if r > Decimal(eps_req):
                    stats["perturbed point above eps_req (skipped)"] += 1
                    continue
                d = log_dist(y, yt)
                if float(d) > prop_r_bound(cond, nv, float(r)) * (1 + 1e-9):
                    failures += 1
                    print("FAIL Prop R on B~", raw)
                got, _ = recover(net, pos, allfin, red, y, tol, rng)
                stats["recoveries from residual-certified points"] += 1
                if not same(got, xstar):
                    failures += 1
                    print("FAIL recovery", raw, [str(v) for v in xstar], [str(v) for v in got])
                    break
            # (b) Kleene from the top
            y = [box[1]] * nv
            for _ in range(250):
                y = red_bellman(red, y, box, eta)
            if log_dist(y, yt) < tol / 4:
                got, _ = recover(net, pos, allfin, red, y, tol, rng)
                stats["recoveries from Kleene (top)"] += 1
                if not same(got, xstar):
                    failures += 1
                    print("FAIL recovery from Kleene", raw)
            else:
                stats["Kleene (top) not within gap/4 after 250 steps"] += 1
            # certificate
            if (not ident and all(x is not INF for x in xstar)):
                okc = (is_fixed(net, xstar) and all(
                    (compare(xstar[v], Surd(F(0))) > 0) == pos[v] for v in range(n)))
                stats["certificate applies (finite, no identity cycle) and holds"] += okc
        print(f"[{kind}] {time.time() - t0:.1f}s", dict(stats))
    print("FAILURES:", failures)
    if failures == 0:
        print("All pipeline checks passed.")
    return failures


if __name__ == "__main__":
    sys.exit(1 if main() else 0)
