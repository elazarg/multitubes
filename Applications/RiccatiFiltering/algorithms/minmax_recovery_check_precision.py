#!/usr/bin/env python3
"""Precision needed by the Theorem-8 route, against n*L, on random networks with L-bit data.

For each network (exact x* by brute force, no identity cycle after the reductions) it computes
  gap   = min |ln o(x*) - ln x*_v| over non-tight options,
  kappa, eps0 of Proposition R,
  eps_req = min(eps0, gap / (4.04 n (1 + kappa)))   (residual that certifies recovery),
  k_req = log2(R / eps_req), R = half log-width of the box (bits asked from Theorem 8),
and reports each of -log2 gap, log2 kappa, -log2 eps0, k_req divided by n*L.  It also checks
the recovery at a point of residual about eps_req (a perturbation of x* scaled to that
residual) and the bit size of x* against Lemma B's O(nL).
"""

from __future__ import annotations

import math
import random
import sys
import time
from collections import defaultdict
from decimal import Decimal, getcontext
from fractions import Fraction as F

import minmax_recovery_core as tc
from minmax_recovery_core import (DINF, INF, bits, box_for, dec, holonomy, input_bits, lfp_bruteforce,
                     log_dist, log_residual, make_net, option_gap, positivity, prop_r_bound,
                     prop_r_constants, recover, reduce_network, same, simple_cycles)

getcontext().prec = 220


def random_lbit_map(rng, L):
    top = 2 ** L
    while True:
        a, b, c = rng.randrange(top), rng.randrange(top), rng.randrange(top)
        d = rng.randrange(1, top)
        r = rng.random()
        if r < 0.3:
            c = 0
        elif r < 0.45:
            b = 0
        if a * d >= b * c and (a > 0 or b > 0):
            return (F(a), F(b), F(c), F(d))


def random_lbit_net(rng, n, L):
    m = rng.randint(n, 2 * n)
    edges = [(rng.randrange(n), rng.randrange(n), random_lbit_map(rng, L)) for _ in range(m)]
    is_min = [rng.random() < 0.5 for _ in range(n)]
    const = []
    for flag in is_min:
        if flag:
            const.append(rng.choice([None, F(rng.randrange(1, 2 ** L), rng.randrange(1, 2 ** L))]))
        else:
            const.append(rng.choice([F(0), F(rng.randrange(1, 2 ** L), rng.randrange(1, 2 ** L))]))
    return make_net(n, edges, is_min, const), (n, edges, is_min, const)


def main():
    quick = "--quick" in sys.argv
    per = 12 if quick else 40
    rng = random.Random(5)
    t0 = time.time()
    rows = defaultdict(list)
    failures = 0
    for n in (2, 3, 4, 5):
        for L in (4, 8, 16):
            done = 0
            tries = 0
            while done < per and tries < 30 * per:
                tries += 1
                net, raw = random_lbit_net(rng, n, L)
                nmin = 1
                for v in range(n):
                    nmin *= (1 + len(net.incoming[v])) if net.is_min[v] else 1
                if nmin > 200:
                    continue
                xstar = lfp_bruteforce(net)
                pos = positivity(net)
                fin = [x is not INF for x in xstar]
                red = reduce_network(net, pos, fin)
                nv = len(red.keep)
                if nv == 0:
                    continue
                if any(holonomy(red.edges, c).is_identity()
                       for c in simple_cycles(nv, red.edges)):
                    continue
                gap = option_gap(net, xstar)
                if gap == DINF:
                    continue
                Lin = input_bits(net)
                box = box_for(red, xstar)
                cond = prop_r_constants(red, box)
                R = float((box[1].ln() - box[0].ln()) / 2)
                lg_gap = -float(gap.ln() / Decimal(2).ln())
                eps_req = min(cond.eps0, float(gap) / (4.04 * nv * (1 + cond.kappa)))
                if eps_req <= 0:
                    continue
                k_req = math.log2(R / eps_req)
                nl = n * Lin
                rows[(n, L)].append((lg_gap / nl, math.log2(cond.kappa) / nl,
                                     -math.log2(cond.eps0) / nl, k_req / nl,
                                     max(bits(x) for x in xstar) / nl))
                # recovery at a point whose residual is about eps_req
                ystar = [dec(xstar[v]) for v in red.keep]
                u = [Decimal(rng.uniform(-1, 1)) for _ in range(nv)]
                u[rng.randrange(nv)] = Decimal(1)
                z = [t.ln() + Decimal(eps_req) * s for t, s in zip(ystar, u)]
                y = [t.exp() for t in z]
                r = log_residual(red, y, box)
                d = log_dist(y, ystar)
                if r <= Decimal(eps_req) * 3 and d < gap / 4:
                    got, _ = recover(net, pos, fin, red, y, gap / 2, rng)
                    if not same(got, xstar):
                        failures += 1
                        print("FAIL recovery", raw)
                done += 1
            vals = rows[(n, L)]
            if vals:
                cols = list(zip(*vals))
                print(f"n={n} L={L:2d} networks={len(vals):3d}  max over networks of /(nL):"
                      f" -log2 gap {max(cols[0]):.2f}  log2 kappa {max(cols[1]):.2f}"
                      f"  -log2 eps0 {max(cols[2]):.2f}  k_req {max(cols[3]):.2f}"
                      f"  bits(x*) {max(cols[4]):.2f}   ({time.time() - t0:.0f}s)")
    print("FAILURES:", failures)
    return failures


if __name__ == "__main__":
    sys.exit(1 if main() else 0)
