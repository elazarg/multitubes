#!/usr/bin/env python3
"""Exact worked examples and counterexamples for minmax-recovery.md (each asserts what it claims)."""

from __future__ import annotations

import math
from decimal import Decimal
from fractions import Fraction as F

from minmax_recovery_core import (DINF, INF, Surd, compare, dec, is_fixed, lfp_bruteforce, lfp_max_only,
                     log_dist, log_residual, make_net, option_gap, positivity, prop_r_bound,
                     prop_r_constants, recover, red_bellman, reduce_network, same)

ID = (F(1), F(0), F(0), F(1))


def show(x):
    return [("oo" if v is INF else str(v)) for v in x]


def e1_identity_cycle():
    print("E1. Identity cycle: a residual-0 point far from x*, and the perturbation fix.")
    # v0 Min: min(5, x1); v1 Max: max(1, x0); both edges the identity.
    raw = (2, [(1, 0, ID), (0, 1, ID)], [True, False], [F(5), F(1)])
    net = make_net(*raw)
    x = lfp_bruteforce(net)
    assert show(x) == ["1", "1"]
    y = [Surd(F(5)), Surd(F(5))]
    assert is_fixed(net, y)
    print("   x* =", show(x), "; (5,5) is also a fixed point: residual 0, ln-distance ln 5")
    pos, fin = positivity(net), [True, True]
    red = reduce_network(net, pos, fin)
    # selection at y = (5,5): both Min options (ceiling 5, edge from v1) are tight
    wrong = lfp_max_only(net, [None, None])          # tau(v0) = ceiling
    right = lfp_max_only(net, [0, None])             # tau(v0) = edge
    assert show(wrong) == ["5", "5"] and show(right) == ["1", "1"]
    print("   tight at (5,5): ceiling -> lfp(B_tau) =", show(wrong), "(wrong);",
          "edge -> ", show(right))
    eta = F(1, 1000)
    k = 1 - eta
    raw2 = (2, [(1, 0, (k, F(0), F(0), F(1))), (0, 1, (k, F(0), F(0), F(1)))],
            [True, False], [5 * k, k])
    xe = lfp_bruteforce(make_net(*raw2))
    assert show(xe) == [str(k * k), str(k)]
    ye = [dec(v) for v in xe]
    got, tau = recover(net, pos, fin, red, ye, Decimal("0.2"))
    assert same(got, x)
    print(f"   (1-eta)B with eta = {eta}: unique fixed point {show(xe)};",
          "recovery from it picks", "edge" if tau[0] == 0 else "ceiling", "-> x* exactly")


def e2_ill_conditioned():
    print("E2. Residual much smaller than distance with O(L) bits (precision must grow with L).")
    for L in (8, 16, 32, 64):
        mu = F(2) ** L
        raw = (1, [(0, 0, (F(1), F(1), F(0), F(1)))], [True], [mu])  # min(2^L, y + 1)
        net = make_net(*raw)
        x = lfp_bruteforce(net)
        assert show(x) == [str(mu)]
        red = reduce_network(net, positivity(net), [True])
        box = (dec(mu) / 2 ** 70, dec(mu) * 2)
        y = [dec(mu) / 2]
        r = log_residual(red, y, box)
        d = log_dist(y, [dec(mu)])
        cond = prop_r_constants(red, box)
        print(f"   L={L:2d}: min(2^L, y+1) at y = 2^(L-1): residual {float(r):.3e},"
              f" distance {float(d):.3f}, ratio {float(d / r):.3e};"
              f" eps0 {cond.eps0:.2e} (< residual: no contradiction)")
        assert r > Decimal(cond.eps0)
    for L in (8, 16, 32):
        g = 1 - F(1, 2 ** L)
        raw = (1, [(0, 0, (g, F(1), F(0), F(1)))], [False], [F(0)])  # max(0, (1-2^-L) y + 1)
        net = make_net(*raw)
        x = lfp_bruteforce(net)
        assert show(x) == [str(F(2) ** L)]
        red = reduce_network(net, positivity(net), [True])
        box = (Decimal(1) / 2, dec(F(2) ** L) * 4)
        y = [dec(F(2) ** (L + 1))]
        r = log_residual(red, y, box)
        d = log_dist(y, [dec(x[0])])
        cond = prop_r_constants(red, box)
        print(f"   L={L:2d}: max(0, (1-2^-L)y + 1) at y = 2x*: residual {float(r):.3e},"
              f" ratio {float(d / r):.3e}, kappa = 2p/h(0) = {cond.kappa:.3e}")


def e3_positivity():
    print("E3. Without the positivity reduction the box operator has the wrong fixed point.")
    raw = (1, [(0, 0, (F(2), F(0), F(0), F(1)))], [True], [F(1)])  # min(1, 2y)
    net = make_net(*raw)
    x = lfp_bruteforce(net)
    assert show(x) == ["0"]
    assert not positivity(net)[0]
    red = reduce_network(net, [True], [True])  # mutant: keep the zero vertex
    box = (Decimal("1e-30"), Decimal(10))
    y = [Decimal(1)]
    assert log_residual(red, y, box) == 0
    y2 = [Decimal("0.5")]
    for _ in range(200):
        y2 = red_bellman(red, y2, box)
    got, _ = recover(net, [True], [True], red, y2, Decimal("0.1"))
    assert show(got) == ["1"]
    print("   min(1, 2y): x* = 0; clamped log operator on [1e-30, 10] has the single fixed"
          " point 1;", "recovery without the reduction returns", show(got))


def e4_small_cap():
    print("E4. Capping instead of a finiteness oracle needs a large cap.")
    # v0 Max: max(0, 2 x0 + 1) (infinite); v1 Min: min(14/5, 3 x0 / (x0 + 1)).
    raw = (2, [(0, 0, (F(2), F(1), F(0), F(1))), (0, 1, (F(3), F(0), F(1), F(1)))],
           [False, True], [F(0), F(14, 5)])
    net = make_net(*raw)
    x = lfp_bruteforce(net)
    assert show(x) == ["oo", "14/5"]
    pos = positivity(net)
    red = reduce_network(net, pos, [True, True])
    for M in (F(10), F(10 ** 6)):
        box = (Decimal("0.1"), dec(M))
        y = [dec(M), min(Decimal(14) / 5, 3 * dec(M) / (dec(M) + 1))]
        assert log_residual(red, y, box) < Decimal("1e-50")
        got, tau = recover(net, pos, [True, True], red, y, Decimal("0.01"))
        ok = same(got, x)
        print(f"   cap M = {M}: x^M = ({float(y[0]):.4g}, {float(y[1]):.6g}); recovered",
              show(got), "correct" if ok else "WRONG")
        assert ok == (M > 14)


def e5_pair_route():
    print("E5. Evaluating one tight pair by its functional graph takes the wrong holonomy root.")
    raw = (1, [(0, 0, (F(2), F(0), F(1), F(1)))], [False], [F(1)])  # max(1, 2y/(y+1))
    net = make_net(*raw)
    x = lfp_bruteforce(net)
    assert show(x) == ["1"]
    import min_max_networks as mm
    pair = mm.evaluate(net, [0])
    assert show(pair) == ["0"]
    print("   max(1, 2y/(y+1)): x* = 1, the loop is tight, its holonomy fixes 0 and 1;",
          "the pair (loop) evaluates to", show(pair), "; the T5B route returns",
          show(lfp_max_only(net, [None], "t5b")))
    pos = positivity(net)
    red = reduce_network(net, pos, [True])
    box = (Decimal("0.25"), Decimal(4))
    cond = prop_r_constants(red, box)
    print(f"   (K) fails here (h(0)=0, h(1)=1) but Proposition R applies: kappa={cond.kappa},"
          f" eps0={cond.eps0:.3g}")


def e6_min_avoids():
    print("E6. Q1: Min avoids an expanding loop (not a discounted game).")
    # v0 Min: min(10, 2 x0 + 1, x1); v1 Max: max(1, x0/2 + 1)
    raw = (2, [(0, 0, (F(2), F(1), F(0), F(1))), (1, 0, ID), (0, 1, (F(1, 2), F(1), F(0), F(1)))],
           [True, False], [F(10), F(1)])
    net = make_net(*raw)
    x = lfp_bruteforce(net)
    assert show(x) == ["2", "2"]
    pos = positivity(net)
    red = reduce_network(net, pos, [True, True])
    box = (Decimal("0.5"), Decimal(8))
    y = [Decimal("2.0000001"), Decimal("1.9999999")]
    got, tau = recover(net, pos, [True, True], red, y, option_gap(net, x) / 2)
    assert same(got, x)
    cond = prop_r_constants(red, box)
    print("   x* =", show(x), f"; recovered exactly from a point at distance 1e-7;"
          f" kappa={cond.kappa:.3g}, eps0={cond.eps0:.3g}, gap={float(option_gap(net, x)):.3g}")


if __name__ == "__main__":
    e1_identity_cycle()
    e2_ill_conditioned()
    e3_positivity()
    e4_small_cap()
    e5_pair_route()
    e6_min_avoids()
    print("All examples behaved as stated.")
