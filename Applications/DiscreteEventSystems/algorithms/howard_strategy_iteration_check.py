#!/usr/bin/env python3
"""Check the lexicographic and strategy-iteration lower bounds of howard-iterations.md in exact arithmetic.

The lexicographic lower bound: Howard's lexicographic rule L on the gated family makes exactly 6*2^d + 3
improvements, with a unique maximizer at every switching vertex.  The strategy-iteration lower bound: the library's
strategy iteration (max_coupled_networks.solve), from its all-floor start, makes exactly
6*2^d + 4 improvements on a discounted affine network of 209d vertices and on its strictly
concave Riccati conjugate, and the nested strategy iteration (min_max_networks.solve) makes
6*2^d + 5 outer evaluations on a two-player network under (K).  For each size d this script:

  1. replays rule L on the gated family and checks every claim of the proof of the lexicographic lower bound at
     every step: the invariant after 3n improvements (opposite suffix three), the exact policy
     after each improvement of a passage, the identities (root) and (head), the gaps P_k, the
     bound on exits, the copy and carry comparisons, the growth of Z, the first-update
     comparisons, the closing advantage, the gain change with its suffix update and gate
     choices, and the six final improvements (the table, the gate scores, the head biases,
     the exceptional root, the closing advantages, stationarity); and, at every policy, that a
     switching vertex has a unique maximizer, that targets compared at equal gain lie in one
     basin, and the smallest strict margin of the chosen move;
  2. checks that the rule-L word does not depend on the normalization of the bias;
  3. checks the perturbation lemma: on the perturbed weights the word is the same and EVERY vertex of EVERY
     policy, the stopping one included, has a unique lexicographic maximizer; means and biases
     move by at most 5 delta and 10 N delta; the ties of the unperturbed run are exactly the
     three classes of the proof, each kept at the incumbent; and the gate comparisons that
     the proof lists hold at every evaluation of the counting phase;
  4. checks that the direct transfer fails: at the start policy, discounting turns the tie
     between reset (-24) and advance (-24 gamma) into a strict preference for the advance;
  5. checks the discount: with gamma = 1 - 2^-k, discounted Howard on the perturbed weights
     reproduces the whole word with a unique maximizer at every vertex of every policy, and on
     the original weights from pi_3 it reproduces the remaining 6*2^d improvements.  The
     default k = 4d + 45 exceeds the smallest working k (46, 50, 54, 57 for d = 2..5) by at
     least 7; the proven K = 2N + 3 + ceil(log2((N + 1) W)) is also checked at the smallest
     size, and with --proven-discount at every size;
  6. builds the network of the strategy-iteration lower bound (installation gadget, zero floors, slopes in (0, 1),
     positive shifts) and runs the library's solvers on it, recording every evaluation: the
     first improvement installs the start policy, helpers keep their edges, every action's
     composite score is r + gamma x_u, every vertex has a unique maximizer, the policies
     follow the rule-L word, and the counts are 6*2^d + 4; the Riccati conjugate gives the
     same run with values h(x); the two-player variant in which Min's minimizing moves change
     (all 154d helpers Min, one extra Max vertex z) gives 6*2^d + 5 outer evaluations, with
     the ceiling S computed from the split network before the z-edges are added.  With
     --nested-basic the 55d-Min version is run too (slow: about 2.5 minutes at d = 2, in the
     solver's finite start);
  7. plants four wrong claims (suffix two instead of three, 3 rho for the exceptional exit,
     carry with -7, closing with m = 6d when building B) and requires each to be reported.

The default sizes are d = 2..5, with the solver runs of part 6 for d = 2..4 (about three
minutes in all, most of it in the library's solvers).  --large adds d = 6, 7 to parts 1-5 and
the solver runs at d = 5.  Explicit sizes d >= 2 can be given instead, and then every part runs
at each of them.  Any discrepancy is printed and the script exits with status 1.

usage: python3 howard_strategy_iteration_check.py [--large] [--proven-discount]
           [--nested-basic] [--discount-bits k] [d ...]
"""

from __future__ import annotations

import argparse
import contextlib
import io
import math
import sys
import time
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parents[1] / "RiccatiFiltering" / "algorithms")]

import howard_iterations as howard  # noqa: E402
import max_coupled_networks as mx  # noqa: E402
import min_max_networks as mm  # noqa: E402
from howard_gated_proof_check import Instance, zeros_below  # noqa: E402

FAILURES: list[str] = []
CHECKS = [0]


def check(condition: bool, message: str) -> None:
    CHECKS[0] += 1
    if not condition:
        FAILURES.append(message)
        if len(FAILURES) < 60:
            print("DISCREPANCY:", message, flush=True)


def lex_trace(moves, start, norm: str = "first0"):
    """The run of rule L: (policy, mean, bias, closed walks) of every policy."""
    policy = list(start)
    trace = []
    while True:
        mean, bias, walks = howard.evaluate(moves, policy, norm)
        trace.append((list(policy), mean, bias, walks))
        new, _, _ = howard.improve(moves, policy, mean, bias, rule="lex")
        if new == policy:
            return trace
        policy = new


def basins(moves, policy) -> list[int]:
    """Each vertex labelled by the least vertex of the closed walk its play reaches."""
    succ = [moves[v][policy[v]][0] for v in range(len(moves))]
    label: list[int | None] = [None] * len(moves)
    for s in range(len(moves)):
        path, v, seen = [], s, set()
        while label[v] is None and v not in seen:
            seen.add(v)
            path.append(v)
            v = succ[v]
        lab = min(path[path.index(v):]) if label[v] is None else label[v]
        for u in path:
            label[u] = lab
    return label  # type: ignore[return-value]


# --- Part 1: the lexicographic lower bound, claim by claim ---------------------------------


def verify_rule_l(d: int, plant: str | None = None) -> dict:
    """Check every claim of the proof of the lexicographic lower bound along the rule-L run of size d.  With
    `plant`, one expectation is deliberately wrong."""
    inst = Instance(d)
    moves = inst.moves
    unit = d * 2 ** (d + 1)
    trace = lex_trace(moves, inst.start)
    T = len(trace) - 1
    check(T == 6 * 2 ** d + 3, f"d={d}: {T} improvements")
    passes = 2 ** (d + 1) - 1
    st: dict = {k: None for k in ("minP", "minBuildGap", "minZgrowB", "minZgrowA", "minCarry",
                                  "maxExitMinusInc", "minGainGap", "minBiasGap")}
    st.update(ties=[], switchTies=[], gateSwitches=[])

    def upd(key, value, pick):
        st[key] = value if st[key] is None else pick(st[key], value)

    def app(state, v, a):
        _, mean, bias, _ = state
        t, w = moves[v][a]
        return w - mean[t] + bias[t]

    def name(v):
        return inst.names[v] if v < len(inst.names) else ("gate", inst.names[inst.owner[v]])

    # Generic claims at every policy.
    for t, state in enumerate(trace):
        policy, mean, bias, walks = state
        check(len(walks) <= 2 and len({m for _, m in walks}) == len(walks),
              f"d={d} t={t}: closed walks {[(len(c), m) for c, m in walks]}")
        lab = basins(moves, policy)
        nxt = trace[t + 1][0] if t < T else policy
        for v in range(len(moves)):
            keys = [(mean[x], w - mean[x] + bias[x]) for x, w in moves[v]]
            best = max(keys)
            arg = [a for a, k in enumerate(keys) if k == best]
            for a in range(len(keys)):
                for a2 in range(a + 1, len(keys)):
                    if keys[a][0] == keys[a2][0]:
                        check(lab[moves[v][a][0]] == lab[moves[v][a2][0]],
                              f"d={d} t={t} {name(v)}: equal-gain targets in two basins")
            if nxt[v] != policy[v]:
                check(arg == [nxt[v]], f"d={d} t={t}: switching {name(v)} has maximizers {arg}")
                if len(arg) > 1:
                    st["switchTies"].append((t, v))
            elif len(arg) > 1:
                check(policy[v] in arg, f"d={d} t={t}: {name(v)} kept a non-maximal move")
                st["ties"].append((t, v, tuple(arg)))
            win = nxt[v]
            for a, k in enumerate(keys):
                if a == win or k == keys[win]:
                    continue
                check(keys[win] > k, f"d={d} t={t}: chosen move not maximal at {name(v)}")
                if k[0] != keys[win][0]:
                    upd("minGainGap", (keys[win][0] - k[0]) * unit, min)
                else:
                    upd("minBiasGap", (keys[win][1] - k[1]) * unit, min)

    def roots_heads(ring):
        return ([inst.lane(ring, k, p, 0) for k in range(inst.blocks(ring)) for p in (0, 1)]
                + [inst.head(ring, k) for k in range(inst.blocks(ring))])

    def exit_bound(state, ring, label):
        """The bound on exits from the active ring, as in the proof of the two-case lower bound."""
        _, mean, bias, walks = state
        members = set(inst.ring(ring))
        on = [v for c, _ in walks for v, _ in c if v in members]
        low = min(bias[v] for v in on)
        check(max(bias[v] for v in on) - low <= 17 * d + 1, f"{label}: span on the closed walk")
        check(max(bias[v] for v in roots_heads(ring)) - low <= 17 * d + 18,
              f"{label}: a root or head above 17d + 18")
        check(min(bias[v] for v in inst.ring(ring)) - low >= -25, f"{label}: a bias below -25")
        for v in inst.ring(ring):
            a = app(state, v, 2)
            check(a < bias[v], f"{label}: the exit of {name(v)} is not worse")
            upd("maxExitMinusInc", a - bias[v], max)
            check(a - low <= 34 * d + 18 - 128 * d, f"{label}: exit appraisal {a - low}")

    def root_identities(state, ring, b, mu, label):
        _, _, bias, _ = state
        n = inst.blocks(ring)
        X = [bias[inst.lane(ring, k, b[k % d], 0)] for k in range(n)]
        H = [bias[inst.head(ring, k)] for k in range(n)]
        r = [inst.last_weight(ring, k, b[k % d]) for k in range(n)]
        for k in range(n):
            check(X[k] == H[k] + r[k] - 5 * mu, f"{label}: X_k = H_k + r_k - 5 mu at k={k}")
            check(H[k - 1] == X[k] - mu, f"{label}: H_(k-1) = X_k - mu at k={k}")
            gap = X[k] - bias[inst.lane(ring, k, 1 - b[k % d], 0)]
            check(gap == 24 + r[k] - 4 * mu and gap > 7, f"{label}: P_k = {gap} at k={k}")
            upd("minP", gap, min)
        return X, H

    def suffix_comparisons(state, ring, b, mu, label):
        """Reset against advance on the opposite lanes: each suffix grows by exactly one."""
        policy = state[0]
        lengths = []
        for k in range(inst.blocks(ring)):
            p = 1 - b[k % d]
            s = inst.lane_state(policy, ring, k, p)
            check(isinstance(s, int), f"{label}: opposite lane {k} is {s}")
            if not isinstance(s, int):
                continue
            rp = inst.last_weight(ring, k, p)
            for j in range(5):
                v = inst.lane(ring, k, p, j)
                adv, rst = app(state, v, 1), app(state, v, 0)
                if j == 4:
                    check(adv > rst, f"{label}: j=4 advance not better at k={k}")
                elif j + 1 >= 5 - s:
                    check(adv - rst == 24 + rp - (4 - j) * mu,
                          f"{label}: completing beats reset by {adv - rst} at k={k} j={j}")
                else:
                    check(rst - adv == mu, f"{label}: reset - advance {rst - adv} at k={k} j={j}")
            lengths.append(s)
        return lengths

    # The counting passages.
    for n in range(passes):
        t = 3 * n
        S0 = trace[t]
        pol, mean, bias, walks = S0
        old, new = ("A", "B") if n % 2 == 0 else ("B", "A")
        b = inst.bits(n // 2)
        bn = inst.bits(((n + 1) // 2) % 2 ** d)
        lab = f"d={d} n={n} t={t}"
        opp = 0 if n == 0 else (2 if plant == "suffix" else 3)
        check(len(walks) == 1 and walks[0][0] == howard.encoded_cycle(d, n, inst.at),
              f"{lab}: the closed walk is not C_n")
        mu = walks[0][1]
        check(mu == (inst.mean_A(n // 2) if old == "A" else inst.mean_B(n // 2)), f"{lab}: mean")
        check(mu < Fraction(1, 6 * d), f"{lab}: mu >= 1/(6d)")
        want = inst.ring_policy(old, b, opp, "close")
        want.update(inst.exit_policy(new))
        wrong = [(inst.names[v], pol[v], a) for v, a in want.items() if pol[v] != a]
        check(not wrong, f"{lab}: invariant fails {wrong[:4]}")
        if old == "B":
            for v, g in inst.gate.items():
                a0, a1 = app(S0, g, 0), app(S0, g, 1)
                check(a0 != a1 and app(S0, g, pol[g]) == max(a0, a1),
                      f"{lab}: the gate of {name(v)} is not the unique best crossing")
        exit_bound(S0, old, lab)
        X, _ = root_identities(S0, old, b, mu, lab)
        suffix_comparisons(S0, old, b, mu, lab)
        size = inst.blocks(new)
        Z, Zp = [], []
        for h in range(size):
            zp = [bias[inst.lane(new, h, p, 0)] for p in (0, 1)]
            for p in (0, 1):
                for j in range(5):
                    check(bias[inst.lane(new, h, p, j)] == zp[p] + j, f"{lab}: lane bias h={h}")
            check(bias[inst.head(new, h)] == max(zp) + 24 - mu, f"{lab}: (head) at h={h}")
            Z.append(max(zp))
            Zp.append(zp)
        if new == "B":
            for k in range(size):
                check(Z[k] == inst.K(k) + X[k % d] - mu, f"{lab}: Z_k at k={k}")
                gap = Zp[k][b[k % d]] - Zp[k][1 - b[k % d]]
                check(gap > 7 and bn[k % d] == b[k % d], f"{lab}: copy gap {gap} at k={k}")
                upd("minBuildGap", gap, min)
        else:
            u = 6 * d * mu
            check(0 < u < 1, f"{lab}: u = {u}")
            for i in range(d):
                z = zeros_below(b, i)
                check(X[d + i] - X[i] == u + 16 * z, f"{lab}: (difference) at i={i}")
                carry = Zp[i][b[i]] - Zp[i][1 - b[i]]
                pred = min(24 + inst.last_weight("B", d + i, b[i]) - 4 * mu,
                           16 * z + u - (7 if plant == "carry" else 8))
                check(carry == pred, f"{lab}: carry {carry} != {pred} at i={i}")
                check(abs(carry) > 7, f"{lab}: |carry| <= 7 at i={i}")
                upd("minCarry", abs(carry), min)
                check((bn[i] != b[i]) == (z == 0) == (carry < 0), f"{lab}: increment at i={i}")
        for h in range(size - 1):
            check(Z[h + 1] - Z[h] >= 63, f"{lab}: Z growth {Z[h + 1] - Z[h]} at h={h}")
            upd("minZgrowB" if new == "B" else "minZgrowA", Z[h + 1] - Z[h], min)
        # The first update in the ring being built.
        for h in range(size):
            for p in (0, 1):
                for j in range(5):
                    v = inst.lane(new, h, p, j)
                    adv, rst, ex = app(S0, v, 1), app(S0, v, 0), app(S0, v, 2)
                    check(ex == bias[v], f"{lab}: a vertex being built does not exit")
                    if j < 4:
                        check(rst - adv == Z[h] - Zp[h][p] - (j + 1) - mu,
                              f"{lab}: reset - advance at h={h} p={p} j={j}")
                        check(adv - ex == 1 - mu, f"{lab}: advance - exit at h={h} p={p} j={j}")
                    else:
                        check(adv > rst and adv > ex, f"{lab}: j=4 advance does not win")
            hv = inst.head(new, h)
            nb = bn[(h + 1) % d]
            check(app(S0, hv, nb) - app(S0, hv, 1 - nb) > 7, f"{lab}: head {h} root gap")
            adv = app(S0, hv, nb) - bias[hv]
            check(adv == Zp[(h + 1) % size][nb] - Z[h] - 24, f"{lab}: head {h} minus exit")
            check(adv > 0 if h < size - 1 else adv < 0, f"{lab}: head {h} against its exit")
        # The policy after the first update.
        S1 = trace[t + 1]
        p1 = S1[0]
        l1 = f"d={d} n={n} t={t + 1}"
        want = inst.ring_policy(new, bn, 1, "exit")
        want.update(inst.ring_policy(old, b, opp + 1, "close"))
        wrong = [(inst.names[v], p1[v], a) for v, a in want.items() if p1[v] != a]
        check(not wrong, f"{l1}: first update differs {wrong[:4]}")
        if new == "A":
            check(all(p1[g] == pol[g] for g in inst.gate.values()), f"{l1}: gates moved")
        check(len(S1[3]) == 1 and S1[3][0][0] == walks[0][0], f"{l1}: closed walk changed")
        exit_bound(S1, old, l1)
        root_identities(S1, old, b, mu, l1)
        suffix_comparisons(S1, old, b, mu, l1)
        for v in roots_heads(old):
            check(S1[2][v] == bias[v], f"{l1}: entering target {name(v)} changed")
        for v in inst.ring(new):
            check(app(S1, v, 2) == app(S0, v, 2), f"{l1}: exit appraisal changed")
            if p1[v] != pol[v]:
                check(S1[2][v] > app(S1, v, 2), f"{l1}: switched {name(v)} not above its exit")
        last = inst.head(new, size - 1)
        mnew = inst.mean_A((n + 1) // 2) if new == "A" else inst.mean_B(n // 2)
        m = 6 * d if (new == "A" or plant == "close") else 18 * d
        close = app(S1, last, bn[0]) - S1[2][last]
        check(close == m * (mnew - mu), f"{l1}: closing advantage {close} != m(mu' - mu)")
        check(mnew - mu == Fraction(1, 2 ** (d + 1) * 6 * d), f"{l1}: mean difference")
        check(app(S1, last, 1 - bn[0]) < app(S1, last, bn[0]), f"{l1}: opposite closing")
        # The policy after the second update.
        S2 = trace[t + 2]
        p2 = S2[0]
        l2 = f"d={d} n={n} t={t + 2}"
        want = inst.ring_policy(new, bn, 2, "close")
        want.update(inst.ring_policy(old, b, opp + 2, "close"))
        wrong = [(inst.names[v], p2[v], a) for v, a in want.items() if p2[v] != a]
        check(not wrong, f"{l2}: second update differs {wrong[:4]}")
        if new == "A":
            check(all(p2[g] == pol[g] for g in inst.gate.values()), f"{l2}: gates moved")
        check(len(S2[3]) == 2 and {c for c, _ in S2[3]} == {
            howard.encoded_cycle(d, n, inst.at), howard.encoded_cycle(d, n + 1, inst.at)},
            f"{l2}: the closed walks are not C_n, C_(n+1)")
        # The third update: the gain change with simultaneous bias updates.
        m2 = S2[1]
        check(m2[inst.head(new, 0)] == mnew and m2[inst.head(old, 0)] == mu, f"{l2}: means")
        for v in inst.ring(old):
            ks = [(m2[x], w - m2[x] + S2[2][x]) for x, w in moves[v]]
            check(ks[2][0] > ks[0][0] and ks[2][0] > ks[1][0],
                  f"{l2}: the exit of {name(v)} is not the unique move of higher gain")
        for v in inst.ring(new):
            check(m2[moves[v][2][0]] < mnew, f"{l2}: an exit of the new ring rises")
        root_identities(S2, new, bn, mnew, l2)
        check(all(s == 2 for s in suffix_comparisons(S2, new, bn, mnew, l2)),
              f"{l2}: new suffix not 2")
        S3 = trace[t + 3]
        p3 = S3[0]
        switched = {v for v in range(len(moves)) if p3[v] != p2[v]}
        expected = set(inst.ring(old)) | {inst.lane(new, k, 1 - bn[k % d], 2)
                                          for k in range(size)}
        check(switched - expected <= set(inst.owner), f"{l2}: unexpected switches "
              f"{[name(v) for v in switched - expected - set(inst.owner)][:4]}")
        check(expected <= switched, f"{l2}: expected switches missing")
        h0 = inst.head(new, 0)
        for v in roots_heads(new):
            check(S3[2][v] - S3[2][h0] == S2[2][v] - S2[2][h0],
                  f"{l2}: a root or head difference of the new ring changed")
        if new == "B":
            for v, g in inst.gate.items():
                check(m2[moves[g][0][0]] == mnew == m2[moves[g][1][0]],
                      f"{l2}: gate targets not in the new basin")
                a0, a1 = app(S2, g, 0), app(S2, g, 1)
                check(a0 != a1 and p3[g] == (0 if a0 > a1 else 1),
                      f"{l2}: gate of {name(v)} not best by the closed B biases")
                check(app(S3, g, 0) - app(S3, g, 1) == a0 - a1, f"{l2}: gate comparison moved")
        else:
            st["gateSwitches"].append(len(switched & set(inst.owner)))
    # The six final improvements.
    t0 = 3 * passes
    check(T == t0 + 6, f"d={d}: tail length {T - t0}")
    mu_star = inst.mean_B(2 ** d - 1)
    check(6 * d * mu_star == 1 - Fraction(1, 2 ** (d + 1)), f"d={d}: mu_*")
    rho = (16 + inst.eps) / 18
    check(6 * d * rho == Fraction(16 * d, 3) + Fraction(1, 2 ** (d + 1)), f"d={d}: 6d rho")
    check(6 * d * rho not in (8, 24) and 6 * d * rho > 8, f"d={d}: 6d rho against 8 and 24")
    fl = [Fraction(2) ** (i - d) for i in range(d)]
    b_zero = [3, 4, 5, 5, 5, 5, 5]
    a_one = ["exit", 1, 2, 3, 4, 5, 5]
    for s in range(7):
        S = trace[t0 + s]
        pol, mean, bias, walks = S
        lab = f"d={d} s={s}"
        check(len(walks) == 1 and len(set(mean)) == 1, f"{lab}: closed walks")
        mu = mean[0]
        check(mu == (mu_star if s <= 2 else rho), f"{lab}: mean {mu}")
        for k in range(3 * d):
            check(inst.lane_state(pol, "B", k, 0) == b_zero[s], f"{lab}: B lane 0 at k={k}")
            check(inst.lane_state(pol, "B", k, 1) == 5, f"{lab}: B lane 1 at k={k}")
            want_head = 0 if (s >= 3 and 2 * d - 1 <= k <= 3 * d - 2) else 1
            check(pol[inst.head("B", k)] == want_head, f"{lab}: B head {k}")
        for i in range(d):
            ls = inst.lane_state(pol, "A", i, 1)
            if s == 4 and i == d - 1:
                check(ls == (2, 1, 1, 1, 1), f"{lab}: the exceptional root at d-1: {ls}")
            else:
                check(ls == a_one[s], f"{lab}: A lane 1 at i={i}: {ls}")
            check(inst.lane_state(pol, "A", i, 0) == ("exit" if s == 0 else 5), f"{lab}: A lane 0")
            want_head = 2 if (s == 0 or i == d - 1) else (1 if s == 6 else 0)
            check(pol[inst.head("A", i)] == want_head, f"{lab}: A head {i}")
        u = 6 * d * mu
        X0 = bias[inst.lane("B", 0, 1, 0)]
        for k in range(2 * d + 1):
            check(k == 2 * d or pol[inst.head("B", k - 1)] == 1, f"{lab}: lane 1 selected")
            sel = pol[inst.head("B", k - 1)]
            check(bias[inst.lane("B", k, sel, 0)] - X0 == 6 * k * mu, f"{lab}: X_k at k={k}")
        D0s = {bias[inst.lane("B", i, 1, 0)] - bias[inst.lane("B", i, 0, 0)] for i in range(d)}
        D1s = {bias[inst.lane("B", d + i, 1, 0)] - bias[inst.lane("B", d + i, 0, 0)]
               for i in range(d)}
        check(len(D0s) == 1 and len(D1s) == 1, f"{lab}: deficits not uniform")
        D0, D1 = min(D0s), min(D1s)
        if s <= 1:
            check(D0 == 24 - 4 * mu == D1, f"{lab}: D = {D0}, {D1}")
        else:
            check(D0 == 0 and D1 == 16, f"{lab}: D = {D0}, {D1}")
        table = {0: (u - D1, Fraction(8)), 1: (u, 8 - D0), "h": (u, Fraction(8))}
        chosen: dict = {0: set(), 1: set(), "h": set()}
        e = {}
        for i in range(d):
            Fi = inst.K(i) + 6 * i * mu
            for p in (0, 1):
                for j in range(5):
                    v = inst.lane("A", i, p, j)
                    g = inst.gate[v]
                    common = inst.K(i) + j - mu + 6 * i * mu + X0
                    ent = (app(S, g, 0) - common, app(S, g, 1) - common)
                    check(ent == table[p], f"{lab}: gate scores lane {p} at {(i, j)}: {ent}")
                    chosen[p].add(pol[g])
                    e[(i, p, j)] = ent[pol[g]]
                    check(app(S, v, 2) - X0 == Fi + j + ent[pol[g]] - 2 * mu,
                          f"{lab}: exit appraisal at {(i, p, j)}")
            v = inst.head("A", i)
            g = inst.gate[v]
            common = inst.K(i) + 24 - 2 * mu + 6 * i * mu + X0
            ent = (app(S, g, 0) - common, app(S, g, 1) - common)
            check(ent == table["h"], f"{lab}: gate scores of head {i}")
            chosen["h"].add(pol[g])
            e[("h", i)] = ent[pol[g]]
            check(app(S, v, 2) - X0 == Fi + 24 + ent[pol[g]] - 3 * mu, f"{lab}: head exit")
        ch = {k: sorted(x) for k, x in chosen.items()}
        if s <= 2:
            check(ch == {0: [1], 1: [0], "h": [1]}, f"{lab}: gate choices {ch}")
        elif s == 3:
            check(ch == {0: [1], 1: [1], "h": [1]}, f"{lab}: gate choices {ch}")
        else:
            for k in (0, 1, "h"):
                a, a2 = table[k]
                check(a != a2 and ch[k] == [0 if a > a2 else 1], f"{lab}: gate row {k}")
        ehs = {e[("h", i)] for i in range(d)}
        check(len(ehs) == 1, f"{lab}: e_h not uniform")
        eh = min(ehs)
        check(all(e[(i, p, j)] <= eh for i in range(d) for p in (0, 1) for j in range(5)),
              f"{lab}: e_p > e_h")
        e1 = {e[(i, 1, j)] for i in range(d) for j in range(5)}
        if 1 <= s <= 2:
            check(e1 == {u} and eh == 8, f"{lab}: e_1, e_h = {e1}, {eh}")
        if s == 3:
            check(e1 == {Fraction(8)} and eh == 8, f"{lab}: e_1, e_h = {e1}, {eh}")
        if s == 4:
            check(e1 == {u} and eh == u, f"{lab}: e_1, e_h = {e1}, {eh}")
        if s >= 1:
            H = {}
            for i in range(d):
                Fi = inst.K(i) + 6 * i * mu
                hv = inst.head("A", i)
                H[i] = bias[hv] - X0
                if s <= 5:
                    check(H[i] == Fi + 64 * (d - 1 - i) + 24 + eh - 3 * mu, f"{lab}: H_{i}")
                    check(bias[hv] - app(S, hv, 2) == 64 * (d - 1 - i),
                          f"{lab}: head {i} against its exit")
                for p in (0, 1):
                    ls = inst.lane_state(pol, "A", i, p)
                    for j in range(5):
                        v = inst.lane("A", i, p, j)
                        ex, adv, rst = app(S, v, 2), app(S, v, 1), app(S, v, 0)
                        full = (j == 4 or (isinstance(ls, int) and j + 1 >= 5 - ls)
                                or ls == (2, 1, 1, 1, 1))
                        if full:
                            check(adv - X0 >= H[i] - (5 - j) * mu and adv > ex,
                                  f"{lab}: full advance not above the exit at {(i, p, j)}")
                        elif s in (1, 2):
                            check(rst - ex >= 8 - u - j - 2 * mu > 0,
                                  f"{lab}: reset against exit at {(i, p, j)}")
                        elif s == 3:
                            check(j == 0 and p == 1, f"{lab}: resetting successor at {(i, p, j)}")
                            k3 = 3 if plant == "exception" else 2
                            check(ex - rst == k3 * rho - 64 * (d - 1 - i),
                                  f"{lab}: exit - reset {ex - rst} at i={i}")
                        else:
                            check(False, f"{lab}: resetting successor at s >= 4, {(i, p, j)}")
            if s == 4:
                v = inst.lane("A", d - 1, 1, 0)
                gap = bias[inst.lane("A", d - 1, 0, 0)] - bias[v]
                check(gap == 24 - 6 * rho, f"{lab}: exceptional deficit {gap}")
            lastv = inst.head("A", d - 1)
            c0 = app(S, lastv, 0) - bias[lastv]
            c1 = app(S, lastv, 1) - bias[lastv]
            check(c0 < 0 and c1 < 0, f"{lab}: a closing move beats the exit")
            if s <= 5:
                check(c0 == -6 * d * mu, f"{lab}: closing with lane 0")
            if s == 5:
                for i in range(d - 1):
                    hv = inst.head("A", i)
                    check(app(S, hv, 1) - app(S, hv, 0) == fl[i + 1], f"{lab}: f_(i+1) at {i}")
            if s == 6:
                check(c1 == sum(fl) - 6 * d * rho, f"{lab}: closing with lane 1")
        exit_bound(S, "B", lab)
    for s in range(6):
        check(trace[t0 + s][0] != trace[t0 + s + 1][0], f"d={d}: final update {s} changes nothing")
    st["trace"] = trace
    st["T"] = T
    return st


# --- Part 3: the perturbation lemma --------------------------------------------------------


def perturbed(inst: Instance, d: int):
    """Integer weights in units of 1/(d 2^(d+1) 1000 N^3): lane-one advances at j < 4 lose
    delta, the last lane-one advance gains 5 delta, and every gate's first move gains delta."""
    N, unit = 55 * d, d * 2 ** (d + 1)
    scale = 1000 * N ** 3
    out = []
    for v, row in enumerate(inst.moves):
        new = []
        for a, (t, w) in enumerate(row):
            change = 0
            if v >= len(inst.names):
                change = int(a == 0)
            else:
                tag, _, j = inst.names[v]
                if tag in ("sp", "Sp") and a == 1:
                    change = -1 if j < 4 else 5
            scaled = w * unit * scale
            assert scaled.denominator == 1
            new.append((t, int(scaled) + change))
        out.append(new)
    return out, scale


def verify_perturbation(d: int, inst: Instance, trace, ties) -> dict:
    N, unit = 55 * d, d * 2 ** (d + 1)
    word = [s[0] for s in trace]
    T = len(word) - 1
    t0 = 3 * (2 ** (d + 1) - 1)
    fixed, scale = perturbed(inst, d)
    delta = Fraction(1, scale)
    ptrace = lex_trace(fixed, inst.start)
    check([s[0] for s in ptrace] == word, f"d={d}: the perturbed word differs")
    worst = {"mean": Fraction(0), "bias": Fraction(0), "appraisal": Fraction(0)}
    multiple = 0
    for t, (sp, su) in enumerate(zip(ptrace, trace)):
        pol, mean, bias, _ = sp
        _, mu0, b0, _ = su
        win_policy = word[t + 1] if t < T else word[t]
        for v in range(len(fixed)):
            keys = [(mean[x], w - mean[x] + bias[x]) for x, w in fixed[v]]
            arg = [a for a, k in enumerate(keys) if k == max(keys)]
            if arg != [win_policy[v]]:
                multiple += 1
                check(False, f"d={d} t={t}: maximizers {arg} at vertex {v}, "
                             f"expected [{win_policy[v]}]")
            worst["mean"] = max(worst["mean"], abs(mean[v] / scale - mu0[v] * unit))
            worst["bias"] = max(worst["bias"], abs(bias[v] / scale - b0[v] * unit))
            k0 = [(mu0[x], w - mu0[x] + b0[x]) for x, w in inst.moves[v]]
            win = win_policy[v]
            for a in range(len(keys)):
                if a != win and k0[a][0] == k0[win][0]:
                    change = ((keys[win][1] - keys[a][1]) / scale
                              - (k0[win][1] - k0[a][1]) * unit)
                    worst["appraisal"] = max(worst["appraisal"], abs(change))
    check(worst["mean"] <= 5 * delta, f"d={d}: a mean moved by {worst['mean']} > 5 delta")
    check(worst["bias"] <= 10 * N * delta, f"d={d}: a bias moved by {worst['bias']} > 10N delta")
    classes: dict = {1: [], 2: [], 3: [], "other": []}
    for t, v, arg in ties:
        winner = word[t + 1][v] if t < T else word[t][v]
        mean = trace[t][1]
        if v >= len(inst.names):
            tag, i, j = inst.names[inst.owner[v]]
            if tag == "sp" and i == 1 and t == 1 and set(arg) == {0, 1}:
                classes[2].append(j)
                check(winner == 0 == word[t][v], f"d={d}: class-2 tie not kept at the first move")
                continue
        else:
            tag, k, j = inst.names[v]
            if (j < 5 and tag in ("sp", "Sp") and mean[v] == 0 and set(arg) == {0, 1}
                    and (t == 0 and tag == "sp" or t == 1)):
                classes[1].append((t, tag, k, j))
                check(winner == 0 and word[t][inst.moves[v][1][0]] == 0,
                      f"d={d}: class-1 tie at t={t} not a reset before a resetting successor")
                continue
            if (j == 5 and tag == "S" and t >= t0 + 2 and set(arg) == {0, 1}
                    and (k + 1) % (3 * d) < d):
                classes[3].append((t - t0, k))
                check(winner == 1 == word[t][v], f"d={d}: class-3 tie not kept at lane one")
                continue
        classes["other"].append((t, v, arg))
    check(not classes["other"], f"d={d}: unclassified ties {classes['other'][:5]}")
    check(len(classes[1]) == 16 * d, f"d={d}: {len(classes[1])} class-1 ties, not 16d")
    check(sorted(classes[2]) == [0, 1, 2, 3, 4], f"d={d}: class-2 ties {classes[2]}")
    check(len(classes[3]) == 5 * d and {s for s, _ in classes[3]} == {2, 3, 4, 5, 6},
          f"d={d}: class-3 ties {classes[3][:6]}")
    return {"worst": worst, "delta": delta, "multiple": multiple, "fixed": fixed,
            "classes": {k: len(x) for k, x in classes.items() if k != "other"}}


def check_gate_comparisons(d: int, inst: Instance, trace) -> list:
    """The gate comparisons listed in the proof of the perturbation lemma, at every evaluation of the
    counting phase: B completely exiting (E), B encoded with resetting opposite roots (R),
    and B old at a gain change with complete opposite lanes (C)."""
    moves = inst.moves
    zero = []

    def app(state, v, a):
        t, w = moves[v][a]
        return w - state[1][t] + state[2][t]
    for t in range(3 * (2 ** (d + 1) - 1)):
        n, off = divmod(t, 3)
        state = trace[t]
        b = inst.bits(n // 2)
        kind = "E" if (n % 2 == 0 and off == 0) else "C" if (n % 2 == 1 and off == 2) else "R"
        open_lap = n % 2 == 0 and off == 1
        if n % 2 == 0:
            nu = inst.mean_A(n // 2) if off == 1 else inst.mean_B(n // 2)
        else:
            nu = inst.mean_B(n // 2)
        w = 6 * d * nu
        lab = f"d={d} t={t} ({kind})"
        for i in range(d):
            z = zeros_below(b, i)
            for p in (0, 1):
                for j in range(5):
                    g = inst.gate[inst.lane("A", i, p, j)]
                    diff = app(state, g, 0) - app(state, g, 1)
                    if diff == 0:
                        zero.append((t, i, p, j))
                    if kind == "E":
                        rd = (state[2][inst.lane("A", i, p, 0)]
                              - state[2][inst.lane("A", i, 1 - p, 0)])
                        ok = diff == 64 * d - 8 + rd and abs(rd) <= 25
                    elif kind == "R" and p == b[i]:
                        ok = diff == 16 * z + w + 24 - 4 * nu - 8
                    elif kind == "R":
                        ok = (diff == 16 * z + w - (24 - 16 * (1 - b[i]) - 4 * nu) - 8
                              and ((diff - w - 4 * nu) / 16).denominator == 1)
                    else:
                        ok = (diff - (16 * z + w - 8)) in ((0,) if p == b[i] else (16, -16, 0))
                        ok = ok and diff != 0
                    check(ok, f"{lab}: lane gate ({i}, {p}, {j}) first - second = {diff}")
            g = inst.gate[inst.head("A", i)]
            diff = app(state, g, 0) - app(state, g, 1)
            if diff == 0:
                zero.append((t, i, "head"))
            if kind == "E":
                want = 64 * d - 8 if i > 0 else -128 * d - 8
            elif kind == "R":
                want = 16 * z + w - 8 + (Fraction(3, 2 ** (d + 1)) if open_lap and i == 0 else 0)
            else:
                want = 16 * z + w - 8
            check(diff == want, f"{lab}: head gate {i} first - second = {diff} != {want}")
    want_zero = [(1, 1, 1, j) for j in range(5)]
    check(zero == want_zero, f"d={d}: gate equalities {zero}, expected {want_zero}")
    return zero


# --- Parts 4 and 5: discounting ------------------------------------------------------------


def literal_transfer_fails(d: int) -> list:
    inst = Instance(d)
    shift = 3 - min(w for row in inst.moves for _, w in row)
    shifted = [[(x, w + shift) for x, w in row] for row in inst.moves]
    v = inst.lane("A", 0, 1, 0)
    out = []
    for gamma in (Fraction(1, 2), Fraction(99, 100), 1 - Fraction(1, 2 ** 60)):
        values = howard.discounted_values(shifted, inst.start, gamma)
        q = [r + gamma * values[x] - shift / (1 - gamma) for x, r in shifted[v]]
        check(q[0] == -24 and q[1] == -24 * gamma and q[1] > max(q[0], q[2]),
              f"d={d} gamma={gamma}: reset {q[0]}, advance {q[1]}")
        out.append(gamma)
    return out


def discounted_word(moves, word, gamma: Fraction, strict: bool):
    """Discounted Howard along `word`: a switching vertex needs the next move as its unique
    maximizer of r + gamma V(t); a kept vertex needs its move among the maximizers, and alone
    when `strict`.  Returns the first failure (or None) and the number of ties."""
    ties = 0
    for t, policy in enumerate(word):
        nxt = word[t + 1] if t + 1 < len(word) else policy
        values = howard.discounted_values(moves, policy, gamma)
        for v, row in enumerate(moves):
            q = [r + gamma * values[x] for x, r in row]
            arg = [a for a, x in enumerate(q) if x == max(q)]
            if nxt[v] != policy[v] or strict:
                if arg != [nxt[v]]:
                    return (t, v, arg, nxt[v]), ties
            elif policy[v] not in arg:
                return (t, v, arg, policy[v]), ties
            ties += len(arg) > 1
    return None, ties


def proven_bits(fixed) -> int:
    N = len(fixed)
    W = max(abs(w) for row in fixed for _, w in row)
    return 2 * N + 3 + math.ceil(math.log2((N + 1) * W))


# --- Part 6: the library's solvers ---------------------------------------------------------


@contextlib.contextmanager
def recording(module, attribute: str, copy_args):
    """Record every call of module.attribute (arguments copied at call time) and its result."""
    original = getattr(module, attribute)
    calls: list = []

    def wrapper(*args, **kwargs):
        frozen = copy_args(args)
        result = original(*args, **kwargs)
        calls.append((frozen, result))
        return result
    setattr(module, attribute, wrapper)
    try:
        yield calls
    finally:
        setattr(module, attribute, original)


def split_network(fixed, start, bits: int) -> dict:
    """The installation gadget: each move e: v -> u of reward r (shifted to r >= 3) becomes a
    helper y_e with network edges u -> y_e (slope b, shift (r - c_e)/a) and y_e -> v (slope a,
    shift c_e), a = (1 + gamma)/2, b = gamma/a, c_e = 2 on the start move and 1 otherwise."""
    shift = 3 - min(r for row in fixed for _, r in row)
    gamma = 1 - Fraction(1, 2 ** bits)
    a = (1 + gamma) / 2
    b = gamma / a
    n = len(fixed)
    edges, helper, prescribed, reward = [], {}, [], {}
    for v, row in enumerate(fixed):
        for action, (u, r) in enumerate(row):
            y = n + len(prescribed)
            pres = action == start[v]
            prescribed.append(pres)
            c = 2 if pres else 1
            helper[(v, action)] = (y, len(edges))
            reward[(v, action)] = (u, r + shift)
            edges.append((y, v, a, Fraction(c)))
            edges.append((u, y, b, (r + shift - c) / a))
    # The ceiling of the nested versions, from the split network alone: in the variant the
    # z-edges must not enter it, since the relay's shift 4S would make it circular.
    S = 1 + max(s / (1 - g) for _, _, g, s in edges)
    back = {index: action for (v, action), (_, index) in helper.items()}
    return dict(n=n, nv=n + len(prescribed), edges=edges, helper=helper, back=back,
                prescribed=prescribed, reward=reward, gamma=gamma, S=S)


def strongly_connected(count: int, arcs) -> bool:
    adjacency: list[list] = [[] for _ in range(count)]
    for s, t in arcs:
        adjacency[s].append((t, 0))
    return len(howard.components(adjacency)) == 1


def actions_at_originals(net: dict, policy) -> list:
    return [None if policy[v] is None else net["back"][policy[v]] for v in range(net["n"])]


def check_solvers(d: int, fixed, start, word, bits: int, basic: bool) -> dict:
    net = split_network(fixed, start, bits)
    n, nv, edges, S, gamma = net["n"], net["nv"], net["edges"], net["S"], net["gamma"]
    expected = 6 * 2 ** d + 4
    lab = f"d={d} solvers"
    check(nv == 209 * d and len(edges) == 308 * d, f"{lab}: {nv} vertices, {len(edges)} edges")
    check(all(0 < g < 1 and s > 0 for _, _, g, s in edges), f"{lab}: a slope or shift")
    check(strongly_connected(nv, [(s, t) for s, t, _, _ in edges]), f"{lab}: not strongly conn.")
    bit_size = max(max(x.numerator.bit_length(), x.denominator.bit_length())
                   for _, _, g, s in edges for x in (g, s))

    def network(lam: Fraction):
        def mobius(g, s):
            return mx.Mobius.make(g + lam * s, s, lam * (1 - g - lam * s), 1 - lam * s)
        return mx.Network([str(i) for i in range(nv)],
                          [mx.Edge(s, t, mobius(g, s_), str(i))
                           for i, (s, t, g, s_) in enumerate(edges)], [Fraction(0)] * nv)
    affine = network(Fraction(0))
    with recording(mx, "evaluate", lambda args: (list(args[1]), list(args[2]))) as calls:
        solution = mx.solve(affine)
    check(solution.iterations == expected, f"{lab}: {solution.iterations} improvements")
    sequence = []
    for k, ((policy, previous), values) in enumerate(calls):
        sequence.append(actions_at_originals(net, policy))
        check(all(policy[y] is not None for y in range(n, nv)), f"{lab}: a helper left its edge")
        for v, incoming in enumerate(affine.incoming):
            scores = [affine.edges[i].mapping(previous[affine.edges[i].source]) for i in incoming]
            top = max(scores, key=lambda x: x.p)
            arg = [i for i, x in zip(incoming, scores) if mx.compare(x, top) == 0]
            check(len(arg) == 1 and arg == [policy[v]],
                  f"{lab} step {k + 1}: vertex {v} has maximizers {arg}, chose {policy[v]}")
        for (v, action), (y, index) in net["helper"].items():
            u, r = net["reward"][(v, action)]
            score = affine.edges[index].mapping(values[y])
            check(score.q == 0 and score.p == r + gamma * values[u].p,
                  f"{lab} step {k + 1}: composite score at {(v, action)} is not r + gamma x_u")
    check(sequence[:1] == [list(start)], f"{lab}: the first improvement is not the start policy")
    check(sequence == [list(p) for p in word], f"{lab}: the policies leave the rule-L word")
    check(calls[-1][1] == solution.values, f"{lab}: recorded values differ from the solution")
    lam = 1 / (2 * S)
    riccati = mx.solve(network(lam))
    conjugate = (riccati.iterations == expected and riccati.policy == solution.policy and all(
        z.q == 0 and x.q == 0 and z.p == x.p / (1 - lam * x.p)
        for x, z in zip(solution.values, riccati.values)))
    check(conjugate, f"{lab}: the Riccati run is not the conjugate run")
    out = dict(vertices=nv, edges=len(edges), bits=bit_size, iterations=solution.iterations,
               riccati=riccati.iterations)
    out["variant"] = nested(d, net, solution.values, word, variant=True)
    if basic:
        out["basic"] = nested(d, net, solution.values, word, variant=False)
    return out


def nested(d: int, net: dict, reference, word, variant: bool) -> int:
    """The two-player network.  Basic: the 55d prescribed helpers are Min with ceiling S.
    Variant: all 154d helpers are Min with ceiling S, a Max vertex z has the edge
    4S + x_(v0)/2 from v0 = 0, and each nonprescribed helper has the extra edge 1 + z/2."""
    n, nv, edges, S = net["n"], net["nv"], net["edges"], net["S"]
    prescribed = net["prescribed"]
    lab = f"d={d} nested {'variant' if variant else 'basic'}"
    medges = [mm.Edge(s, t, mx.Mobius.make(g, s_, 0, 1), str(i))
              for i, (s, t, g, s_) in enumerate(edges)]
    is_min = [False] * n + ([True] * len(prescribed) if variant else list(prescribed))
    names = [str(i) for i in range(nv)]
    if variant:
        z = nv
        names.append("z")
        is_min.append(False)
        medges.append(mm.Edge(0, z, mx.Mobius.make(Fraction(1, 2), 4 * S, 0, 1), "relay"))
        for k, pres in enumerate(prescribed):
            if not pres:
                medges.append(mm.Edge(z, n + k, mx.Mobius.make(Fraction(1, 2), 1, 0, 1), "start"))
        check(len(names) == 209 * d + 1 and len(medges) == 407 * d + 1,
              f"{lab}: {len(names)} vertices, {len(medges)} edges")
    check(sum(is_min) == (154 * d if variant else 55 * d), f"{lab}: {sum(is_min)} Min vertices")
    check(strongly_connected(len(names), [(e.source, e.target) for e in medges]),
          f"{lab}: not strongly connected")
    network = mm.Network(names, medges, is_min,
                         [mx.Surd(S) if m else mm.ZERO for m in is_min])
    with recording(mm, "best_response", lambda args: list(args[1])) as calls:
        solution = mm.solve(network)
    check(solution.status == "finite", f"{lab}: status {solution.status} ((K) or finiteness)")
    check(solution.outer == 6 * 2 ** d + 5, f"{lab}: {solution.outer} outer evaluations")
    check(solution.values[:nv] == list(reference), f"{lab}: values differ from the one-player run")
    sequence = []
    for k, (sigma, response) in enumerate(calls):
        values = response.values
        if k > 0:
            sequence.append(actions_at_originals(net, sigma))
        for v in range(n, nv):
            if not is_min[v]:
                continue
            options = [None, *network.incoming[v]]
            scores = [network.option_value(v, o, values) for o in options]
            low = min(scores, key=lambda x: x.p)
            attained = [o for o, x in zip(options, scores) if mx.compare(x, low) == 0]
            check(mx.compare(values[v], low) == 0, f"{lab} evaluation {k + 1}: not a best response")
            ordinary = [o for o in network.incoming[v] if medges[o].name != "start"]
            starter = [o for o in network.incoming[v] if medges[o].name == "start"]
            want = starter if (k == 0 and starter) else ordinary
            check(attained == want, f"{lab} evaluation {k + 1}: helper {v} attains {attained}")
        if k == 0:
            check(all(values[v].p == 0 for v in range(n)), f"{lab}: originals not on floors")
        elif variant:
            check(values[nv] == mx.Surd(4 * S + values[0].p / 2), f"{lab}: the value of z")
    check(sequence == [list(p) for p in word], f"{lab}: the outer policies leave the word")
    return solution.outer


# --- Driver --------------------------------------------------------------------------------


PLANTS = {"suffix": "invariant suffix two instead of three",
          "exception": "exceptional exit with 3 rho instead of 2 rho",
          "carry": "carry with 16 z + u - 7",
          "close": "closing advantage with m = 6d when building B"}


def main() -> None:
    parser = argparse.ArgumentParser(description="Check the lexicographic and strategy-iteration lower bounds of the Howard note.")
    parser.add_argument("sizes", type=int, nargs="*")
    parser.add_argument("--large", action="store_true",
                        help="add d = 6, 7, and the solver runs at d = 5")
    parser.add_argument("--proven-discount", action="store_true",
                        help="check the proven discount K at every size (slow)")
    parser.add_argument("--nested-basic", action="store_true",
                        help="also run the 55d-Min nested version (slow)")
    parser.add_argument("--discount-bits", type=int, default=None,
                        help="k in gamma = 1 - 2^-k (default 4d + 45)")
    args = parser.parse_args()
    sizes = args.sizes or list(range(2, 6)) + ([6, 7] if args.large else [])
    if any(d < 2 for d in sizes):
        print("The proofs need d >= 2.")
        sys.exit(2)
    solver_sizes = sizes if args.sizes else [d for d in sizes if d <= (5 if args.large else 4)]
    start = time.time()
    words = {}
    for d in sizes:
        begin, checks_before, failures_before = time.time(), CHECKS[0], len(FAILURES)
        st = verify_rule_l(d)
        trace = st.pop("trace")
        words[d] = [s[0] for s in trace]
        print(f"d = {d} ({time.time() - begin:.1f} s): rule L takes {st['T']} improvements = "
              f"6*2^d + 3; {CHECKS[0] - checks_before} checks, "
              f"{len(FAILURES) - failures_before} discrepancies; switching vertices with two "
              f"maximizers: {len(st['switchTies'])}; ties at the maximum, all kept: "
              f"{len(st['ties'])}; smallest strict margins {st['minGainGap']} (gain) and "
              f"{st['minBiasGap']} (appraisal) in units of 1/(d 2^(d+1)).", flush=True)
        print(f"  margins: P_k >= {float(st['minP']):.4g}, copy gap >= "
              f"{float(st['minBuildGap']):.4g}, |carry| >= {float(st['minCarry']):.4g}, Z growth "
              f">= {float(st['minZgrowB']):.4g} (B) and "
              f"{float(st['minZgrowA']):.4g} (A), exit minus incumbent <= "
              f"{float(st['maxExitMinusInc']):.5g}; gate switches at the gain changes into A: "
              f"{min(st['gateSwitches'])} to {max(st['gateSwitches'])}.", flush=True)
        inst = Instance(d)
        begin = time.time()
        pert = verify_perturbation(d, inst, trace, st["ties"])
        zero = check_gate_comparisons(d, inst, trace)
        delta, worst = pert["delta"], pert["worst"]
        print(f"  perturbation ({time.time() - begin:.1f} s): the same word, and every vertex "
              f"of every policy has a unique maximizer ({pert['multiple']} exceptions); means "
              f"move by <= {float(worst['mean'] / delta):.3f} delta (bound 5), biases by <= "
              f"{float(worst['bias'] / delta):.3f} delta (bound 10N = {550 * d}); ties of the "
              f"original run by class: {pert['classes']}, none other; gate comparisons as "
              f"listed, equal only at {len(zero)} lane gates of A_1 at t = 1.", flush=True)
        bits = args.discount_bits or 4 * d + 45
        begin = time.time()
        gamma = 1 - Fraction(1, 2 ** bits)
        failure, _ = discounted_word(pert["fixed"], words[d], gamma, strict=True)
        check(failure is None, f"d={d}: discount 1 - 2^-{bits} fails at {failure}")
        failure3, ties3 = discounted_word(inst.moves, words[d][3:], gamma, strict=False)
        check(failure3 is None, f"d={d}: from pi_3 on the original weights fails at {failure3}")
        check(len(words[d]) - 4 == 6 * 2 ** d, f"d={d}: {len(words[d]) - 4} after pi_3")
        print(f"  discount 1 - 2^-{bits} ({time.time() - begin:.1f} s): discounted Howard "
              f"repeats the perturbed word with a unique maximizer everywhere; on the original "
              f"weights from pi_3 it repeats the remaining {len(words[d]) - 4} = 6*2^d "
              f"improvements ({ties3} ties, all at the kept move).", flush=True)
        if args.proven_discount or d == min(sizes):
            begin = time.time()
            K = proven_bits(pert["fixed"])
            failure, _ = discounted_word(pert["fixed"], words[d], 1 - Fraction(1, 2 ** K), True)
            check(failure is None, f"d={d}: the proven discount 1 - 2^-{K} fails at {failure}")
            print(f"  proven discount 1 - 2^-{K}, K = 2N + 3 + ceil(log2((N+1)W)) "
                  f"({time.time() - begin:.1f} s): the same.", flush=True)
        if d in solver_sizes:
            begin = time.time()
            out = check_solvers(d, pert["fixed"], inst.start, words[d], bits, args.nested_basic)
            basic = (f"; the basic version ({55 * d} Min) takes {out['basic']}"
                     if "basic" in out else "")
            print(f"  solvers ({time.time() - begin:.1f} s): strategy iteration on "
                  f"{out['vertices']} vertices and {out['edges']} edges (coefficients of at "
                  f"most {out['bits']} bits) takes {out['iterations']} improvements = 6*2^d + 4 "
                  f"along the word, the Riccati conjugate {out['riccati']} with values h(x); the "
                  f"variant with changing Min choices takes {out['variant']} outer "
                  f"evaluations{basic}.", flush=True)
    begin = time.time()
    same = []
    for d in sizes:
        moves, first = howard.gated(d)
        runs = [howard.run(moves, first, rule="lex", norm=norm, keep_trace=True)
                for norm in ("first0", "inherit", "ccgmqwalk")]
        if all([p for p, _, _ in r.trace] == words[d] for r in runs):
            same.append(d)
    check(same == sizes, f"normalization changes the word for d in {set(sizes) - set(same)}")
    print(f"Normalizations first0, inherit, ccgmqwalk ({time.time() - begin:.1f} s): the same "
          f"rule-L word for d = {same}.", flush=True)
    gammas = literal_transfer_fails(min(sizes))
    print(f"Direct transfer, d = {min(sizes)}: at the start policy a lane-one root of A has "
          f"reset -24 and advance -24 gamma (common shift removed), so the advance wins for "
          f"gamma = {', '.join(str(g) if g.denominator < 1000 else '1 - 2^-60' for g in gammas)}.")
    reports = []
    for plant, text in PLANTS.items():
        before, checks = len(FAILURES), CHECKS[0]
        with contextlib.redirect_stdout(io.StringIO()):
            verify_rule_l(2, plant=plant)
        caught = FAILURES[before:]
        del FAILURES[before:]
        CHECKS[0] = checks
        check(bool(caught), f"the planted wrong claim ({text}) was not reported")
        reports.append(f"{text}: {len(caught)}")
    print(f"Planted wrong claims, d = 2, reported: {'; '.join(reports)}.")
    if FAILURES:
        print(f"FAILED: {len(FAILURES)} discrepancies.")
        sys.exit(1)
    print(f"All {CHECKS[0]} checks passed in {time.time() - start:.1f} s.")


if __name__ == "__main__":
    main()
