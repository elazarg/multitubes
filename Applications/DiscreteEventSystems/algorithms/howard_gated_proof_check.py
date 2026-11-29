#!/usr/bin/env python3
"""Check every intermediate claim of the proof of Theorem G of howard-iterations.md.

Runs the CCGMQ rule on the gated family from its start policy with exact rationals, keeps the
policy, means, biases and closed walks of every step, and checks the claims of the proof
against them, at every step:

  1. the three-step invariant after 3n improvements;
  2. the exact policy after each of the three improvements of a passage, with no other switch;
  3. the identities (root), (head), (difference) and (carry), the gaps P_k > 7, the growth of
     the root biases Z (at least 63 when building B, 64 when building A), the wrap-around head,
     the bound on exits from the active ring, the closing advantage (close), the gate table on
     the open and on the closed lap, and the single gate equality, at nu = 0;
  4. the six final improvements: the table of policy shapes, (tailgate), (tailhead), the
     closing advantages, stationarity and 6d rho > 8;
  5. the max-plus matrix: its duplicate moves, 146d entries, and the same run;
  6. Corollary G1 (no early approximation): means never decrease, every mean stays below
     1/(6d) for the first H = 6*2^d - 3 improvements, the final means are rho at every vertex
     and agree with Karp's algorithm, and all means first reach rho/2 at improvement H + 4;
  7. Corollary G2 (positive integer weights): the weights Q(w + 256d) + 1, Q = d*2^(d+1), are
     positive integers and give the same policy sequence;
  8. that the policy sequence does not depend on the normalization of the bias;
  9. that a deliberately wrong claim (the closing advantage with m = 6d when building B) is
     reported, so that the checks are not vacuous.

The default sizes are d = 2..6 (under a minute); --large adds d = 7, 8 (a few minutes more).
Explicit sizes d >= 2 can be given instead.  --verbose prints the margins and the final phase
for each d.  Any discrepancy is printed and the script exits with status 1.

usage: python3 howard_gated_proof_check.py [--large] [--verbose] [d ...]
"""

from __future__ import annotations

import contextlib
import io
import sys
import time
from fractions import Fraction

from howard_iterations import (collapse, encoded_cycle, evaluate, gated, improve,
                               optimal_means, run, zhong_ye)

FAILURES: list[str] = []
CHECKS = [0]


def check(condition: bool, message: str) -> None:
    CHECKS[0] += 1
    if not condition:
        FAILURES.append(message)
        print("DISCREPANCY:", message)


def show(value) -> str:
    if isinstance(value, Fraction):
        return f"{value} ~ {float(value):.4f}"
    return str(value)


class Instance:
    """The gated family of size d, with the vertex names of `zhong_ye` and its gates."""

    def __init__(self, d: int) -> None:
        self.d = d
        base, _, self.names, self.at = zhong_ye(d)
        self.moves, self.start = gated(d)
        self.gate: dict[int, int] = {}   # owner -> its private gate
        self.owner: dict[int, int] = {}  # gate -> its owner
        for v, choices in enumerate(base):
            if len(choices) == 4:
                g = len(base) + len(self.gate)
                self.gate[v], self.owner[g] = g, v
        assert len(self.moves) == len(base) + len(self.gate) == 55 * d
        self.eps = Fraction(3, d * 2 ** (d + 1))

    def blocks(self, ring: str) -> int:
        return self.d if ring == "A" else 3 * self.d

    def lane(self, ring: str, k: int, p: int, j: int) -> int:
        tag = ("s", "sp") if ring == "A" else ("S", "Sp")
        return self.at[(tag[p], k % self.blocks(ring), j)]

    def head(self, ring: str, k: int) -> int:
        return self.at[("s" if ring == "A" else "S", k % self.blocks(ring), 5)]

    def last_weight(self, ring: str, k: int, p: int) -> Fraction:
        return self.moves[self.lane(ring, k, p, 4)][1][1]

    def K(self, h: int) -> int:
        return 64 * (h - 4 * self.d)

    def ring(self, ring: str) -> list[int]:
        out = []
        for k in range(self.blocks(ring)):
            for p in (0, 1):
                out += [self.lane(ring, k, p, j) for j in range(5)]
            out.append(self.head(ring, k))
        return out

    def lane_state(self, policy, ring: str, k: int, p: int):
        """'exit', the suffix length 0..5, or the raw moves of a lane."""
        moves = [policy[self.lane(ring, k, p, j)] for j in range(5)]
        if all(a == 2 for a in moves):
            return "exit"
        for s in range(6):
            if moves == [0] * (5 - s) + [1] * s:
                return s
        return tuple(moves)

    def bits(self, l: int) -> list[int]:
        return [(l >> i) & 1 for i in range(self.d)]

    def ring_policy(self, ring: str, b, opposite: int, last: str) -> dict[int, int]:
        """Lane b_(k mod d) of every block advances, the opposite lane has suffix length
        `opposite`, every head selects the next encoded root, and the last head closes or
        exits."""
        expected = {}
        n = self.blocks(ring)
        for k in range(n):
            bit = b[k % self.d]
            for j in range(5):
                expected[self.lane(ring, k, bit, j)] = 1
                expected[self.lane(ring, k, 1 - bit, j)] = 1 if j >= 5 - opposite else 0
            closes = k < n - 1 or last == "close"
            expected[self.head(ring, k)] = b[(k + 1) % self.d] if closes else 2
        return expected

    def exit_policy(self, ring: str) -> dict[int, int]:
        return {v: 2 for v in self.ring(ring)}

    def mean_A(self, l: int) -> Fraction:
        return Fraction(l, 2 ** self.d) / (6 * self.d)

    def mean_B(self, l: int) -> Fraction:
        return (Fraction(l) + Fraction(1, 2)) / 2 ** self.d / (6 * self.d)

    def appraisal(self, state, v: int, a: int) -> Fraction:
        _, mean, bias, _ = state
        t, w = self.moves[v][a]
        return w - mean[t] + bias[t]


def trace_run(moves, policy):
    """The CCGMQ run with the CCGMQ normalization: (policy, mean, bias, closed walks) of every
    policy, the step kinds, and the number of steps that offered a choice."""
    policy = list(policy)
    mean, bias, walks = evaluate(moves, policy, "ccgmqwalk")
    trace, kinds, ambiguous = [], "", 0
    while True:
        trace.append((list(policy), mean, bias, walks))
        new, kind, choices = improve(moves, policy, mean, bias, "ccgmq", "lexbest", "least")
        if new == policy:
            return trace, kinds, ambiguous
        kinds += kind
        ambiguous += choices > 0
        mean, bias, walks = evaluate(moves, new, "ccgmqwalk", bias)
        policy = new


def mismatches(inst: Instance, policy, expected) -> list:
    return [(inst.names[v], policy[v], a) for v, a in expected.items() if policy[v] != a]


def zeros_below(b, i: int) -> int:
    return sum(1 for q in range(i) if b[q] == 0)


def verify(d: int, planted: bool = False, verbose: bool = False) -> dict:
    """Check every claim of the proof for size d.  With `planted`, one expectation is wrong."""
    inst = Instance(d)
    moves = inst.moves
    trace, kinds, ambiguous = trace_run(moves, inst.start)
    steps = len(trace) - 1
    passes = 2 ** (d + 1) - 1
    check(steps == 6 * 2 ** d + 3, f"d={d}: {steps} improvements")
    check(kinds == "bba" * passes + "b" * 6, f"d={d}: step kinds {kinds}")
    check(ambiguous == 0, f"d={d}: {ambiguous} steps offered a choice")
    stats: dict = {key: None for key in (
        "minP", "minZgrowB", "minZgrowA", "maxWrapB", "maxWrapA", "minCarry", "maxExitApp",
        "maxInternal", "maxRootHead", "minIncumbent", "maxSpan", "minGateGapOpen",
        "minGateGapClosed", "minBuildGap")}
    stats["gateTies"] = []

    def update(key, value, pick):
        stats[key] = value if stats[key] is None else pick(stats[key], value)

    lane_gates = [(i, p, j) for i in range(d) for p in (0, 1) for j in range(5)]

    def exit_bound(state, ring: str, other: str, label: str) -> Fraction:
        """The bound on exits from the active ring at a policy with one closed walk."""
        policy, mean, bias, walks = state
        check(len(set(mean)) == 1, f"{label}: {len(set(mean))} means at a bias step")
        mu = mean[0]
        members = set(inst.ring(ring))
        on_walk = [v for key, _ in walks for v, _ in key if v in members]
        low = min(bias[v] for v in on_walk)
        span = max(bias[v] for v in on_walk) - low
        update("maxSpan", span - 17 * d - 1, max)
        check(span <= 17 * d + 1, f"{label}: bias span {span} > 17d+1 on the closed walk")
        roots_heads = [inst.lane(ring, k, p, 0) for k in range(inst.blocks(ring))
                       for p in (0, 1)] + [inst.head(ring, k) for k in range(inst.blocks(ring))]
        top = max(bias[v] for v in roots_heads) - low
        update("maxRootHead", top, max)
        check(top <= 17 * d + 18, f"{label}: root or head bias {top} > 17d+18")
        least = min(bias[v] for v in inst.ring(ring)) - low
        update("minIncumbent", least, min)
        check(least >= -25, f"{label}: incumbent bias {least} < -25")
        outside = set(inst.ring(other))
        successor = [moves[v][policy[v]][0] for v in range(len(moves))]
        for v in inst.ring(ring):
            appraisal = inst.appraisal(state, v, 2)
            check(appraisal < bias[v], f"{label}: exit of {inst.names[v]} not worse")
            update("maxExitApp", appraisal - low, max)
            check(appraisal - low <= 17 * d + 18 + 17 * d - 128 * d,
                  f"{label}: exit appraisal {appraisal - low} > 17d+18+17d-128d")
            # Positive weight collected inside the other ring before crossing back.
            u = moves[v][2][0]
            if u in inst.owner:
                u = moves[u][policy[u]][0]
            internal, seen = Fraction(0), 0
            while u in outside and successor[u] in outside and seen <= len(moves):
                internal += max(moves[u][policy[u]][1], 0)
                u, seen = successor[u], seen + 1
            check(seen <= len(moves), f"{label}: closed walk in the other ring")
            update("maxInternal", internal, max)
            check(internal <= 17 * d, f"{label}: internal positive weight {internal} > 17d")
        return mu

    def root_identities(state, ring: str, b, mu, label: str, open_last: bool = False):
        policy, _, bias, _ = state
        n = inst.blocks(ring)
        X = [bias[inst.lane(ring, k, b[k % d], 0)] for k in range(n)]
        H = [bias[inst.head(ring, k)] for k in range(n)]
        r = [inst.last_weight(ring, k, b[k % d]) for k in range(n)]
        P = []
        for k in range(n):
            check(X[k] == H[k] + r[k] - 5 * mu, f"{label}: X_k = H_k + r_k - 5mu fails, k={k}")
            if not (open_last and k == 0):
                check(H[k - 1] == X[k] - mu, f"{label}: H_(k-1) = X_k - mu fails, k={k}")
            if not (open_last and k == n - 1):
                check(X[(k + 1) % n] - X[k] == 6 * mu - r[k],
                      f"{label}: X_(k+1) - X_k = 6mu - r_k fails, k={k}")
            gap = X[k] - bias[inst.lane(ring, k, 1 - b[k % d], 0)]
            P.append(gap)
            if inst.lane_state(policy, ring, k, 1 - b[k % d]) != 5:
                check(gap == 24 + r[k] - 4 * mu, f"{label}: P_k = {gap} fails its formula, k={k}")
                check(gap > 7, f"{label}: P_k = {gap} <= 7, k={k}")
                update("minP", gap, min)
        return X, H, r, P

    for n in range(passes):
        t = 3 * n
        state = trace[t]
        policy, mean, bias, walks = state
        old, new = ("A", "B") if n % 2 == 0 else ("B", "A")
        l = n // 2
        b = inst.bits(l)
        label = f"d={d} n={n} t={t}"
        # 1. The invariant after 3n improvements.
        check(len(walks) == 1 and walks[0][0] == encoded_cycle(d, n, inst.at),
              f"{label}: {len(walks)} closed walks, not just C_n")
        mu = mean[0]
        check(mu == (inst.mean_A(l) if old == "A" else inst.mean_B(l)), f"{label}: mean {mu}")
        opposite = 0 if n == 0 else 2
        expected = inst.ring_policy(old, b, opposite, "close")
        expected.update(inst.exit_policy(new))
        wrong = mismatches(inst, policy, expected)
        check(not wrong, f"{label}: invariant fails at {wrong[:5]}")
        if old == "B":
            for v, g in inst.gate.items():
                best = max(inst.appraisal(state, g, 0), inst.appraisal(state, g, 1))
                check(inst.appraisal(state, g, policy[g]) == best,
                      f"{label}: gate of {inst.names[v]} not a best crossing")
        mu = exit_bound(state, old, new, label)
        X, H, r, P = root_identities(state, old, b, mu, label)
        # (head) and the lane biases in the ring about to be built.
        size = inst.blocks(new)
        Z = []
        for h in range(size):
            Zp = [bias[inst.lane(new, h, p, 0)] for p in (0, 1)]
            for p in (0, 1):
                for j in range(5):
                    check(bias[inst.lane(new, h, p, j)] == Zp[p] + j,
                          f"{label}: lane bias is not Z_h^p + j, h={h}")
            check(bias[inst.head(new, h)] == max(Zp) + 24 - mu, f"{label}: (head) fails, h={h}")
            Z.append((max(Zp), Zp))
        b_next = inst.bits(((n + 1) // 2) % 2 ** d)
        if new == "B":
            for k in range(size):
                check(Z[k][0] == inst.K(k) + X[k % d] - mu, f"{label}: Z_k formula fails, k={k}")
                gap = Z[k][1][b[k % d]] - Z[k][1][1 - b[k % d]]
                check(gap > 7, f"{label}: B root gap {gap} <= 7, k={k}")
                update("minBuildGap", gap, min)
            for k in range(size - 1):
                growth = Z[k + 1][0] - Z[k][0]
                update("minZgrowB", growth, min)
                check(growth >= 63, f"{label}: Z growth {growth} < 63, k={k}")
            wrap = Z[0][0] - Z[size - 1][0]
            update("maxWrapB", wrap, max)
            check(wrap == -64 * (3 * d - 1) + 6 * mu - r[d - 1],
                  f"{label}: Z_0 - Z_(3d-1) = {wrap} fails its formula")
        else:
            u = 6 * d * mu
            check(0 < u < 1, f"{label}: u = {u}")
            for i in range(d):
                z = zeros_below(b, i)
                check(X[d + i] - X[i] == u + 16 * z, f"{label}: (difference) fails, i={i}")
                carry = Z[i][1][b[i]] - Z[i][1][1 - b[i]]
                predicted = min(P[d + i], 16 * z + u - 8)
                check(carry == predicted, f"{label}: (carry) {carry} != {predicted}, i={i}")
                check(abs(carry) > 7, f"{label}: |carry| = {abs(carry)} <= 7, i={i}")
                update("minCarry", abs(carry), min)
                update("minBuildGap", abs(carry), min)
                check((carry < 0) == (z == 0), f"{label}: carry sign, i={i}")
                check((b_next[i] != b[i]) == (z == 0), f"{label}: increment rule, i={i}")
                check(Z[i][0] == inst.K(i) - 2 * mu + max(X[d + i], X[i] + 8),
                      f"{label}: Z_i formula fails, i={i}")
            for i in range(d - 1):
                growth = Z[i + 1][0] - Z[i][0]
                update("minZgrowA", growth, min)
                check(growth >= 64, f"{label}: Z growth {growth} < 64, i={i}")
            wrap = Z[0][0] - Z[size - 1][0]
            update("maxWrapA", wrap, max)
            check(wrap <= -64 * (d - 1), f"{label}: Z_0 - Z_(d-1) = {wrap} > -64(d-1)")
        if n == 0:
            # Before the first B lap opens, the first gate action leads by 64d - 8 + a root
            # difference of at most 24.
            for (i, p, j) in lane_gates:
                g = inst.gate[inst.lane("A", i, p, j)]
                lead = inst.appraisal(state, g, 0) - inst.appraisal(state, g, 1)
                roots = bias[inst.lane("A", i, p, 0)] - bias[inst.lane("A", i, 1 - p, 0)]
                check(lead == 64 * d - 8 + roots and abs(roots) <= 24 and lead > 0,
                      f"{label}: initial lead of the first gate action fails at {(i, p, j)}")
        # 2. First improvement: the open lap.
        state1 = trace[t + 1]
        policy1, _, bias1, walks1 = state1
        label1 = f"d={d} n={n} t={t + 1}"
        expected = inst.ring_policy(new, b_next, 1, "exit")
        expected.update(inst.ring_policy(old, b, opposite + 1, "close"))
        wrong = mismatches(inst, policy1, expected)
        check(not wrong, f"{label1}: first improvement differs at {wrong[:5]}")
        if new == "A":
            moved = [inst.names[inst.owner[g]] for g in inst.gate.values()
                     if policy1[g] != policy[g]]
            check(not moved, f"{label1}: gates moved while building A: {moved}")
        check(len(walks1) == 1 and walks1[0][0] == encoded_cycle(d, n, inst.at),
              f"{label1}: the closed walk changed")
        check(exit_bound(state1, old, new, label1) == mu, f"{label1}: the mean moved")
        root_identities(state1, old, b, mu, label1)
        # The closing advantage (close).
        last = inst.head(new, size - 1)
        new_mean = inst.mean_A((n + 1) // 2) if new == "A" else inst.mean_B(l)
        m = 6 * d if new == "A" or planted else 18 * d
        advantage = inst.appraisal(state1, last, b_next[0]) - bias1[last]
        check(advantage == m * (new_mean - mu),
              f"{label1}: closing advantage {advantage} != m(mu' - mu)")
        check(inst.appraisal(state1, last, 1 - b_next[0]) < inst.appraisal(state1, last, b_next[0]),
              f"{label1}: closing through the opposite root is not worse")
        # The gate comparison before and after closing a B lap.
        if new == "B":
            nu, nu_new = mu, new_mean
            state2 = trace[t + 2]
            root_identities(state1, "B", b_next, nu, label1 + " open B lap", open_last=True)
            for which, st, w, mean_now in (("open", state1, 6 * d * nu, nu),
                                           ("closed", state2, 6 * d * nu_new, nu_new)):
                policy_now = st[0]
                for (i, p, j) in lane_gates:
                    g = inst.gate[inst.lane("A", i, p, j)]
                    first, second = moves[g][0][0], moves[g][1][0]
                    check(st[1][first] == st[1][second], f"{label1}: gate targets differ in mean")
                    lead = inst.appraisal(st, g, 0) - inst.appraisal(st, g, 1)
                    z = zeros_below(b, i)
                    if p == b[i]:
                        predicted = 16 * z + w + 24 - 4 * mean_now - 8
                    else:
                        predicted = 16 * z + w - (24 - 16 * (1 - b[i]) - 4 * mean_now) - 8
                    check(lead == predicted,
                          f"d={d} n={n} {which}: gate row {(i, p, j)}: {lead} != {predicted}")
                    if which == "open":
                        if lead == 0:
                            stats["gateTies"].append((n, i, p, j, policy1[g]))
                        else:
                            update("minGateGapOpen", abs(lead), min)
                    else:
                        update("minGateGapClosed", abs(lead), min)
                        check(lead != 0, f"d={d} n={n}: closed-lap gate tie at {(i, p, j)}")
                        check(policy_now[g] == (0 if lead > 0 else 1),
                              f"d={d} n={n}: gate {(i, p, j)} not optimal after closing")
                for i in range(d):
                    g = inst.gate[inst.head("A", i)]
                    lead = inst.appraisal(st, g, 0) - inst.appraisal(st, g, 1)
                    z = zeros_below(b, i)
                    if i > 0:
                        predicted = 16 * z + w - 8
                    elif which == "open":
                        predicted = w - 8 + 18 * d * (nu_new - nu)
                    else:
                        predicted = 6 * d * nu_new - 8
                    check(lead == predicted,
                          f"d={d} n={n} {which}: head gate {i}: {lead} != {predicted}")
                    check(lead != 0, f"d={d} n={n} {which}: head gate tie at {i}")
                    if which == "closed":
                        check(policy_now[g] == (0 if lead > 0 else 1),
                              f"d={d} n={n}: head gate {i} not optimal after closing")
        # Second improvement: the closing edge is tested.
        policy2, _, _, walks2 = trace[t + 2]
        label2 = f"d={d} n={n} t={t + 2}"
        expected = inst.ring_policy(new, b_next, 2, "close")
        expected.update(inst.ring_policy(old, b, opposite + 2, "close"))
        wrong = mismatches(inst, policy2, expected)
        check(not wrong, f"{label2}: second improvement differs at {wrong[:5]}")
        if new == "A":
            check(all(policy2[g] == policy[g] for g in inst.gate.values()),
                  f"{label2}: gates moved while building A")
        keys = {key for key, _ in walks2}
        check(len(walks2) == 2 and keys == {encoded_cycle(d, n, inst.at),
                                            encoded_cycle(d, n + 1, inst.at)},
              f"{label2}: not exactly the closed walks C_n and C_(n+1)")
        check(len({value for _, value in walks2}) == 2, f"{label2}: equal closed-walk means")
        # Third improvement: exactly the old ring's original vertices switch, to their exits.
        policy3 = trace[t + 3][0]
        switched = {v for v in range(len(moves)) if policy3[v] != policy2[v]}
        check(switched == set(inst.ring(old)) and all(policy3[v] == 2 for v in switched),
              f"d={d} n={n} t={t + 3}: third improvement is not exactly the old ring's exits")
    # 4. The six final improvements.
    t0 = 3 * passes
    check(len(trace) == t0 + 7, f"d={d}: {len(trace)} policies")
    mu_star = inst.mean_B(2 ** d - 1)
    check(6 * d * mu_star == 1 - Fraction(1, 2 ** (d + 1)), f"d={d}: mu_*")
    rho = (16 + inst.eps) / 18
    final_rows = []
    b_zero = [2, 3, 4, 5, 5, 5, 5]
    a_one = ["exit", 1, 2, 3, 4, 5, 5]
    f = [Fraction(2) ** (i - d) for i in range(d)]
    for s in range(7):
        state = trace[t0 + s]
        policy, mean, bias, walks = state
        label = f"d={d} s={s}"
        mu = mean[0]
        check(len(walks) == 1, f"{label}: {len(walks)} closed walks")
        check(len(set(mean)) == 1, f"{label}: more than one mean")
        check(mu == (mu_star if s <= 3 else rho), f"{label}: mean {mu}")
        for k in range(3 * d):
            check(inst.lane_state(policy, "B", k, 0) == b_zero[s], f"{label}: B lane 0, k={k}")
            check(inst.lane_state(policy, "B", k, 1) == 5, f"{label}: B lane 1, k={k}")
            want = 0 if (s >= 4 and 2 * d - 1 <= k <= 3 * d - 2) else 1
            check(policy[inst.head("B", k)] == want, f"{label}: B head {k}")
        for i in range(d):
            check(inst.lane_state(policy, "A", i, 1) == a_one[s], f"{label}: A lane 1, i={i}")
            check(inst.lane_state(policy, "A", i, 0) == ("exit" if s == 0 else 5),
                  f"{label}: A lane 0, i={i}")
            want = 2 if (s == 0 or i == d - 1) else (1 if s == 6 else 0)
            check(policy[inst.head("A", i)] == want, f"{label}: A head {i}")
        # (tailgate), with the selected root of B_0 as origin.
        u = 6 * d * mu
        X0 = bias[inst.lane("B", 0, 1, 0)]
        for k in range(2 * d + 1):
            selected = policy[inst.head("B", k - 1)]  # k = 0: the head of B_(3d-1).
            check(k == 2 * d or selected == 1, f"{label}: selected lane in the first two groups")
            check(bias[inst.lane("B", k, selected, 0)] - X0 == 6 * k * mu,
                  f"{label}: X_k = 6k mu fails, k={k}")
            check(bias[inst.head("B", k - 1)] - X0 == 6 * k * mu - mu,
                  f"{label}: H_(k-1) = 6k mu - mu fails, k={k}")
        D0s = {bias[inst.lane("B", i, 1, 0)] - bias[inst.lane("B", i, 0, 0)] for i in range(d)}
        D1s = {bias[inst.lane("B", d + i, 1, 0)] - bias[inst.lane("B", d + i, 0, 0)]
               for i in range(d)}
        check(len(D0s) == 1 and len(D1s) == 1, f"{label}: deficits not uniform")
        D0, D1 = min(D0s), min(D1s)
        if s <= 2:
            check(D0 == 24 - 4 * mu and D1 == 24 - 4 * mu, f"{label}: D0, D1 = {D0}, {D1}")
        else:
            check(D0 == 0 and D1 == 16, f"{label}: D0, D1 = {D0}, {D1}")
        table = {0: (u - D1, Fraction(8)), 1: (u, 8 - D0), "h": (u, Fraction(8))}
        choice: dict = {0: set(), 1: set(), "h": set()}
        selected_entry = {}
        for i in range(d):
            F = inst.K(i) + 6 * i * mu
            for p in (0, 1):
                for j in range(5):
                    v = inst.lane("A", i, p, j)
                    g = inst.gate[v]
                    common = inst.K(i) + j - mu + 6 * i * mu + X0
                    entries = (inst.appraisal(state, g, 0) - common,
                               inst.appraisal(state, g, 1) - common)
                    check(entries == table[p], f"{label}: (tailgate) lane {p} at {(i, j)}")
                    choice[p].add(policy[g])
                    selected_entry[(i, p, j)] = entries[policy[g]]
                    if s >= 1:
                        check(inst.appraisal(state, v, 2) - X0
                              == F + j + entries[policy[g]] - 2 * mu,
                              f"{label}: A lane exit appraisal at {(i, p, j)}")
            v = inst.head("A", i)
            g = inst.gate[v]
            common = inst.K(i) + 24 - mu + 6 * i * mu - mu + X0
            entries = (inst.appraisal(state, g, 0) - common, inst.appraisal(state, g, 1) - common)
            check(entries == table["h"], f"{label}: (tailgate) head {i}")
            choice["h"].add(policy[g])
            selected_entry[("h", i)] = entries[policy[g]]
            check(inst.appraisal(state, v, 2) - X0 == F + 24 + entries[policy[g]] - 3 * mu,
                  f"{label}: A head exit appraisal, i={i}")
        chosen = {key: sorted(value) for key, value in choice.items()}
        if s <= 3:
            check(chosen == {0: [1], 1: [0], "h": [1]}, f"{label}: gate choices {chosen}")
        elif s == 4:
            check(chosen == {0: [1], 1: [1], "h": [1]}, f"{label}: gate choices {chosen}")
        else:
            check(chosen[1] == [0] and chosen["h"] == [0] and len(chosen[0]) == 1,
                  f"{label}: gate choices {chosen}")
            for key in (0, 1, "h"):
                first, second = table[key]
                check(first != second and chosen[key] == [0 if first > second else 1],
                      f"{label}: gate row {key} not optimal")
        heads = {selected_entry[("h", i)] for i in range(d)}
        check(len(heads) == 1, f"{label}: e_h not uniform")
        e_h = min(heads)
        check(all(selected_entry[key] <= e_h for key in lane_gates), f"{label}: e_p > e_h")
        if s >= 1:
            for i in range(d):
                F = inst.K(i) + 6 * i * mu
                if s <= 5:
                    check(bias[inst.head("A", i)] - X0 == F + 64 * (d - 1 - i) + 24 + e_h - 3 * mu,
                          f"{label}: (tailhead) fails, i={i}")
            last = inst.head("A", d - 1)
            close0 = inst.appraisal(state, last, 0) - bias[last]
            close1 = inst.appraisal(state, last, 1) - bias[last]
            if s <= 5:
                check(close0 == -6 * d * mu, f"{label}: closing advantage with root 0: {close0}")
            else:
                check(close0 == sum(f[1:]) - 6 * d * mu,
                      f"{label}: closing advantage with root 0: {close0}")
            if s == 5:
                check(close1 == f[0] - 6 * d * mu, f"{label}: closing advantage with root 1")
            if s == 6:
                check(close1 == sum(f) - 6 * d * rho, f"{label}: closing advantage with root 1")
            check(close0 < 0 and close1 < 0, f"{label}: a closing move beats the exit")
        exit_bound(state, "B", "A", label)
        final_rows.append((s, str(mu), str(u), str(D0), str(D1), chosen, str(e_h)))
    check(6 * d * rho > 8, f"d={d}: u = 6d rho <= 8")
    # Corollary G1: no early approximation.
    H = 6 * 2 ** d - 3
    check(H == t0, f"d={d}: H != 3(2^(d+1) - 1)")
    for t in range(1, len(trace)):
        check(all(new >= old for new, old in zip(trace[t][1], trace[t - 1][1])),
              f"d={d} t={t}: a mean decreased")
    early = max(max(trace[t][1]) for t in range(H + 1))
    check(early < Fraction(1, 6 * d), f"d={d}: a mean reaches {early} >= 1/(6d) by step H")
    check(set(trace[0][1]) == {0}, f"d={d}: initial means are not 0")
    final_mean = trace[-1][1]
    check(set(final_mean) == {rho}, f"d={d}: final means are not rho")
    check(optimal_means(moves) == final_mean, f"d={d}: final means are not optimal")
    half = next(t for t in range(len(trace)) if min(trace[t][1]) >= rho / 2)
    check(half > H and half == H + 4, f"d={d}: all means first reach rho/2 at step {half}")
    # 5. The max-plus matrix.
    matrix = collapse(moves)
    doubled = [v for v in range(len(moves)) if len(matrix[v]) < len(moves[v])]
    want = sorted(inst.lane(ring, k, p, 4) for ring in ("A", "B")
                  for k in range(inst.blocks(ring)) for p in (0, 1))
    check(sorted(doubled) == want, f"d={d}: parallel moves are not exactly the j = 4 lanes")
    for v in doubled:
        (t_reset, w_reset), (t_advance, w_advance) = moves[v][0], moves[v][1]
        check(t_reset == t_advance and w_advance > w_reset and
              len(matrix[v]) == len(moves[v]) - 1,
              f"d={d}: duplicate pair at {inst.names[v]} is not reset < advance")
    check(sum(map(len, matrix)) == 146 * d, f"d={d}: matrix entries")
    matrix_start = [[t for t, _ in matrix[v]].index(moves[v][inst.start[v]][0])
                    for v in range(len(moves))]
    weight_changed = [inst.names[v] for v in range(len(moves))
                      if matrix[v][matrix_start[v]][1] != moves[v][inst.start[v]][1]]
    check(sorted(weight_changed) == sorted(inst.names[inst.lane("A", i, 1, 4)] for i in range(d)),
          f"d={d}: the mapped start policy differs at {weight_changed}")
    matrix_trace, matrix_kinds, matrix_ambiguous = trace_run(matrix, matrix_start)
    check(len(matrix_trace) == len(trace) and matrix_kinds == kinds and matrix_ambiguous == 0,
          f"d={d}: matrix run has {len(matrix_trace) - 1} improvements")
    differences = []
    for t in range(min(len(trace), len(matrix_trace))):
        graph_succ = [moves[v][trace[t][0][v]][0] for v in range(len(moves))]
        matrix_succ = [matrix[v][matrix_trace[t][0][v]][0] for v in range(len(moves))]
        differing = sorted(inst.names[v] for v in range(len(moves))
                           if graph_succ[v] != matrix_succ[v])
        if differing:
            differences.append((t, differing))
    want = [(1, sorted(inst.names[inst.lane("A", i, 1, 3)] for i in range(d))),
            (2, sorted(inst.names[inst.lane("A", i, 1, 2)] for i in range(d)))]
    check(differences == want, f"d={d}: matrix successors differ at {differences[:4]}")
    state = matrix_trace[1]
    for j in range(5):
        g = inst.gate[inst.lane("A", 1, 1, j)]
        values = [w + state[2][t] for t, w in matrix[g]]
        check(values[0] == values[1] and matrix[g][state[0][g]][0] == moves[g][0][0],
              f"d={d}: matrix run lacks the first-closure gate equality at j={j}")
    stats["finalPhase"] = final_rows
    stats["matrixImprovements"] = len(matrix_trace) - 1
    stats["improvements"] = steps
    stats["halfGap"] = (half, H)
    stats["policies"] = [st[0] for st in trace]
    if verbose:
        for key, value in stats.items():
            if key == "finalPhase":
                print("  final phase (s, mu, u, D0, D1, gate choices {lane 0, lane 1, head}:"
                      " 0 = first, 1 = second, e_h):")
                for row in value:
                    print("   ", row)
            else:
                print(f"  {key}: {show(value)}")
    return stats


def normalization_independent(d: int) -> bool:
    moves, start = gated(d)
    sequences = []
    for norm in ("ccgmqwalk", "first0", "inherit"):
        result = run(moves, start, rule="ccgmq", sub="lexbest", norm=norm, keep_trace=True)
        sequences.append([policy for policy, _, _ in result.trace])
    return sequences[0] == sequences[1] == sequences[2]


def main() -> None:
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    verbose = "--verbose" in sys.argv
    sizes = [int(a) for a in args] or list(range(2, 7)) + ([7, 8] if "--large" in sys.argv
                                                          else [])
    if any(d < 2 for d in sizes):
        print("The proof needs d >= 2 (at d = 1 the run takes 14 improvements).")
        sys.exit(2)
    start = time.time()
    policies = {}
    for d in sizes:
        begin, checks_before, failures_before = time.time(), CHECKS[0], len(FAILURES)
        stats = verify(d, verbose=verbose)
        policies[d] = stats.pop("policies")
        ties: dict = {}
        for n, i, p, j, incumbent in stats["gateTies"]:
            ties.setdefault((n, i, p), []).append((j, incumbent))
        tie_text = "; ".join(
            f"n = {n}, i = {i}, lane {p}, j = {','.join(str(j) for j, _ in js)}"
            + (", kept at the first action" if all(a == 0 for _, a in js) else "")
            for (n, i, p), js in ties.items())
        print(f"d = {d} ({time.time() - begin:.1f} s): {stats['improvements']} improvements, "
              f"{CHECKS[0] - checks_before} checks, {len(FAILURES) - failures_before} "
              f"discrepancies; the matrix run takes {stats['matrixImprovements']}; "
              f"means stay below 1/(6d) up to H = {stats['halfGap'][1]} and all reach rho/2 "
              f"first at {stats['halfGap'][0]}.")
        print(f"  margins: P_k >= {float(stats['minP']):.4g}, Z growth >= "
              f"{float(stats['minZgrowB']):.4g} (B) and {float(stats['minZgrowA']):.4g} (A), "
              f"|carry| >= {float(stats['minCarry']):.4g}, exit appraisal <= "
              f"{float(stats['maxExitApp']):.5g}, internal weight <= "
              f"{float(stats['maxInternal']):.4g}, closed-lap gate gap >= "
              f"{float(stats['minGateGapClosed']):.4g}; open-lap gate equalities: "
              f"{tie_text or 'none'}.")
    # Corollary G2: an affine change of weights to positive integers keeps the run.
    begin = time.time()
    d = max(x for x in sizes if x <= 5) if min(sizes) <= 5 else min(sizes)
    moves, first_policy = gated(d)
    Q, shift = d * 2 ** (d + 1), 256 * d
    lowest = min(w for choices in moves for _, w in choices)
    check(lowest >= -shift, f"d={d}: weight {lowest} < -256d")
    scaled = [[(t, Q * (w + shift) + 1) for t, w in choices] for choices in moves]
    weights = [w for choices in scaled for _, w in choices]
    check(all(w.denominator == 1 and w >= 1 for w in weights),
          f"d={d}: transformed weights are not positive integers")
    scaled_trace, _, scaled_ambiguous = trace_run(scaled, first_policy)
    same = [st[0] for st in scaled_trace] == policies[d]
    check(same and scaled_ambiguous == 0, f"d={d}: transformed weights change the run")
    print(f"Weights Q(w + 256d) + 1 with Q = d*2^(d+1), d = {d} ({time.time() - begin:.1f} s): "
          f"positive integers from {min(weights)} to {max(weights)} "
          f"({int(max(weights)).bit_length()} bits); the policy sequence is "
          f"{'identical' if same else 'DIFFERENT'}.")
    begin = time.time()
    independent = [d for d in sizes if normalization_independent(d)]
    check(independent == sizes, f"normalization changes the run for d in "
          f"{sorted(set(sizes) - set(independent))}")
    print(f"Normalizations ccgmqwalk, first0, inherit ({time.time() - begin:.1f} s): the same "
          f"policy sequence for d = {independent}.")
    before, checks = len(FAILURES), CHECKS[0]
    with contextlib.redirect_stdout(io.StringIO()):
        verify(2, planted=True)
    caught = FAILURES[before:]
    del FAILURES[before:]
    CHECKS[0] = checks
    check(bool(caught), "the planted wrong claim was not reported")
    print(f"Planted wrong claim (closing advantage with m = 6d when building B), d = 2: "
          f"reported {len(caught)} times, first: {caught[0] if caught else None}")
    if FAILURES:
        print(f"FAILED: {len(FAILURES)} discrepancies.")
        sys.exit(1)
    print(f"All {CHECKS[0]} checks passed in {time.time() - start:.1f} s.")


if __name__ == "__main__":
    main()
