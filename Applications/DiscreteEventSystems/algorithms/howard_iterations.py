#!/usr/bin/env python3
"""Exact Howard policy iteration for the maximum cycle mean, with lower-bound families.

A graph is a list `moves`: moves[v] is the list of (target, weight) pairs leaving vertex v,
in index order.  A policy picks one move per vertex.  Its evaluation gives every vertex the
mean of the closed walk it reaches (the gain of an average-reward MDP) and a bias.  Two
improvement rules are implemented with exact rationals:

  rule "lex"   every vertex maximizes (mean of target, weight - mean + bias of target)
               lexicographically, keeping its move when it attains the maximum (Hansen; the
               rule (4.2) of Zhong and Ye);
  rule "ccgmq" Cochet-Terrasson, Cohen, Gaubert, McGettrick and Quadrat: if some vertex can
               reach a larger mean (set J), only J switches, to a move of largest target mean;
               otherwise the vertices that can raise their bias switch.

The families are those of Asadi, Chatterjee and de Raaij, of Zhong and Ye (average reward and
discounted), and a gated variant of the Zhong-Ye family with forced CCGMQ runs.
"""

from __future__ import annotations

import argparse
import json
import random
from collections.abc import Sequence
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any

Moves = list[list[tuple[int, Fraction]]]


# --- Evaluation and improvement ------------------------------------------------------------


def evaluate(moves: Moves, policy: Sequence[int], norm: str = "first0",
             old_bias: Sequence[Fraction] | None = None):
    """Means, biases and closed walks (with their means) of a policy.

    Bias satisfies bias[v] = weight - mean + bias[successor].  It is normalized on each closed
    walk of the policy at one vertex: 0 at its least vertex ("first0", Howard and Zhong-Ye);
    the previous bias at its least vertex ("inherit"); or the previous bias at the vertex where
    a walk from the least unvisited vertex first repeats ("ccgmqwalk", CCGMQ Algorithm 4.1).
    """
    n = len(moves)
    successor = [moves[v][policy[v]][0] for v in range(n)]
    weight = [moves[v][policy[v]][1] for v in range(n)]
    mean: list[Fraction | None] = [None] * n
    bias: list[Fraction | None] = [None] * n
    state = [0] * n
    walks = []
    for start in range(n):
        if state[start]:
            continue
        path, v = [], start
        while state[v] == 0:
            state[v] = 1
            path.append(v)
            v = successor[v]
        if state[v] == 1:
            walks.append((path[path.index(v):], v))
        for u in path:
            state[u] = 2
    cycles = []
    for walk, entry in walks:
        value = Fraction(sum(weight[u] for u in walk), len(walk))
        head = entry if norm == "ccgmqwalk" else min(walk)
        start_bias = Fraction(0) if norm == "first0" or old_bias is None else old_bias[head]
        i = walk.index(head)
        ordered = walk[i:] + walk[:i]
        bias[head], mean[head] = start_bias, value
        for u in reversed(ordered[1:]):
            bias[u] = weight[u] - value + bias[successor[u]]
            mean[u] = value
        cycles.append((tuple(sorted((u, policy[u]) for u in ordered)), value))
    for start in range(n):
        path, v = [], start
        while bias[v] is None:
            path.append(v)
            v = successor[v]
        for u in reversed(path):
            mean[u] = mean[successor[u]]
            bias[u] = weight[u] - mean[u] + bias[successor[u]]
    return mean, bias, cycles


def _pick(candidates: list[int], current: int, tiebreak: Any) -> int:
    if current in candidates:
        return current
    if tiebreak == "least":
        return min(candidates)
    if tiebreak == "greatest":
        return max(candidates)
    return tiebreak.choice(sorted(candidates))  # A random.Random instance.


def improve(moves: Moves, policy: Sequence[int], mean, bias, rule: str = "lex",
            sub: str = "lexbest", tiebreak: Any = "least"):
    """One improvement: the new policy, the step kind, and the number of vertices at which the
    rule allowed more than one choice."""
    n = len(moves)
    new = list(policy)
    ambiguous = 0
    if rule == "lex":
        for v in range(n):
            keys = [(mean[t], w - mean[t] + bias[t]) for t, w in moves[v]]
            best = max(keys)
            candidates = [a for a, k in enumerate(keys) if k == best]
            if policy[v] not in candidates and len(candidates) > 1:
                ambiguous += 1
            new[v] = _pick(candidates, policy[v], tiebreak)
        return new, "L", ambiguous
    if rule != "ccgmq":
        raise ValueError(rule)
    rising = [v for v in range(n) if max(mean[t] for t, _ in moves[v]) > mean[v]]
    if rising:  # Step 3a: only the vertices of J switch, to a move of largest target mean.
        for v in rising:
            top = max(mean[t] for t, _ in moves[v])
            candidates = [a for a, (t, _) in enumerate(moves[v]) if mean[t] == top]
            ambiguous += len(candidates) > 1
            if sub == "lexbest":
                score = {a: moves[v][a][1] - top + bias[moves[v][a][0]] for a in candidates}
                candidates = [a for a in candidates if score[a] == max(score.values())]
            new[v] = _pick(candidates, -1, tiebreak)
        return new, "a", ambiguous
    for v in range(n):  # Step 3b: vertices that can raise their bias at equal mean switch.
        level = [a for a, (t, _) in enumerate(moves[v]) if mean[t] == mean[v]]
        score = {a: moves[v][a][1] - mean[v] + bias[moves[v][a][0]] for a in level}
        best = max(score.values())
        if best > bias[v]:
            candidates = [a for a in level if score[a] == best]
            ambiguous += len(candidates) > 1
            new[v] = _pick(candidates, -1, tiebreak)
    return new, "b", ambiguous


@dataclass
class Run:
    iterations: int = 0
    kinds: str = ""
    mean_changes: int = 0
    creations: int = 0
    creations_in_gain_steps: int = 0      # Theorem B: CCGMQ gain steps never create.
    longest_without_creation: int = 0     # Theorem B.
    longest_gain_run: int = 0             # Consecutive CCGMQ gain steps.
    longest_bias_run_without_creation: int = 0
    longest_without_mean_increase: int = 0  # Theorem D: at most N - 1.
    longest_without_top_increase: int = 0   # Theorem C: at most 2N - 2.
    ambiguous_steps: int = 0
    distinct_cycle_means: bool = True     # In every policy of the run.
    monotonicity_violations: int = 0
    final_policy: list[int] = field(default_factory=list)
    final_mean: list[Fraction] = field(default_factory=list)
    trace: list[tuple[list[int], list[Fraction], set]] = field(default_factory=list)


def run(moves: Moves, policy0: Sequence[int], rule: str = "lex", sub: str = "lexbest",
        norm: str = "first0", tiebreak: Any = "least", keep_trace: bool = False,
        max_iterations: int = 10**6) -> Run:
    """Run Howard's algorithm until the policy is stable, recording the structural counts."""
    policy = list(policy0)
    mean, bias, cycles = evaluate(moves, policy, norm)
    out = Run()
    keys = {key for key, _ in cycles}
    out.distinct_cycle_means = len({m for _, m in cycles}) == len(cycles)
    no_creation = gain_run = bias_run = no_mean_rise = no_top_rise = 0
    while True:
        if keep_trace:
            out.trace.append((list(policy), list(mean), set(keys)))
        new, kind, ambiguous = improve(moves, policy, mean, bias, rule, sub, tiebreak)
        if new == policy:
            break
        out.iterations += 1
        if out.iterations > max_iterations:
            raise RuntimeError("iteration limit")
        out.kinds += kind
        out.ambiguous_steps += ambiguous > 0
        new_mean, new_bias, new_cycles = evaluate(moves, new, norm, bias)
        for v in range(len(moves)):
            if new_mean[v] < mean[v] or (new_mean[v] == mean[v] and (
                    new_bias[v] < bias[v] or (new[v] != policy[v] and new_bias[v] == bias[v]))):
                out.monotonicity_violations += 1
        new_keys = {key for key, _ in new_cycles}
        created = bool(new_keys - keys)
        out.creations += created
        out.creations_in_gain_steps += created and kind == "a"
        no_creation = 0 if created else no_creation + 1
        gain_run = gain_run + 1 if kind == "a" else 0
        bias_run = bias_run + 1 if kind == "b" and not created else 0
        no_mean_rise = 0 if any(x > y for x, y in zip(new_mean, mean)) else no_mean_rise + 1
        no_top_rise = 0 if max(new_mean) > max(mean) else no_top_rise + 1
        out.mean_changes += new_mean != mean
        out.longest_without_creation = max(out.longest_without_creation, no_creation)
        out.longest_gain_run = max(out.longest_gain_run, gain_run)
        out.longest_bias_run_without_creation = max(out.longest_bias_run_without_creation,
                                                    bias_run)
        out.longest_without_mean_increase = max(out.longest_without_mean_increase,
                                                no_mean_rise)
        out.longest_without_top_increase = max(out.longest_without_top_increase, no_top_rise)
        if len({m for _, m in new_cycles}) != len(new_cycles):
            out.distinct_cycle_means = False
        policy, mean, bias, keys = new, new_mean, new_bias, new_keys
    out.final_policy, out.final_mean = policy, mean
    return out


# --- Optimal means and strong connectivity -------------------------------------------------


def components(moves: Moves) -> list[list[int]]:
    """Strongly connected components, sinks first (Tarjan, iterative)."""
    n = len(moves)
    index: list[int | None] = [None] * n
    low = [0] * n
    on_stack = [False] * n
    stack: list[int] = []
    found: list[list[int]] = []
    counter = 0
    for root in range(n):
        if index[root] is not None:
            continue
        index[root] = low[root] = counter
        counter += 1
        stack.append(root)
        on_stack[root] = True
        work = [(root, 0)]
        while work:
            v, i = work[-1]
            if i < len(moves[v]):
                work[-1] = (v, i + 1)
                w = moves[v][i][0]
                if index[w] is None:
                    index[w] = low[w] = counter
                    counter += 1
                    stack.append(w)
                    on_stack[w] = True
                    work.append((w, 0))
                elif on_stack[w]:
                    low[v] = min(low[v], index[w])
            else:
                work.pop()
                if work:
                    low[work[-1][0]] = min(low[work[-1][0]], low[v])
                if low[v] == index[v]:
                    component = []
                    while True:
                        w = stack.pop()
                        on_stack[w] = False
                        component.append(w)
                        if w == v:
                            break
                    found.append(component)
    return found


def optimal_means(moves: Moves) -> list[Fraction]:
    """The largest mean of a closed walk reachable from each vertex (Karp on each component)."""
    found = components(moves)
    where = {v: i for i, comp in enumerate(found) for v in comp}
    best: list[Fraction | None] = [None] * len(found)
    for i, comp in enumerate(found):
        inside = set(comp)
        arcs = [(v, t, w) for v in comp for t, w in moves[v] if t in inside]
        candidates: list[Fraction] = []
        if arcs:
            k = len(comp)
            walk = [{v: None for v in comp} for _ in range(k + 1)]
            for v in comp:
                walk[0][v] = Fraction(0)
            for j in range(1, k + 1):
                for v, t, w in arcs:
                    if walk[j - 1][v] is not None and (walk[j][t] is None
                                                       or walk[j - 1][v] + w > walk[j][t]):
                        walk[j][t] = walk[j - 1][v] + w
            for v in comp:
                if walk[k][v] is not None:
                    candidates.append(min((walk[k][v] - walk[j][v]) / (k - j)
                                          for j in range(k) if walk[j][v] is not None))
        for v in comp:
            for t, _ in moves[v]:
                if where[t] != i:
                    candidates.append(best[where[t]])
        best[i] = max(candidates)
    return [best[where[v]] for v in range(len(moves))]


def strongly_connected(moves: Moves) -> bool:
    return len(components(moves)) == 1


# --- Families ------------------------------------------------------------------------------


def acdr(n: int) -> tuple[Moves, list[int]]:
    """Asadi, Chatterjee and de Raaij (UAI 2025), Section 4.1: 2n vertices in the order
    t1, b1..bn, t2..tn, start policy pi_1 (every vertex to t1)."""
    names = ["t1"] + [f"b{i}" for i in range(1, n + 1)] + [f"t{i}" for i in range(2, n + 1)]
    at = {name: k for k, name in enumerate(names)}
    big = (n + 1) ** 2
    edges = {}
    for i in range(1, n + 1):
        for j in range(1, n + 1):
            if j < i:
                edges[(at[f"b{i}"], at[f"b{j}"])] = big
                edges[(at[f"t{i}"], at[f"t{j}"])] = 0
            edges[(at[f"b{i}"], at[f"t{j}"])] = 0
            if j <= i:
                edges[(at[f"t{i}"], at[f"b{j}"])] = big
        edges[(at[f"t{i}"], at[f"t{i}"])] = n * (n + 1) + i
    moves: Moves = [[] for _ in names]
    for (u, v), w in sorted(edges.items()):
        moves[u].append((v, Fraction(w)))
    return moves, [[t for t, _ in moves[u]].index(at["t1"]) for u in range(len(names))]


def zhong_ye(d: int):
    """Zhong and Ye (arXiv:2609.40147v3), Section 5.1: N = 44d vertices, 143d moves, the
    start policy (5.7).  Moves a0..a3 in that order (a3 only in the first group)."""
    names: list[tuple] = []
    at: dict[tuple, int] = {}

    def add(name: tuple) -> None:
        at[name] = len(names)
        names.append(name)
    for i in range(d):
        for j in range(5):
            add(("s", i, j))
        for j in range(5):
            add(("sp", i, j))
        add(("s", i, 5))
    for k in range(3 * d):
        for j in range(5):
            add(("S", k, j))
        for j in range(5):
            add(("Sp", k, j))
        add(("S", k, 5))
    eps = Fraction(3, d * 2 ** (d + 1))
    moves: Moves = [[] for _ in names]

    def put(name: tuple, choices) -> None:
        moves[at[name]] = [(at[t], Fraction(w)) for t, w in choices]
    for i in range(d):
        for prime in (False, True):
            tag = "sp" if prime else "s"
            for j in range(5):
                a0 = (("s", i, 5), -24)
                if j < 4:
                    a1 = ((tag, i, j + 1), 0)
                else:
                    a1 = (("s", i, 5), Fraction(2) ** (i - d) if prime else 0)       # (5.4a)
                if prime:
                    a2 = (("Sp", d + i, 0), 64 * (i - 4 * d) + j)
                    a3 = (("S", i, 0), 64 * (i - 4 * d) + j + 8)
                else:
                    a2 = (("S", d + i, 0), 64 * (i - 4 * d) + j)
                    a3 = (("Sp", i, 0), 64 * (i - 4 * d) + j + 8)
                put((tag, i, j), [a0, a1, a2, a3])
        put(("s", i, 5), [(("s", (i + 1) % d, 0), 0), (("sp", (i + 1) % d, 0), 0),
                          (("S", (d + i - 1) % (3 * d), 5), 64 * (i - 4 * d) + 24),
                          (("S", (i - 1) % (3 * d), 5), 64 * (i - 4 * d) + 32)])
    for k in range(3 * d):
        i = k % d
        for prime in (False, True):
            tag = "Sp" if prime else "S"
            for j in range(5):
                a0 = (("S", k, 5), -24)
                if j < 4:
                    a1 = ((tag, k, j + 1), 0)
                else:
                    w: Fraction | int = 0
                    if not prime and d <= k < 2 * d:
                        w = -16                                                      # (5.4b)
                    elif not prime and k >= 2 * d:
                        w = 16 + eps                                                 # (5.4c)
                    elif prime and k >= 2 * d:
                        w = 3 * Fraction(2) ** (i - d) + eps                         # (5.4d)
                    a1 = (("S", k, 5), w)
                a2 = ((("sp" if prime else "s"), i, 0), 64 * (k - 4 * d) + j)
                put((tag, k, j), [a0, a1, a2])
        put(("S", k, 5), [(("S", (k + 1) % (3 * d), 0), 0), (("Sp", (k + 1) % (3 * d), 0), 0),
                          (("s", (i - 1) % d, 5), 64 * (k - 4 * d) + 24)])
    start = [1 if name[0] == "s" and name[2] <= 4 else 2 if name[0] in ("S", "Sp") else 0
             for name in names]
    return moves, start, names, at


def encoded_cycle(d: int, n: int, at: dict[tuple, int]) -> tuple:
    """The closed walk C_n of Lemma 5.2, as a sorted tuple of (vertex, move)."""
    bits = [((n // 2) >> i) & 1 for i in range(d)]
    pairs = []
    if n % 2 == 0:
        for i in range(d):
            pairs += [(at[("sp" if bits[i] else "s", i, j)], 1) for j in range(5)]
            pairs.append((at[("s", i, 5)], bits[(i + 1) % d]))
    else:
        for k in range(3 * d):
            i = k % d
            pairs += [(at[("Sp" if bits[i] else "S", k, j)], 1) for j in range(5)]
            pairs.append((at[("S", k, 5)], bits[(k + 1) % d]))
    return tuple(sorted(pairs))


def gated(d: int) -> tuple[Moves, list[int]]:
    """The Zhong-Ye family with each first-group vertex's two cross moves a2, a3 replaced by
    one move of weight 0 into a private gate that carries both.  Every vertex then has at most
    one move into the other group: 55d vertices, at most 3 moves each."""
    moves, start, _, _ = zhong_ye(d)
    out = [list(m) for m in moves]
    policy = list(start)
    for v in range(len(moves)):
        if len(moves[v]) == 4:
            gate = len(out)
            out.append([moves[v][2], moves[v][3]])
            policy.append(0)
            out[v] = [moves[v][0], moves[v][1], (gate, Fraction(0))]
            if start[v] in (2, 3):
                policy[v], policy[gate] = 2, start[v] - 2
    return out, policy


def collapse(moves: Moves) -> Moves:
    """The max-plus matrix of a graph: one move per target, the heaviest."""
    out = []
    for choices in moves:
        best: dict[int, Fraction] = {}
        for t, w in choices:
            best[t] = max(w, best.get(t, w))
        out.append(sorted(best.items()))
    return out


# --- Discounted deterministic MDPs ---------------------------------------------------------


def zhong_ye_discounted(d: int):
    """Zhong and Ye, Section 2, with F_i = 2^i and G_i = 2^(d+i+1) (Theorem 2.1), L = 2.

    Returns (moves, start policy, names, at, gamma).  Rewards are shifted to be positive, which
    changes no policy comparison.  Lemma 3.1: from the start policy, Howard reaches the policy
    pi[b] at iteration 5 sum_i 2^i b_i for every b other than all ones."""
    length = 2
    coefficient = [[0] * (8 * length + 2) for _ in range(d)]
    growth = [[0] * (8 * length + 2) for _ in range(d)]
    for i in range(d):
        coefficient[i][1] = 2 ** i
        growth[i][1] = 2 ** (d + i + 1)

    def f(i: int, j: int) -> int:
        return coefficient[i][j] if 1 <= j <= length - 1 else 0

    def g(i: int, j: int) -> int:
        return growth[i][j] if 1 <= j <= length - 1 else 0
    names: list[tuple] = []
    at: dict[tuple, int] = {}

    def add(name: tuple) -> None:
        at[name] = len(names)
        names.append(name)
    for i in range(d):
        add(("s", i))
        for j in range(1, 6):
            add(("s", i, j))
        add(("sb", i))
        for j in range(1, 5):
            add(("sb", i, j))
    add(("s", d))
    add(("sb", d))
    for i in range(d):
        add(("c", i))
        add(("z", i))
    add(("c", -1))
    add(("z", -1))
    for i in range(d):
        for j in range(3):
            add(("r", i, j))
    zero = (lambda j: 0)
    big = 96 * d + 16
    paths: dict = {}
    for i in range(d):
        nxt, nxt_bar = ("s", i + 1), ("sb", i + 1)
        paths[(("s", i), 0)] = (nxt, 6 * length, zero)
        paths[(("s", i), 1)] = (("s", i, 1), length, zero)
        paths[(("sb", i), 0)] = (nxt_bar, 6 * length, zero)
        paths[(("sb", i), 1)] = (("sb", i, 1), length, zero)
        for j in range(1, 4):
            paths[(("s", i, j), 0)] = (nxt, (6 - j) * length, zero)
            paths[(("s", i, j), 1)] = (("s", i, j + 1), length, zero)
            paths[(("sb", i, j), 0)] = (nxt_bar, (6 - j) * length, zero)
            paths[(("sb", i, j), 1)] = (("sb", i, j + 1), length, zero)
        paths[(("s", i, 4), 0)] = (("s", i, 5), length, lambda j, i=i: big * g(i, j))
        paths[(("s", i, 4), 1)] = (("c", i), 2 * length,
                                   lambda j, i=i: 4 * f(i, j) - 16 * f(d - 1, j) - 2 * f(0, j))
        paths[(("s", i, 5), 0)] = (nxt, length, lambda j, i=i: -big * g(i, j))
        paths[(("s", i, 5), 1)] = (("z", i), length,
                                   lambda j, i=i: -big * g(i, j) - 4 * f(i, j) - f(0, j))
        paths[(("sb", i, 4), 0)] = (nxt_bar, 2 * length,
                                    lambda j, i=i: big * (g(i, j) - g(i, j - length)))
        paths[(("sb", i, 4), 1)] = (("s", i), length, lambda j: -32 * f(d - 1, j))
    paths[(("s", d), 0)] = (("sb", 0), length, lambda j: 16 * f(d - 1, j))
    paths[(("s", d), 1)] = (("s", 0), length, zero)
    paths[(("sb", d), 0)] = (("sb", 0), length, zero)
    for i in range(d):
        paths[(("c", i), 0)] = (("r", i, 0), length, zero)
        paths[(("c", i), 1)] = (("r", i, 1), length, zero)
        paths[(("z", i), 0)] = (("r", i, 0), length, zero)
        paths[(("z", i), 1)] = (("r", i, 2), length, zero)
    paths[(("c", -1), 0)] = (("sb", 0), length, lambda j: 16 * f(d - 1, j))
    paths[(("z", -1), 0)] = (("sb", 0), length, zero)
    for i in range(d):
        paths[(("r", i, 0), 0)] = (("z", i - 1), length, lambda j, i=i: 4 * f(i, j))
        paths[(("r", i, 0), 1)] = (("s", i + 1), 6 * length,
                                   lambda j, i=i: (-32 * f(d - 1, j) - 4 * f(i, j) + 4 * f(0, j)
                                                   - 4 * f(0, j - length)))
        paths[(("r", i, 1), 0)] = (("c", i - 1), length, zero)
        paths[(("r", i, 1), 1)] = (("s", i, 1), length,
                                   lambda j, i=i: -32 * f(d - 1, j) - 4 * f(i, j))
        paths[(("r", i, 2), 0)] = (("z", i - 1), length, zero)
        paths[(("r", i, 2), 1)] = (("s", i, 1), length,
                                   lambda j, i=i: -32 * f(d - 1, j) - 4 * f(i, j))
    base = len(names)
    moves: list[list[list]] = [[] for _ in range(base)]
    for name in names[:base]:
        for a in (0, 1):
            if (name, a) not in paths:
                continue
            end, steps, reward = paths[(name, a)]
            chain = []
            for j in range(1, steps):
                add(("mid", name, a, j))
                moves.append([])
                chain.append((len(names) - 1, reward(j)))
            moves[at[name]].append([chain[0][0], 0])
            for k, (vertex, r) in enumerate(chain):
                moves[vertex].append([chain[k + 1][0] if k + 1 < len(chain) else at[end], r])
    largest = max(abs(r) for choices in moves for _, r in choices)
    final: Moves = [[(t, Fraction(r + largest + 1)) for t, r in choices] for choices in moves]
    gamma = 1 - Fraction(1, 4 ** len(names) * largest)
    start = [0] * len(names)
    for name in names[:base]:
        if name == ("s", d) or (name[0] == "s" and len(name) == 3 and 1 <= name[2] <= 3):
            start[at[name]] = 1
    return final, start, names, at, gamma


def counting_policy(d: int, b: int, start: Sequence[int], at: dict[tuple, int]) -> list[int]:
    """pi[b] of Lemma 3.1: bit i of b selects the move at the vertices of block i."""
    policy = list(start)
    for i in range(d):
        bit = (b >> i) & 1
        for name in (("s", i), ("sb", i), ("c", i), ("z", i), ("sb", i, 1), ("sb", i, 2),
                     ("sb", i, 3)):
            policy[at[name]] = bit
    return policy


def discounted_values(moves: Moves, policy: Sequence[int], gamma: Fraction) -> list[Fraction]:
    """v = r + gamma v(successor) along the policy, exactly."""
    n = len(moves)
    successor = [moves[v][policy[v]][0] for v in range(n)]
    reward = [moves[v][policy[v]][1] for v in range(n)]
    value: list[Fraction | None] = [None] * n
    state = [0] * n
    for start in range(n):
        if state[start]:
            continue
        path, v = [], start
        while state[v] == 0:
            state[v] = 1
            path.append(v)
            v = successor[v]
        if state[v] == 1 and value[v] is None:
            cycle = path[path.index(v):]
            total, scale = Fraction(0), Fraction(1)
            for u in cycle:
                total += scale * reward[u]
                scale *= gamma
            value[cycle[0]] = total / (1 - scale)
            for u in reversed(cycle[1:]):
                value[u] = reward[u] + gamma * value[successor[u]]
        for u in reversed(path):
            if value[u] is None:
                value[u] = reward[u] + gamma * value[successor[u]]
            state[u] = 2
    return value  # type: ignore[return-value]


def discounted_howard(moves: Moves, start: Sequence[int], gamma: Fraction):
    """Howard's rule: every vertex switches to a first move maximizing r + gamma v(target)
    when its current move does not attain the maximum.  Returns the policies visited."""
    policy = list(start)
    value = discounted_values(moves, policy, gamma)
    visited = [list(policy)]
    while True:
        new = list(policy)
        for v, choices in enumerate(moves):
            q = [r + gamma * value[t] for t, r in choices]
            if q[policy[v]] != max(q):
                new[v] = q.index(max(q))
        if new == policy:
            return visited
        policy = new
        value = discounted_values(moves, policy, gamma)
        visited.append(list(policy))


# --- Command line --------------------------------------------------------------------------


def summary(moves: Moves, start: Sequence[int], rule: str, sub: str, norm: str) -> dict:
    result = run(moves, start, rule=rule, sub=sub, norm=norm)
    return {
        "vertices": len(moves),
        "moves": sum(len(m) for m in moves),
        "strongly connected": strongly_connected(moves),
        "rule": rule,
        "iterations": result.iterations,
        "step kinds": result.kinds if rule == "ccgmq" else None,
        "closed walks created": result.creations,
        "longest stretch without creation": result.longest_without_creation,
        "optimal": result.final_mean == optimal_means(moves),
        "maximum cycle mean": str(max(result.final_mean)),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--family", choices=["acdr", "zhong-ye", "gated"])
    parser.add_argument("--size", type=int, default=3, help="n for acdr, d otherwise")
    parser.add_argument("--rule", choices=["lex", "ccgmq"], default="lex")
    parser.add_argument("--sub", choices=["lexbest", "first"], default="lexbest")
    parser.add_argument("--norm", choices=["first0", "inherit", "ccgmqwalk"], default="first0")
    parser.add_argument("--input", help="JSON graph: {'moves': [[[target, weight], ...], ...],"
                        " 'policy': [...]} with rational weights as strings")
    args = parser.parse_args()
    if args.input:
        with open(args.input) as handle:
            request = json.load(handle)
        moves = [[(int(t), Fraction(w)) for t, w in choices] for choices in request["moves"]]
        start = request.get("policy", [0] * len(moves))
        print(json.dumps(summary(moves, start, args.rule, args.sub, args.norm), indent=2))
        return
    if not args.family:
        # The dossier's two-event network: a' = max(a + 2, b + 1), b' = max(a + 4, b + 3).
        events: Moves = [[(0, Fraction(2)), (1, Fraction(1))], [(0, Fraction(4)), (1, Fraction(3))]]
        print("# two-event network, rule lex")
        print(json.dumps(summary(events, [0, 0], "lex", args.sub, "first0")))
    families = [args.family] if args.family else ["acdr", "zhong-ye", "gated"]
    for family in families:
        if family == "acdr":
            moves, start = acdr(args.size)
        elif family == "zhong-ye":
            moves, start, _, _ = zhong_ye(args.size)
        else:
            moves, start = gated(args.size)
        rules = [args.rule] if args.family else ["lex", "ccgmq"]
        for rule in rules:
            norm = args.norm if args.family else ("first0" if rule == "lex" else "ccgmqwalk")
            print(f"# {family}, size {args.size}, rule {rule}")
            print(json.dumps(summary(moves, start, rule, args.sub, norm)))


if __name__ == "__main__":
    random.seed(0)
    main()
