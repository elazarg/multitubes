#!/usr/bin/env python3
"""Finiteness of x* as a mean-payoff game, with exact ties (offsets b >= 0, floors, ceilings).

Reduction checked here (Proposition F of minmax-recovery.md):
1. positivity reduction (Boolean iteration); edges from zero vertices become constants T(0);
2. bounded edges (c > 0 or a = 0) become the constants T(oo) = a/c or b/d (affine skeleton);
3. a game: at v the owner moves along a reversed affine edge u -> v with weight
   w'_e = (2n+1) w_e + [b_e > 0], where w_e = sum_j alpha_{e,j} round(K ln q_j) over a coprime
   base q_j of the gains' numerators and denominators (so a cycle sum of w is 0 exactly when the
   gain product is 1); constants move to a losing sink (weight -1), an infinite ceiling to a
   winning sink (weight +1);
4. x*_v = oo  iff  Max can force a positive cycle from v (game value > 0).

Games are solved by brute force (all Min positional strategies, Bellman-Ford for Max), which is
where Theorem 11 would enter.  Mutants that must fail: the A2 weights without the exact tie
(round(K ln g) + n), no positivity reduction, bounded edges dropped instead of made constants.
"""

from __future__ import annotations

import itertools
import math
import random
import sys
import time
from collections import Counter
from decimal import Decimal, getcontext
from fractions import Fraction as F
from math import gcd

from minmax_recovery_core import INF, at_infinity, lfp_bruteforce, positivity, random_net, simple_cycles

getcontext().prec = 80


def coprime_base(numbers):
    base = sorted({x for x in numbers if x > 1})
    changed = True
    while changed:
        changed = False
        for i in range(len(base)):
            for j in range(i + 1, len(base)):
                a, b = base[i], base[j]
                g = gcd(a, b)
                if g > 1:
                    new = [x for k, x in enumerate(base) if k not in (i, j)]
                    new += [x for x in (a // g, b // g, g) if x > 1]
                    base = sorted(set(new))
                    changed = True
                    break
            if changed:
                break
    return base


def exponents(x, base):
    out = []
    for q in base:
        k = 0
        while x % q == 0:
            x //= q
            k += 1
        out.append(k)
    assert x == 1, "base does not factor the number"
    return out


def game_from_network(net, pos, tie="exact", use_positivity=True, bounded="constant"):
    """Return (vertices, owner_is_min, moves) with moves[v] = list of (target, weight)."""
    n = len(net.vertices)
    keep = [v for v in range(n) if pos[v]] if use_positivity else list(range(n))
    idx = {v: i for i, v in enumerate(keep)}
    nv = len(keep)
    win, lose = nv, nv + 1
    affine = []  # (local target v, local source u, gain Fraction, offset Fraction)
    const = []
    for v in keep:
        mn = net.is_min[v]
        c = net.constants[v]
        cur = None if c is INF else c.p
        for i in net.incoming[v]:
            e = net.edges[i]
            u, m = e.source, e.mapping
            if u not in idx:
                val = F(m.b / m.d)
            elif m.c > 0 or m.a == 0:
                if bounded == "drop":
                    continue
                val = at_infinity(m)
            else:
                affine.append((idx[v], idx[u], F(m.a / m.d), F(m.b / m.d)))
                continue
            if mn:
                cur = val if cur is None else min(cur, val)
            else:
                cur = max(cur, val)
        const.append(cur)
    # weights
    nums = []
    for _, _, g, _ in affine:
        nums += [g.numerator, g.denominator]
    beta = max([x.bit_length() for x in nums] + [1])
    K = (2 * beta * max(nv, 1) + 2) * 2 ** (beta * max(nv, 1) + 2)
    weights = []
    if tie == "exact":
        base = coprime_base(nums)
        W = [int((Decimal(K) * Decimal(q).ln()).to_integral_value()) for q in base]
        for _, _, g, b in affine:
            ex = [p - q for p, q in zip(exponents(g.numerator, base),
                                        exponents(g.denominator, base))]
            w = sum(a * wj for a, wj in zip(ex, W))
            weights.append((2 * nv + 1) * w + (1 if b > 0 else 0))
    else:  # A2 weights: round(K ln g) + n
        for _, _, g, b in affine:
            lg = Decimal(g.numerator).ln() - Decimal(g.denominator).ln()
            weights.append(int((Decimal(K) * lg).to_integral_value()) + nv)
    moves = [[] for _ in range(nv + 2)]
    for (v, u, g, b), w in zip(affine, weights):
        moves[v].append((u, w))
    owner_min = [net.is_min[v] for v in keep] + [False, False]
    for i in range(nv):
        if const[i] is None:
            moves[i].append((win, 0))
        else:
            moves[i].append((lose, 0))
    moves[win] = [(win, 1)]
    moves[lose] = [(lose, -1)]
    return keep, owner_min, moves, affine, weights


def max_wins(owner_min, moves, tau, start):
    """Max (all moves) against fixed tau reaches a positive cycle from start? Bellman-Ford."""
    N = len(moves)
    dist = [None] * N
    dist[start] = 0
    for rnd in range(N + 1):
        changed = False
        for v in range(N):
            if dist[v] is None:
                continue
            outs = [moves[v][tau[v]]] if owner_min[v] else moves[v]
            for u, w in outs:
                if dist[u] is None or dist[v] + w > dist[u]:
                    dist[u] = dist[v] + w
                    changed = True
        if not changed:
            return False
    return True


def solve_game(owner_min, moves):
    N = len(moves)
    ranges = [range(len(moves[v])) if owner_min[v] else [0] for v in range(N)]
    infinite = [True] * N
    count = 0
    for tau in itertools.product(*ranges):
        count += 1
        for v in range(N):
            if infinite[v] and not max_wins(owner_min, moves, tau, v):
                infinite[v] = False
    return infinite


def predicted_infinite(net, **kw):
    n = len(net.vertices)
    pos = positivity(net) if kw.get("use_positivity", True) else [True] * n
    keep, owner_min, moves, affine, weights = game_from_network(net, pos, **kw)
    N = len(moves)
    size = 1
    for v in range(N):
        if owner_min[v]:
            size *= len(moves[v])
    if size > 3000:
        return None
    inf_local = solve_game(owner_min, moves)
    out = [False] * n
    for i, v in enumerate(keep):
        out[v] = inf_local[i]
    return out


def tie_sanity(net, pos):
    """Cycle sums of w are zero exactly when the gain product is one, positive iff above."""
    keep, owner_min, moves, affine, weights = game_from_network(net, pos)
    nv = len(keep)
    edges = [(u, v, g, b, w) for (v, u, g, b), w in zip(affine, weights)]
    bad = 0
    for cyc in simple_cycles(nv, [(u, v) for u, v, *_ in edges]):
        prod = F(1)
        s = 0
        anyb = False
        for i in cyc:
            prod *= edges[i][2]
            s += edges[i][4]
            anyb |= edges[i][3] > 0
        expanding = prod > 1 or (prod == 1 and anyb)
        if (s > 0) != expanding:
            bad += 1
    return bad


def main():
    quick = "--quick" in sys.argv
    count = 150 if quick else 600
    t0 = time.time()
    failures = 0
    for kind, seed in [("mobius", 21), ("affine", 22), ("identity-prone", 23)]:
        rng = random.Random(seed)
        stats = Counter()
        for _ in range(count):
            net, raw = random_net(rng, 5, 8, kind)
            nmin = 1
            for v in range(len(net.vertices)):
                if net.is_min[v]:
                    nmin *= 1 + len(net.incoming[v])
            if nmin > 400:
                continue
            xstar = lfp_bruteforce(net)
            truth = [x is INF for x in xstar]
            pred = predicted_infinite(net)
            if pred is None:
                continue
            stats["networks"] += 1
            stats["networks with an infinite vertex"] += any(truth)
            stats["networks with finite and infinite vertices"] += any(truth) and not all(truth)
            if pred != truth:
                failures += 1
                print("FAIL finiteness:", raw, truth, pred)
            stats["cycle-sign mismatches (must be 0)"] += tie_sanity(net, positivity(net))
            for name, kw in [("A2 weights, no exact tie", {"tie": "A2"}),
                             ("no positivity reduction", {"use_positivity": False}),
                             ("bounded edges dropped", {"bounded": "drop"})]:
                mp = predicted_infinite(net, **kw)
                if mp is not None and mp != truth:
                    stats[f"mutant caught: {name}"] += 1
        print(f"[{kind}] {time.time() - t0:.1f}s", dict(stats))
    print("FAILURES:", failures)
    if failures == 0:
        print("All finiteness checks passed.")
    return failures


if __name__ == "__main__":
    sys.exit(1 if main() else 0)
