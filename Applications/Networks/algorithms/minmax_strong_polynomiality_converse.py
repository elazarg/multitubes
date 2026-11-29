#!/usr/bin/env python3
"""The converse in Theorem 1 of minmax-strong-polynomiality.md: integer mean-payoff game ->
affine finiteness with offsets 1.
w' = (n+1) w + 1, D = max(1, max|w'|), s = 1/(4 n D^2), g_e = 1 + s w'_e.
Check: on every simple cycle sign(sum log g) == sign(sum w') and (sum w' > 0 iff sum w >= 0);
and {x*_v = oo} (repository brute force on the network with reversed edges, shifts 1,
Max floors 0, Min ceilings oo) == {v : MPG value(v) >= 0} (brute force).
Broken variant that must fail: gains 1 + s w without the tie w' = (n+1) w + 1, which makes
cycles of mean exactly 0 contract.

Usage: minmax_strong_polynomiality_converse.py [seed] [games]
"""
import itertools, math, os, random, sys
from fractions import Fraction as F
from decimal import Decimal, getcontext
ALG = os.path.dirname(os.path.abspath(__file__))
if ALG not in sys.path:
    sys.path.insert(0, ALG)
import minmax_recovery_core as core
from max_coupled_networks import INF
import minmax_strong_polynomiality_proxy as P
getcontext().prec = 80

rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
res = dict(games=0, cyc=0, cyc_sign_fail=0, region_fail=0, with_inf=0, mutant_region_fail=0)
for tr in range(int(sys.argv[2]) if len(sys.argv) > 2 else 300):
    n = rng.randint(1, 4)
    Wm = rng.choice([1, 3, 10, 100, 10 ** 6])
    moves = []
    for v in range(n):
        for _ in range(rng.randint(1, 2)):
            moves.append((v, rng.randrange(n), rng.randint(-Wm, Wm)))
    is_max = [rng.random() < 0.5 for _ in range(n)]
    wp = [(n + 1) * w + 1 for (_, _, w) in moves]
    Dm = max(1, max(abs(x) for x in wp))
    s = F(1, 4 * n * Dm * Dm)
    gains = [1 + s * x for x in wp]
    # all simple cycles of the move graph
    ar = P.Arena(n, is_max, [(v, u, F(1), 0) for (v, u, w) in moves])
    def cycles():
        out = []
        def ext(path, vis, start):
            v = moves[path[-1]][1]
            if v == start:
                out.append(list(path)); return
            if v in vis:
                return
            for i in ar.out[v]:
                ext(path + [i], vis | {v}, start)
        for i, (v, u, w) in enumerate(moves):
            ext([i], {v}, v)
        return out
    for cyc in cycles():
        res['cyc'] += 1
        sl = sum(Decimal(gains[i].numerator).ln() - Decimal(gains[i].denominator).ln() for i in cyc)
        sw = sum(wp[i] for i in cyc); so = sum(moves[i][2] for i in cyc)
        if (sl > 0) != (sw > 0) or sl == 0 or (sw > 0) != (so >= 0):
            res['cyc_sign_fail'] += 1
    # MPG values by brute force
    val, _, _, _, _ = P.mpg_solve(ar, [w for (_, _, w) in moves])
    win = {v for v in range(n) if val[v] >= 0}
    # network: game move v -> u is a network edge u -> v (owner of v picks an incoming edge)
    is_min = [not m for m in is_max]
    const = [None if m else F(0) for m in is_min]

    def infinite_set(gs):
        edges = [(u, v, (gs[i], 1, 0, 1)) for i, (v, u, w) in enumerate(moves)]
        xs = core.lfp_bruteforce(core.make_net(n, edges, is_min, const))
        return {v for v in range(n) if xs[v] is INF}
    infs = infinite_set(gains)
    res['with_inf'] += bool(infs)
    res['games'] += 1
    if infs != win:
        res['region_fail'] += 1
        print('FAIL', moves, is_max, val, infs)
    s0 = F(1, 4 * n * max(1, max(abs(w) for (_, _, w) in moves)) ** 2)
    if infinite_set([1 + s0 * w for (_, _, w) in moves]) != win:
        res['mutant_region_fail'] += 1
print(res)
bad = [k for k in ('cyc_sign_fail', 'region_fail') if res[k]]
if not res['mutant_region_fail']:
    bad.append('mutant not caught')
print('converse reduction: all checks passed' if not bad else f'converse reduction: FAILED {bad}')
sys.exit(1 if bad else 0)
