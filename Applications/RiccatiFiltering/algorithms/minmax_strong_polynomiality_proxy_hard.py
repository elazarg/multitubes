#!/usr/bin/env python3
"""Lemma 2 of minmax-strong-polynomiality.md on harder distributions: labels near 1
(k = 1 +- 2^-j, many exact ties, products of distinct primes cancelling), lex secondary
labels, n up to 5, integer proxies rounded at scale 2^20.

Usage: minmax_strong_polynomiality_proxy_hard.py [seed] [arenas]
"""
import random, sys, time
from fractions import Fraction as F
import minmax_strong_polynomiality_proxy as P

def rand_arena_hard(rng, n, lex):
    is_max = [rng.random() < 0.5 for _ in range(n)]
    moves = []
    pool = [F(1), F(1), F(2), F(1, 2), F(3, 2), F(2, 3), F(4, 3), F(3, 4),
            F(1) + F(1, 2 ** rng.randint(10, 60)), F(1) - F(1, 2 ** rng.randint(10, 60)),
            F(6, 5), F(5, 6), F(9, 8), F(8, 9)]
    for v in range(n):
        for _ in range(rng.randint(1, 2)):
            u = rng.randrange(n)
            moves.append((v, u, rng.choice(pool), rng.choice([0, 0, 1]) if lex else 0))
    return P.Arena(n, is_max, moves)

seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
ntr = int(sys.argv[2]) if len(sys.argv) > 2 else 150
rng = random.Random(seed)
res = dict(arenas=0, mismatch=0, max_cuts=0, total_cuts=0)
t0 = time.time()
for tr in range(ntr):
    n = rng.randint(2, 5)
    ar = rand_arena_hard(rng, n, rng.random() < 0.5)
    truth = P.true_max_region(ar)
    Pr, Q, sig, tau, cuts = P.proxy_regions(ar, scale=2 ** 20)
    res['arenas'] += 1; res['max_cuts'] = max(res['max_cuts'], cuts); res['total_cuts'] += cuts
    if Pr != truth:
        res['mismatch'] += 1
        print('MISMATCH', ar.is_max, ar.moves, truth, Pr)
print(res, '%.1fs' % (time.time() - t0))
print('cycle-sign oracle, hard labels: all checks passed' if not res['mismatch']
      else 'cycle-sign oracle, hard labels: FAILED')
sys.exit(1 if res['mismatch'] else 0)
