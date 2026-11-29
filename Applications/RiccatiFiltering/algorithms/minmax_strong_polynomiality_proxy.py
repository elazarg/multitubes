#!/usr/bin/env python3
"""Lemma 2 of minmax-strong-polynomiality.md (the cycle-sign oracle from small proxy rewards)
and the affine finiteness criterion with lexicographic tie weights (gain, 1_{shift>0}).

Arena: moves v -> u with a multiplicative label k (Fraction) and an additive tie label
sec (int).  A simple cycle is BAD iff (prod k, sum sec) >_lex (1, 0).  Max wants bad.
Proxy algorithm (as in the note): central-cut ellipsoid over hidden w in R^p; at a query
w, round to integers, solve the integer mean-payoff game (brute force), take positional
policies for {value>0} and {value<=0}, verify both with the exact DP verifier on the true
labels (products / lex pairs), cut with the returned incorrectly signed simple cycle.
Ground truth: brute force over positional strategies with exact cycle labels.
Also: end-to-end affine finiteness against the repository brute-force lfp.
Broken variants that must fail: accepting after the Max-side test alone (no Min-side test),
and the affine arena without the tie label 1_{shift>0}.

Usage: minmax_strong_polynomiality_proxy.py [seed] [arenas and networks]
"""
import itertools
import math
import os
import random
import sys
from fractions import Fraction as F

ALG = os.path.dirname(os.path.abspath(__file__))
if ALG not in sys.path:
    sys.path.insert(0, ALG)


# ------------------------------------------------------------------ arena utilities
class Arena:
    def __init__(self, n, is_max, moves):
        self.n = n
        self.is_max = is_max
        self.moves = moves  # list of (v, u, k, sec)
        self.out = [[] for _ in range(n)]
        for idx, (v, u, k, s) in enumerate(moves):
            self.out[v].append(idx)
        assert all(self.out[v] for v in range(n))

    def lab(self, idx):
        v, u, k, s = self.moves[idx]
        return (k, s)


def lex_mul(a, b):
    return (a[0] * b[0], a[1] + b[1])


def lex_cmp(a, b):
    if a[0] != b[0]:
        return (a[0] > b[0]) - (a[0] < b[0])
    return (a[1] > b[1]) - (a[1] < b[1])


ONE = (F(1), 0)


def cycle_bad(ar, cyc):
    lab = ONE
    for idx in cyc:
        lab = lex_mul(lab, ar.lab(idx))
    return lex_cmp(lab, ONE) > 0


def strategy_graph(ar, pol):
    """pol: dict vertex->move index for the frozen player's vertices; other vertices keep
    all moves."""
    allowed = []
    for v in range(ar.n):
        if v in pol:
            allowed.append([pol[v]])
        else:
            allowed.append(list(ar.out[v]))
    return allowed


def reachable(ar, allowed, starts):
    seen = set(starts)
    st = list(starts)
    while st:
        v = st.pop()
        for idx in allowed[v]:
            u = ar.moves[idx][1]
            if u not in seen:
                seen.add(u)
                st.append(u)
    return seen


def find_wrong_cycle(ar, allowed, starts, want_bad):
    """Verifier of the note: in the reachable policy graph, for every base and length
    1..n, the extreme (max if looking for a bad cycle, min for a good one) lex-product of a
    return walk; predecessor pointers; cycle deletion.  Returns a simple cycle (list of move
    indices) of the requested true class, or None."""
    R = reachable(ar, allowed, starts)
    sgn = 1 if want_bad else -1
    for b in sorted(R):
        # best[v] = (label, walk) for walks b -> v of current length
        best = {b: (ONE, [])}
        for length in range(1, ar.n + 1):
            new = {}
            for v, (lab, walk) in best.items():
                for idx in allowed[v]:
                    u = ar.moves[idx][1]
                    if u not in R:
                        continue
                    cand = lex_mul(lab, ar.lab(idx))
                    if u not in new or sgn * lex_cmp(cand, new[u][0]) > 0:
                        new[u] = (cand, walk + [idx])
            best = new
            if b in best:
                lab, walk = best[b]
                c = lex_cmp(lab, ONE)
                if (want_bad and c > 0) or (not want_bad and c <= 0):
                    # decompose the closed walk into simple cycles
                    for cyc in decompose(ar, walk):
                        if cycle_bad(ar, cyc) == want_bad:
                            return cyc
                    raise AssertionError('closed walk without a simple cycle of its class')
    return None


def decompose(ar, walk):
    """Split a closed walk (move indices) into simple cycles."""
    cycles = []
    stack = []  # (vertex, move)
    pos = {}
    start = ar.moves[walk[0]][0]
    verts = [start]
    moves = []
    for idx in walk:
        u = ar.moves[idx][1]
        moves.append(idx)
        verts.append(u)
        # if u repeats, cut out the cycle
        if u in verts[:-1]:
            i = verts.index(u)
            cyc = moves[i:]
            cycles.append(cyc)
            moves = moves[:i]
            verts = verts[:i + 1]
    return cycles


# ------------------------------------------------------------------ ground truth
def true_max_region(ar):
    maxv = [v for v in range(ar.n) if ar.is_max[v]]
    win = set()
    for combo in itertools.product(*[ar.out[v] for v in maxv]):
        pol = dict(zip(maxv, combo))
        allowed = strategy_graph(ar, pol)
        for v in range(ar.n):
            if v in win:
                continue
            if find_wrong_cycle(ar, allowed, [v], want_bad=False) is None:
                win.add(v)
    return win


# ------------------------------------------------------------------ integer MPG (brute force)
def play_cycle(ar, sigma, tau, v):
    seen = {}
    path = []
    while v not in seen:
        seen[v] = len(path)
        idx = sigma[v] if ar.is_max[v] else tau[v]
        path.append(idx)
        v = ar.moves[idx][1]
    return path[seen[v]:]


def mpg_solve(ar, w):
    """Exact values (Fractions) and uniformly optimal positional policies for integer
    rewards w (indexed by move)."""
    maxv = [v for v in range(ar.n) if ar.is_max[v]]
    minv = [v for v in range(ar.n) if not ar.is_max[v]]
    sigs = [dict(zip(maxv, c)) for c in itertools.product(*[ar.out[v] for v in maxv])]
    taus = [dict(zip(minv, c)) for c in itertools.product(*[ar.out[v] for v in minv])]
    mean = {}
    for si, s in enumerate(sigs):
        for ti, t in enumerate(taus):
            for v in range(ar.n):
                cyc = play_cycle(ar, s, t, v)
                mean[si, ti, v] = F(sum(w[i] for i in cyc), len(cyc))
    val = [max(min(mean[si, ti, v] for ti in range(len(taus))) for si in range(len(sigs)))
           for v in range(ar.n)]
    P = {v for v in range(ar.n) if val[v] > 0}
    Q = set(range(ar.n)) - P
    sig_star = None
    for si, s in enumerate(sigs):
        if all(min(mean[si, ti, v] for ti in range(len(taus))) > 0 for v in P):
            sig_star = s
            break
    tau_star = None
    for ti, t in enumerate(taus):
        if all(max(mean[si, ti, v] for si in range(len(sigs))) <= 0 for v in Q):
            tau_star = t
            break
    assert sig_star is not None and tau_star is not None
    return val, P, Q, sig_star, tau_star


# ------------------------------------------------------------------ the proxy algorithm
def proxy_regions(ar, R0=1e4, max_iter=5000, scale=2 ** 16, min_test=True):
    p = len(ar.moves)
    c = [0.0] * p
    Pm = [[R0 * R0 * p if i == j else 0.0 for j in range(p)] for i in range(p)]
    cuts = 0
    for it in range(max_iter):
        w = [int(round(x * scale)) for x in c]
        val, P, Q, sig, tau = mpg_solve(ar, w)
        cut = None
        # Max policy on P: no truly good cycle reachable
        if P:
            cyc = find_wrong_cycle(ar, strategy_graph(ar, sig), sorted(P), want_bad=False)
            if cyc is not None:
                assert sum(w[i] for i in cyc) > 0, 'proxy guarantee violated'
                cut = (cyc, -1)
        if cut is None and Q and min_test:
            cyc = find_wrong_cycle(ar, strategy_graph(ar, tau), sorted(Q), want_bad=True)
            if cyc is not None:
                assert sum(w[i] for i in cyc) <= 0, 'proxy guarantee violated'
                cut = (cyc, +1)
        if cut is None:
            return P, Q, sig, tau, cuts
        cyc, s = cut
        a = [0.0] * p
        for i in cyc:
            a[i] += 1
        g = [-s * x for x in a]  # feasible set lies in {x : g.x <= g.c}
        Pg = [sum(Pm[i][j] * g[j] for j in range(p)) for i in range(p)]
        gPg = sum(g[i] * Pg[i] for i in range(p))
        c = [c[i] - (1.0 / (p + 1)) * Pg[i] / math.sqrt(gPg) for i in range(p)]
        if p > 1:
            f = p * p / (p * p - 1.0)
            Pm = [[f * (Pm[i][j] - (2.0 / (p + 1)) * Pg[i] * Pg[j] / gPg) for j in range(p)]
                  for i in range(p)]
        else:
            Pm = [[Pm[0][0] / 4]]
        cuts += 1
    raise RuntimeError('ellipsoid did not terminate')


# ------------------------------------------------------------------ random arenas
def rand_arena(rng, n, lex):
    is_max = [rng.random() < 0.5 for _ in range(n)]
    moves = []
    for v in range(n):
        for _ in range(rng.randint(1, 2 if n > 3 else 3)):
            u = rng.randrange(n)
            k = F(rng.choice([1, 1, 1, 2, 3, 4, 5]), rng.choice([1, 1, 2, 3, 4, 5]))
            s = rng.choice([0, 0, 1]) if lex else 0
            moves.append((v, u, k, s))
    return Arena(n, is_max, moves)


def main_signs(seed, ntr):
    rng = random.Random(seed)
    res = dict(arenas=0, mismatch=0, max_cuts=0, total_cuts=0, mutant_no_min_test=0)
    for tr in range(ntr):
        n = rng.randint(1, 4)
        lex = rng.random() < 0.5
        ar = rand_arena(rng, n, lex)
        truth = true_max_region(ar)
        P, Q, sig, tau, cuts = proxy_regions(ar)
        res['arenas'] += 1
        res['max_cuts'] = max(res['max_cuts'], cuts)
        res['total_cuts'] += cuts
        if P != truth:
            res['mismatch'] += 1
            print('MISMATCH', ar.is_max, ar.moves, truth, P)
        if proxy_regions(ar, min_test=False)[0] != truth:
            res['mutant_no_min_test'] += 1
    print('proxy sign games:', res)
    return res


# ------------------------------------------------------------------ affine finiteness
def affine_arena(net, pos, tie=True):
    """Arena of the note on the positive support of an affine network: owner of v moves
    to the input of an incoming edge (label (g, 1_{b>0})), or to a stop sink.  Finite stops
    are good sinks, infinite stops bad sinks."""
    from max_coupled_networks import INF
    keep = [v for v in range(len(net.vertices)) if pos[v]]
    idx = {v: i for i, v in enumerate(keep)}
    n = len(keep)
    GOOD, BAD = n, n + 1
    moves = []
    is_max = [not net.is_min[v] for v in keep] + [True, True]
    for v in keep:
        c = net.constants[v]
        if c is INF:
            moves.append((idx[v], BAD, F(1), 0))
        else:
            moves.append((idx[v], GOOD, F(1), 0))
        for ei in net.incoming[v]:
            e = net.edges[ei]
            m = e.mapping
            assert m.c == 0
            if m.a == 0 or not pos[e.source]:
                moves.append((idx[v], GOOD, F(1), 0))  # finite constant
            else:
                moves.append((idx[v], idx[e.source], m.a / m.d, 1 if tie and m.b > 0 else 0))
    moves.append((GOOD, GOOD, F(1, 2), 0))
    moves.append((BAD, BAD, F(2), 0))
    return Arena(n + 2, is_max, moves), keep


def main_affine(seed, ntr):
    import minmax_recovery_core as core
    from max_coupled_networks import INF
    rng = random.Random(seed)
    res = dict(networks=0, mismatch=0, with_inf=0, max_cuts=0, mutant_no_tie=0)
    for tr in range(ntr):
        n = rng.randint(1, 4)
        edges = []
        for _ in range(rng.randint(1, 6)):
            g = rng.choice([F(1, 2), F(1), F(1), F(1), F(2), F(3), F(1, 3), F(3, 2), F(2, 3)])
            b = rng.choice([F(0), F(0), F(1)])
            edges.append((rng.randrange(n), rng.randrange(n), (g, b, 0, 1)))
        is_min = [rng.random() < 0.5 for _ in range(n)]
        const = [rng.choice([None, None, F(1), F(2)]) if m else rng.choice([F(0), F(1)])
                 for m in is_min]
        net = core.make_net(n, edges, is_min, const)
        pos = core.positivity(net)
        xs = core.lfp_bruteforce(net)
        ar, keep = affine_arena(net, pos)
        P, Q, sig, tau, cuts = proxy_regions(ar)
        res['max_cuts'] = max(res['max_cuts'], cuts)
        res['networks'] += 1
        pred = {keep[i] for i in P if i < len(keep)}
        truth = {v for v in range(n) if xs[v] is INF}
        if truth:
            res['with_inf'] += 1
        if pred != truth:
            res['mismatch'] += 1
            print('AFFINE MISMATCH', n, edges, is_min, const, 'truth', truth, 'pred', pred)
        ar0, _ = affine_arena(net, pos, tie=False)
        if {keep[i] for i in proxy_regions(ar0)[0] if i < len(keep)} != truth:
            res['mutant_no_tie'] += 1
    print('affine finiteness:', res)
    return res


if __name__ == '__main__':
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    ntr = int(sys.argv[2]) if len(sys.argv) > 2 else 100
    signs = main_signs(seed, ntr)
    affine = main_affine(seed, ntr)
    bad = []
    if signs['mismatch'] or affine['mismatch']:
        bad.append('mismatch')
    if not signs['mutant_no_min_test']:
        bad.append('mutant without the Min-side test not caught')
    if not affine['mutant_no_tie']:
        bad.append('mutant without the tie label not caught')
    print('cycle-sign oracle: all checks passed' if not bad
          else f'cycle-sign oracle: FAILED {bad}')
    sys.exit(1 if bad else 0)
