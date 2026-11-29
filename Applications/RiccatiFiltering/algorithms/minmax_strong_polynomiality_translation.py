#!/usr/bin/env python3
"""Lemma 3 of minmax-strong-polynomiality.md (the exact clipped translation game), in exact
rational arithmetic.

Game: q_i = clip_[1/h, h] ext_{e: i->j} (k_e q_j), owners Max/Min, k_e, h > 1 rational.
Ground truth lfp: min over Min choices (caps included) of max-only longest products.
Checks:
 (a) decision equivalence: q*_i <= xi  iff  in the expanded/homogenized system (vertex o with
     q_o >= q_o and q_o >= q_i/xi) Min can choose one edge per Min vertex such that the graph
     with all Max edges has no cycle of product > 1 (verifier = DP over return walks);
 (b) lfp coordinates are products of <= n given factors and endpoints (recovery by max-path
     products from o under the threshold Min strategy equals the lfp);
 (c) parametric search on symbolic xi with breakpoints stored as (A, k), cross-power
     comparisons, numerical decisions at breakpoints; final threshold == q*_i.
The decision itself is brute force over Min choices, standing in for Lemma 2 with a
mean-payoff solver.  Broken variant that must fail: a verifier that also counts closed walks
of product exactly 1 as bad (it rejects the threshold itself).

Usage: minmax_strong_polynomiality_translation.py [seed] [games] [max vertices]
"""
import itertools
import random
import sys
from fractions import Fraction as F

sys.setrecursionlimit(10000)


# ------------------------------------------------------------------ ground truth
def lfp_brute(n, is_min, opts, h):
    """opts[i] = [(j, k)], q_i = clip_[1/h,h] ext (k q_j)."""
    INF = None
    choices = []
    for i in range(n):
        choices.append(['cap'] + (list(range(len(opts[i]))) if is_min[i] else ['all']))
    best = None
    for combo in itertools.product(*choices):
        q = [h if c == 'cap' else 1 / h for c in combo]
        imposed = [[] if c == 'cap' else (opts[i] if c == 'all' else [opts[i][c]])
                   for i, c in enumerate(combo)]
        changed = set()
        for rnd in range(2 * n + 2):
            ch = False
            for i in range(n):
                for (j, k) in imposed[i]:
                    if q[j] is not INF and q[i] is not INF and k * q[j] > q[i]:
                        q[i] = k * q[j]
                        ch = True
                        if rnd >= n:
                            changed.add(i)
            if not ch:
                break
        if changed:
            inf = set(changed)
            grow = True
            while grow:
                grow = False
                for i in range(n):
                    if i not in inf and any(j in inf for (j, k) in imposed[i]):
                        inf.add(i)
                        grow = True
            for i in inf:
                q[i] = INF
        if best is None:
            best = q
        else:
            best = [b if a is INF else (a if b is INF else min(a, b)) for a, b in zip(best, q)]
    return best


def is_fixed(n, is_min, opts, h, q):
    for i in range(n):
        vals = [k * q[j] for (j, k) in opts[i]]
        e = min(vals) if is_min[i] else max(vals)
        if min(h, max(1 / h, e)) != q[i]:
            return False
    return True


# ------------------------------------------------------------------ expanded system
def expanded(n, is_min, opts, h, i0):
    """Nodes: q_0..q_{n-1}, w_0..w_{n-1}, m_i for Min originals, o.  Edge (v, u, weight,
    xi_power) means q_v >= weight * xi^power * q_u.  Node kinds: 'min' or 'max'."""
    nodes = []
    Q = list(range(n))
    Wn = list(range(n, 2 * n))
    Mn = {}
    nxt = 2 * n
    for i in range(n):
        if is_min[i]:
            Mn[i] = nxt
            nxt += 1
    o = nxt
    N = o + 1
    kind = ['max'] * N
    out = [[] for _ in range(N)]
    for i in range(n):
        kind[Q[i]] = 'min'
        out[Q[i]].append((o, h, 0))        # cap: q_i >= h q_o
        out[Q[i]].append((Wn[i], F(1), 0))   # or q_i >= w_i
        kind[Wn[i]] = 'max'
        out[Wn[i]].append((o, 1 / h, 0))   # w_i >= q_o / h
        if is_min[i]:
            out[Wn[i]].append((Mn[i], F(1), 0))
            kind[Mn[i]] = 'min'
            for (j, k) in opts[i]:
                out[Mn[i]].append((Q[j], k, 0))
        else:
            for (j, k) in opts[i]:
                out[Wn[i]].append((Q[j], k, 0))
    kind[o] = 'max'
    out[o].append((o, F(1), 0))
    out[o].append((Q[i0], F(1), -1))  # q_o >= q_i0 / xi
    return N, kind, out, o


# ------------------------------------------------------------------ comparison handlers
class Numeric:
    """xi = A^(1/k) exactly; monomial (c, d) = c * xi^d.  Compare c1 xi^d1 vs c2 xi^d2."""
    def __init__(self, A, k):
        self.A, self.k = A, k
        self.ncmp = 0

    def cmp(self, m1, m2):
        self.ncmp += 1
        (c1, d1), (c2, d2) = m1, m2
        # sign of c1/c2 * xi^(d1-d2) - 1  <=>  (c1/c2)^k * A^(d1-d2) vs 1
        r = (c1 / c2) ** self.k * (self.A ** (d1 - d2) if d1 >= d2 else 1 / self.A ** (d2 - d1))
        return (r > 1) - (r < 1)


def root_cmp(r1, r2):
    """compare A1^(1/k1) with A2^(1/k2)."""
    (A1, k1), (A2, k2) = r1, r2
    x, y = A1 ** k2, A2 ** k1
    return (x > y) - (x < y)


class Symbolic:
    """xi ranges over the open interval (lo, hi) of roots; refines on breakpoints by
    calling the numerical decision procedure."""
    def __init__(self, lo, hi, decide_numeric):
        self.lo, self.hi = lo, hi
        self.decide_numeric = decide_numeric
        self.ncmp = 0
        self.nnum = 0

    def cmp(self, m1, m2):
        self.ncmp += 1
        (c1, d1), (c2, d2) = m1, m2
        if d1 == d2:
            return (c1 > c2) - (c1 < c2)
        # c1 xi^d1 > c2 xi^d2  <=>  xi^(d1-d2) > c2/c1
        dd = d1 - d2
        if dd > 0:
            bp = (c2 / c1, dd)   # xi > bp  => m1 > m2
            sgn_above = 1
        else:
            bp = (c1 / c2, -dd)  # xi^(d2-d1) > c1/c2 => m2 > m1
            sgn_above = -1
        if root_cmp(bp, self.lo) > 0 and root_cmp(bp, self.hi) < 0:
            self.nnum += 1
            ok = self.decide_numeric(bp)
            if ok:
                self.hi = bp
            else:
                self.lo = bp
        # now bp <= lo or bp >= hi: sign constant on (lo, hi)
        if root_cmp(bp, self.lo) <= 0:
            return sgn_above
        return -sgn_above


# ------------------------------------------------------------------ decision procedure
def no_bad_cycle(N, out_chosen, H, strict=True):
    """Verifier: DP over return walks of length 1..N from every base; True iff no closed
    walk (equivalently simple cycle) has product > 1.  out_chosen[v] = imposed edges.
    strict=False is the broken variant that also rejects product exactly 1."""
    ONE = (F(1), 0)
    for b in range(N):
        best = {b: ONE}
        for length in range(1, N + 1):
            new = {}
            for v, mv in best.items():
                for (u, w, p) in out_chosen[v]:
                    cand = (mv[0] * w, mv[1] + p)
                    if u not in new or H.cmp(cand, new[u]) > 0:
                        new[u] = cand
            best = new
            if b in best and H.cmp(best[b], ONE) > (0 if strict else -1):
                return False
    return True


def decide(N, kind, out, H, strict=True):
    """All-states Min test by brute force over Min choices (stand-in for proxy+MPG)."""
    mins = [v for v in range(N) if kind[v] == 'min']
    for combo in itertools.product(*[range(len(out[v])) for v in mins]):
        ch = [list(out[v]) for v in range(N)]
        for v, c in zip(mins, combo):
            ch[v] = [out[v][c]]
        if no_bad_cycle(N, ch, H, strict):
            return True, dict(zip(mins, combo))
    return False, None


def recover(N, kind, out, o, policy, n):
    """Max path products from o (q_o = 1) under the policy, trial edge removed."""
    ch = [list(out[v]) for v in range(N)]
    for v, c in policy.items():
        ch[v] = [out[v][c]]
    ch[o] = [e for e in ch[o] if e[2] == 0]
    q = [None] * N
    q[o] = F(1)
    for _ in range(N + 1):
        for v in range(N):
            for (u, w, p) in ch[v]:
                if q[u] is not None:
                    c = w * q[u]
                    if q[v] is None or c > q[v]:
                        q[v] = c
    return q[:n]


def parametric_threshold(n, is_min, opts, h, i0):
    N, kind, out, o = expanded(n, is_min, opts, h, i0)
    stats = {'numeric': 0, 'cmp': 0}

    def decide_numeric(root):
        Hn = Numeric(*root)
        ok, _ = decide(N, kind, out, Hn)
        stats['cmp'] += Hn.ncmp
        return ok

    lo, hi = (1 / h, 1), (h, 1)
    if decide_numeric(lo):
        return lo, stats
    Hs = Symbolic(lo, hi, decide_numeric)
    res, _ = decide(N, kind, out, Hs)
    stats['numeric'] = Hs.nnum
    stats['cmp'] += Hs.ncmp
    stats['sim_result'] = res
    return Hs.hi, stats


def rand_game(rng, n):
    is_min = [rng.random() < 0.5 for _ in range(n)]
    opts = []
    for i in range(n):
        deg = rng.randint(1, 3 if n <= 2 else 2)
        oi = []
        for _ in range(deg):
            j = rng.randrange(n)
            k = F(rng.choice([1, 1, 2, 3, 4, 5, 7]), rng.choice([1, 1, 2, 3, 4, 5, 6]))
            oi.append((j, k))
        opts.append(oi)
    h = F(rng.choice([2, 3, 4, 5, 9, 16]), rng.choice([1, 1, 2, 3]))
    if h <= 1:
        h = F(2)
    return is_min, opts, h


def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    ntr = int(sys.argv[2]) if len(sys.argv) > 2 else 200
    nmax = int(sys.argv[3]) if len(sys.argv) > 3 else 3
    rng = random.Random(seed)
    stats = dict(games=0, dec_tests=0, dec_fail=0, rec_fail=0, param_fail=0, notfixed=0,
                 param_numeric_max=0, path_len_fail=0, mutant_caught=0)
    for tr in range(ntr):
        n = rng.randint(1, nmax)
        is_min, opts, h = rand_game(rng, n)
        q = lfp_brute(n, is_min, opts, h)
        stats['games'] += 1
        if any(x is None for x in q) or not is_fixed(n, is_min, opts, h, q):
            stats['notfixed'] += 1
            continue
        for i0 in range(n):
            N, kind, out, o = expanded(n, is_min, opts, h, i0)
            # (a) decision equivalence at the threshold and nearby points
            tests = [q[i0], q[i0] * F(1001, 1000), q[i0] * F(999, 1000), 1 / h, h,
                     F(rng.randint(1, 50), rng.randint(1, 50))]
            for xi in tests:
                if not (1 / h <= xi <= h):
                    continue
                ok, pol = decide(N, kind, out, Numeric(xi, 1))
                stats['dec_tests'] += 1
                if ok != (q[i0] <= xi):
                    stats['dec_fail'] += 1
                    print('DECISION MISMATCH', is_min, opts, h, i0, xi, q, ok)
                if xi == q[i0]:
                    rec = recover(N, kind, out, o, pol, n)
                    if rec[i0] != q[i0]:
                        stats['rec_fail'] += 1
                        print('RECOVERY MISMATCH', is_min, opts, h, i0, q, rec)
            # broken variant: a non-strict verifier must reject the threshold itself
            ok_mut, _ = decide(N, kind, out, Numeric(q[i0], 1), strict=False)
            if not ok_mut:
                stats['mutant_caught'] += 1
            # (c) parametric search
            thr, st = parametric_threshold(n, is_min, opts, h, i0)
            stats['param_numeric_max'] = max(stats['param_numeric_max'], st['numeric'])
            if thr[0] != q[i0] ** thr[1]:
                stats['param_fail'] += 1
                print('PARAMETRIC MISMATCH', is_min, opts, h, i0, q, thr, st)
        # (b) path-product form: each q_i is a product of <= n factors from {k_e} and h^{+-1}
        factors = sorted({k for oi in opts for (_, k) in oi})
        for i in range(n):
            okp = False
            for L in range(0, n):
                for combo in itertools.combinations_with_replacement(factors, L):
                    p = F(1)
                    for c in combo:
                        p *= c
                    if p * h == q[i] or p / h == q[i]:
                        okp = True
                        break
                if okp:
                    break
            if not okp:
                stats['path_len_fail'] += 1
                print('NOT A SHORT PATH PRODUCT', is_min, opts, h, i, q)
    print(stats)
    bad = [k for k in ('dec_fail', 'rec_fail', 'param_fail', 'notfixed', 'path_len_fail')
           if stats[k]]
    if not stats['mutant_caught']:
        bad.append('mutant not caught')
    print('clipped translation game: all checks passed' if not bad
          else f'clipped translation game: FAILED {bad}')
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
