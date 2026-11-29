#!/usr/bin/env python3
"""The regularized game of Section 3 of minmax-strong-polynomiality.md and the strategy-width
halving scheme of its Section 4, at a fixed small t, in high-precision Decimal arithmetic,
with brute-force exact ground truth.  The limit check imports the regularized game from here
(Game, game_from_spec, full_tau); the halving routines are kept for reruns of the halving
experiments and are not run by minmax_strong_polynomiality_check.py.

Game (after the positive-support reduction): vertex i owned by Max or Min; options are
  ('edge', j, (a,b,c,d), orig)  -- score S_e(x_j)
  ('stop', K or None(=inf), orig)
Regularization: S_e(x) = clip_[t,1/t]((1-t) T_e(x) + t^2); stops likewise, inf -> 1/t.

Per round:  L = val(sigma, BR(sigma)), U = val(BR(tau), tau), W = max ln(U/L);
center y (y = ln L, or the spanning-tree center of the note); four clipped corrections
with radii W/2..W/16; two extractions from y* -/+ W/8 with H = W/8.  The clipped
translation game is solved EXACTLY (up to Decimal rounding) by brute force over Min
choices (including the caps) with Bellman-Ford for the max-only lfp.
Checks: (half) after each correction against the true regularized value v (brute force
min_tau max_sigma), W' <= W/2, and the final Min strategy against the exact x*.
"""
from __future__ import annotations

import itertools
import os
import sys
from decimal import Decimal, getcontext
from fractions import Fraction as F

ALG = os.path.dirname(os.path.abspath(__file__))
if ALG not in sys.path:
    sys.path.insert(0, ALG)
import minmax_recovery_core as core  # noqa: E402
from max_coupled_networks import INF, compare  # noqa: E402

PREC = 200
getcontext().prec = PREC


def D(x):
    return Decimal(x.numerator) / Decimal(x.denominator)


# ---------------------------------------------------------------- game construction

class Game:
    def __init__(self, n, owner_min, options):
        self.n = n
        self.is_min = owner_min
        self.options = options  # list of lists

    def regularize(self, t):
        self.t = t
        self.lo, self.hi = t, 1 / t
        self.regopts = []
        for i in range(self.n):
            ro = []
            for o in self.options[i]:
                if o[0] == 'edge':
                    _, j, (a, b, c, d), orig = o
                    a2 = (1 - t) * D(a) + t * t * D(c)
                    b2 = (1 - t) * D(b) + t * t * D(d)
                    ro.append(('edge', j, (a2, b2, D(c), D(d)), orig))
                else:
                    K = o[1]
                    val = self.hi if K is None else min(self.hi, max(self.lo, (1 - t) * D(K) + t * t))
                    ro.append(('stop', val, o[2]))
            self.regopts.append(ro)

    def score(self, i, k, x):
        o = self.regopts[i][k]
        if o[0] == 'stop':
            return o[1]
        _, j, (a, b, c, d), _ = o
        xj = x[j]
        v = (a * xj + b) / (c * xj + d)
        return min(self.hi, max(self.lo, v))

    # ---- policy pair evaluation (functional graph, exact roots + clamp handling)
    def pair_value(self, choice):
        n = self.n
        val = [None] * n
        state = [0] * n  # 0 unvisited, 1 on stack, 2 done

        def mob(i):
            o = self.regopts[i][choice[i]]
            return o

        for s in range(n):
            if state[s]:
                continue
            path = []
            v = s
            while True:
                if state[v] == 2:
                    break
                if state[v] == 1:
                    # cycle from v
                    idx = path.index(v)
                    cyc = path[idx:]
                    self._solve_cycle(cyc, choice, val)
                    for w in cyc:
                        state[w] = 2
                    path = path[:idx]
                    break
                state[v] = 1
                path.append(v)
                o = mob(v)
                if o[0] == 'stop':
                    val[v] = o[1]
                    state[v] = 2
                    path.pop()
                    break
                v = o[1]
            for w in reversed(path):
                val[w] = self.score(w, choice[w], val)
                state[w] = 2
        return val

    def _solve_cycle(self, cyc, choice, val):
        # cyc = [i0, i1, ...] with input(i_k) = i_{k+1}
        k = len(cyc)
        mats = []
        for i in cyc:
            _, j, (a, b, c, d), _ = self.regopts[i][choice[i]]
            mats.append((a, b, c, d))
        # composite x_{i0} = M0 M1 ... M_{k-1} x_{i0}
        A, B, C, Dd = Decimal(1), Decimal(0), Decimal(0), Decimal(1)
        for (a, b, c, d) in mats:
            A, B, C, Dd = A * a + B * c, A * b + B * d, C * a + Dd * c, C * b + Dd * d
        cands = []
        if C > 0:
            disc = ((Dd - A) ** 2 + 4 * B * C).sqrt()
            z = (-(Dd - A) + disc) / (2 * C)
            cands.append(z)
        elif Dd > A:
            cands.append(B / (Dd - A))
        tmp = dict()

        def run(start_pos, start_val, clamp_ok):
            # set x at cyc[start_pos] = start_val and go around
            x = {}
            x[cyc[start_pos]] = start_val
            pos = start_pos
            for step in range(k):
                prev = (pos - 1) % k
                i = cyc[prev]
                _, j, (a, b, c, d), _ = self.regopts[i][choice[i]]
                raw = (a * x[cyc[pos]] + b) / (c * x[cyc[pos]] + d)
                cl = min(self.hi, max(self.lo, raw))
                if not clamp_ok and cl != raw:
                    return None
                if step == k - 1:
                    newv = cl
                else:
                    x[i] = cl
                pos = prev
            return x, newv

        for z in cands:
            if not (self.lo < z < self.hi):
                continue
            r = run(0, z, False)
            if r is not None:
                x, newv = r
                if abs(newv - z) <= z * Decimal(10) ** (-(PREC - 15)):
                    for i in cyc:
                        val[i] = x.get(i, z)
                    val[cyc[0]] = z
                    return
        for p in range(k):
            for cval in (self.lo, self.hi):
                x, newv = run(p, cval, True)
                if newv == cval:
                    for i in cyc:
                        val[i] = x[i]
                    return
        # fallback: bisection in log space on x_{i0}
        lo, hi = self.lo, self.hi
        for _ in range(int(PREC * 3.4)):
            mid = (lo * hi).sqrt()
            x, newv = run(0, mid, True)
            if newv > mid:
                lo = mid
            else:
                hi = mid
        x, newv = run(0, lo, True)
        for i in cyc:
            val[i] = x[i]
        val[cyc[0]] = lo

    # ---- best response by Howard policy iteration (contraction => terminates)
    def best_response(self, frozen, player_min):
        """frozen: dict vertex->choice for the frozen player's vertices.
        player_min: the responder is Min (True) or Max (False)."""
        n = self.n
        choice = [frozen.get(i, 0) for i in range(n)]
        tol = Decimal(10) ** (-(PREC - 25))
        for it in range(1000):
            x = self.pair_value(choice)
            changed = False
            for i in range(n):
                if self.is_min[i] != player_min:
                    continue
                cur = x[i]
                best_k, best_v = choice[i], cur
                for k in range(len(self.regopts[i])):
                    v = self.score(i, k, x)
                    if (player_min and v < best_v * (1 - tol)) or (not player_min and v > best_v * (1 + tol)):
                        best_k, best_v = k, v
                if best_k != choice[i]:
                    choice[i] = best_k
                    changed = True
            if not changed:
                return choice, x
        raise RuntimeError('policy iteration did not stop')

    def true_value(self):
        """Brute force: v = min over tau of [best response of Max to tau]."""
        best = None
        best_tau = None
        mins = [i for i in range(self.n) if self.is_min[i]]
        for combo in itertools.product(*[range(len(self.regopts[i])) for i in mins]):
            frozen = dict(zip(mins, combo))
            ch, x = self.best_response(frozen, player_min=False)
            if best is None:
                best = list(x)
            else:
                best = [min(a, b) for a, b in zip(best, x)]
        return best


# ---------------------------------------------------------------- clipped translation game

def clipped_lfp(n, is_min, opts, H):
    """Least fixed point of u_i = clip_[-H,H] ext_o (r_o + u_{j_o}); opts[i] = [(r, j), ...].
    Brute force over Min choices (cap or not; Min edge) and Bellman-Ford longest paths."""
    INFD = Decimal('Infinity')
    choices = []
    for i in range(n):
        if is_min[i]:
            choices.append(['cap'] + list(range(len(opts[i]))))
        else:
            choices.append(['cap', 'all'])
    best = None
    for combo in itertools.product(*choices):
        u = [H if c == 'cap' else -H for c in combo]
        imposed = []
        for i, c in enumerate(combo):
            if c == 'cap':
                imposed.append([])
            elif c == 'all':
                imposed.append(opts[i])
            else:
                imposed.append([opts[i][c]])
        changed_set = set()
        for rnd in range(2 * n + 2):
            changed = False
            for i in range(n):
                for (r, j) in imposed[i]:
                    cand = r + u[j]
                    if cand > u[i]:
                        u[i] = cand
                        changed = True
                        if rnd >= n:
                            changed_set.add(i)
            if not changed:
                break
        if changed_set:
            # positive cycles: closure to infinity
            inf = set(changed_set)
            grow = True
            while grow:
                grow = False
                for i in range(n):
                    if i not in inf and any(j in inf for (r, j) in imposed[i]):
                        inf.add(i)
                        grow = True
            for i in inf:
                u[i] = INFD
        if best is None:
            best = u
        else:
            best = [min(a, b) for a, b in zip(best, u)]
    assert all(-H <= x <= H for x in best), best
    return best


def apply_clipped(n, is_min, opts, u, H):
    out = []
    for i in range(n):
        vals = [r + u[j] for (r, j) in opts[i]]
        e = min(vals) if is_min[i] else max(vals)
        out.append(min(H, max(-H, e)))
    return out


def translation_offsets(g, y):
    """r_e = F_e(y_j) - y_i (log units) for every option; stops use j = i."""
    opts = []
    Y = [yy.exp() for yy in y]
    for i in range(g.n):
        oi = []
        for k, o in enumerate(g.regopts[i]):
            if o[0] == 'stop':
                oi.append((o[1].ln() - y[i], i))
            else:
                j = o[1]
                oi.append((g.score(i, k, Y).ln() - y[i], j))
        opts.append(oi)
    return opts


def solve_with_pinned(n, is_min, opts, H):
    """lfp where vertex n is a constant 0 (implemented as Min vertex with single option r=0 to
    a constant): we emulate by an option list with an explicit constant marker."""
    # implement constants directly: option (r, None) means constant r
    INFD = Decimal('Infinity')
    choices = []
    for i in range(n):
        if is_min[i]:
            choices.append(['cap'] + list(range(len(opts[i]))))
        else:
            choices.append(['cap', 'all'])
    best = None
    for combo in itertools.product(*choices):
        u = [H if c == 'cap' else -H for c in combo]
        imposed = []
        for i, c in enumerate(combo):
            if c == 'cap':
                imposed.append([])
            elif c == 'all':
                imposed.append(opts[i])
            else:
                imposed.append([opts[i][c]])
        changed_set = set()
        for rnd in range(2 * n + 2):
            changed = False
            for i in range(n):
                for (r, j) in imposed[i]:
                    cand = r if j is None else r + u[j]
                    if cand > u[i]:
                        u[i] = cand
                        changed = True
                        if rnd >= n:
                            changed_set.add(i)
            if not changed:
                break
        if changed_set:
            inf = set(changed_set)
            grow = True
            while grow:
                grow = False
                for i in range(n):
                    if i not in inf and any(j is not None and j in inf for (r, j) in imposed[i]):
                        inf.add(i)
                        grow = True
            for i in inf:
                u[i] = INFD
        best = u if best is None else [min(a, b) for a, b in zip(best, u)]
    return best


def selfloop_replaced_lfp(n, is_min, opts, H):
    new = []
    for i in range(n):
        oi = []
        for (r, j) in opts[i]:
            if j == i and r != 0:
                oi.append((H if r > 0 else -H, None))
            else:
                oi.append((r, j))
        new.append(oi)
    return solve_with_pinned(n, is_min, new, H)


# ---------------------------------------------------------------- the halving scheme

def spanning_center(g, L, U, R):
    """Sketch's center: forest in input->target direction along OVERLAPPING edges
    (score interval [S_e(L_j), S_e(U_j)] meets [L_i, U_i]); roots get Y_b = L_b;
    Z = S_e(Y_j), multiply by R^k to land in [L_i, R L_i].  Returns (Y, max |k|, number of
    non-overlapping options = would-be deletions)."""
    n = g.n
    W = R.ln()
    ov = {}
    dels = 0
    for i in range(n):
        for k, o in enumerate(g.regopts[i]):
            if o[0] == 'stop':
                lo_s = hi_s = o[1]
            else:
                lo_s, hi_s = g.score(i, k, L), g.score(i, k, U)
            ok = not (hi_s < L[i] or lo_s > U[i])
            ov[i, k] = ok
            if not ok:
                dels += 1
    Y = [None] * n
    maxk = 0
    for root in range(n):
        if Y[root] is not None:
            continue
        Y[root] = L[root]
        frontier = [root]
        while frontier:
            nxt = []
            for j in frontier:
                for i in range(n):
                    if Y[i] is not None:
                        continue
                    for k, o in enumerate(g.regopts[i]):
                        if o[0] == 'edge' and o[1] == j and ov[i, k]:
                            Z = g.score(i, k, Y)
                            kk = int(((L[i].ln() - Z.ln()) / W).to_integral_value(rounding='ROUND_CEILING'))
                            Yi = Z * R ** kk
                            if Yi > R * L[i]:
                                kk -= 1
                                Yi = Z * R ** kk
                            Y[i] = Yi
                            maxk = max(maxk, abs(kk))
                            nxt.append(i)
                            break
            frontier = nxt
    return Y, maxk, dels


def halving(g, v_true=None, center='L', log=None, max_rounds=200):
    n = g.n
    mins = [i for i in range(n) if g.is_min[i]]
    maxs = [i for i in range(n) if not g.is_min[i]]
    sigma = {i: 0 for i in maxs}
    tau = {i: 0 for i in mins}
    tol = Decimal(10) ** (-(PREC - 40))
    rounds = 0
    history = []
    stats = {'half_viol': 0, 'halving_viol': 0, 'center_k': 0, 'selfloop_mismatch': 0,
             'clipped_solves': 0}
    lnv = [x.ln() for x in v_true] if v_true is not None else None
    while True:
        chL, L = g.best_response(sigma, player_min=True)
        chU, U = g.best_response(tau, player_min=False)
        W = max((u / l).ln() for u, l in zip(U, L))
        history.append(W)
        if len(history) >= 2 and W > history[-2] / 2 * (1 + Decimal(10) ** -30) + tol:
            stats['halving_viol'] += 1
        if W <= tol:
            return dict(rounds=rounds, sigma=sigma, tau=tau, value=L, widths=history, **stats)
        if rounds >= max_rounds:
            return dict(rounds=rounds, sigma=sigma, tau=tau, value=L, widths=history,
                        unfinished=True, **stats)
        rounds += 1
        R = W.exp()
        Y = None
        if center == 'tree':
            Y, kk, dels = spanning_center(g, L, U, R)
            stats['center_k'] = max(stats['center_k'], kk)
            stats['deletable'] = stats.get('deletable', 0) + dels
            lnY = [yy.ln() for yy in Y]
            if lnv is not None:
                stats['center_err_over_W'] = max(stats.get('center_err_over_W', 0),
                                                 float(max(abs(a - b) for a, b in zip(lnY, lnv)) / W))
        if Y is None:
            Y = list(L)
        y = [yy.ln() for yy in Y]
        H = W / 2
        for step in range(4):
            opts = translation_offsets(g, y)
            u = clipped_lfp(n, g.is_min, opts, H)
            stats['clipped_solves'] += 1
            # fixed point check
            fu = apply_clipped(n, g.is_min, opts, u, H)
            assert max(abs(a - b) for a, b in zip(fu, u)) <= tol * 10 + Decimal(10) ** -(PREC - 30), 'not fixed'
            # self-loop replacement check
            u2 = selfloop_replaced_lfp(n, g.is_min, opts, H)
            if max(abs(a - b) for a, b in zip(u, u2)) > Decimal(10) ** -(PREC - 40):
                stats['selfloop_mismatch'] += 1
            if lnv is not None:
                for i in range(n):
                    if not (y[i] + u[i] - H - tol <= lnv[i] <= y[i] + u[i] + H + tol):
                        stats['half_viol'] += 1
            y = [a + b for a, b in zip(y, u)]
            H = H / 2
        # y* has error <= W/16; extraction with H = W/8
        H = W / 8
        ylo = [a - H for a in y]
        opts = translation_offsets(g, ylo)
        u = clipped_lfp(n, g.is_min, opts, H)
        stats['clipped_solves'] += 1
        new_sigma = {}
        for i in maxs:
            vals = [r + u[j] for (r, j) in opts[i]]
            new_sigma[i] = max(range(len(vals)), key=lambda k: vals[k])
        yhi = [a + H for a in y]
        opts = translation_offsets(g, yhi)
        u = clipped_lfp(n, g.is_min, opts, H)
        stats['clipped_solves'] += 1
        new_tau = {}
        for i in mins:
            vals = [r + u[j] for (r, j) in opts[i]]
            new_tau[i] = min(range(len(vals)), key=lambda k: vals[k])
        sigma, tau = new_sigma, new_tau


# ---------------------------------------------------------------- from repository networks

def game_from_spec(n, edges, is_min, const):
    """Positive-support reduction of a repository network spec, returning (Game, net, pos)."""
    net = core.make_net(n, edges, is_min, const)
    pos = core.positivity(net)
    keep = [v for v in range(n) if pos[v]]
    idx = {v: k for k, v in enumerate(keep)}
    options = []
    for v in keep:
        ov = []
        c = net.constants[v]
        if c is INF:
            ov.append(('stop', None, None))
        else:
            cv = c.p
            if is_min[v] or cv > 0 or True:
                ov.append(('stop', cv, None))
        for ei in net.incoming[v]:
            e = net.edges[ei]
            m = e.mapping
            if m.a == 0:
                ov.append(('stop', m.b / m.d, ei))
            elif not pos[e.source]:
                ov.append(('stop', m.b / m.d, ei))
            else:
                ov.append(('edge', idx[e.source], (m.a, m.b, m.c, m.d), ei))
        options.append(ov)
    g = Game(len(keep), [is_min[v] for v in keep], options)
    return g, net, pos, keep


def full_tau(net, pos, keep, g, tau_local):
    """Original-network Min strategy: the local tight choice, zero options off support."""
    n = len(net.vertices)
    tau = [None] * n
    loc = {v: k for k, v in enumerate(keep)}
    for v in range(n):
        if not net.is_min[v]:
            continue
        if pos[v]:
            o = g.options[loc[v]][tau_local[loc[v]]]
            tau[v] = o[-1] if o[0] == 'stop' else o[3]
        else:
            # a zero option: ceiling 0 or an edge whose value is 0
            c = net.constants[v]
            if c is not INF and c.p == 0:
                tau[v] = None
            else:
                for ei in net.incoming[v]:
                    m = net.edges[ei].mapping
                    if m.b == 0 and (m.a == 0 or not pos[net.edges[ei].source]):
                        tau[v] = ei
                        break
    return tau


def run_instance(name, spec, t, center='L', check_truth=True, verbose=True):
    g, net, pos, keep = game_from_spec(*spec)
    x_star = core.lfp_bruteforce(net)
    if g.n == 0:
        return dict(name=name, rounds=0, ok=True)
    g.regularize(t)
    v_true = g.true_value() if check_truth else None
    res = halving(g, v_true, center=center)
    tau = full_tau(net, pos, keep, g, res['tau'])
    rec = core.lfp_max_only(net, tau)
    ok = all(compare(a, b) == 0 for a, b in zip(rec, x_star))
    out = dict(name=name, n=g.n, rounds=res['rounds'], ok=ok,
               half_viol=res['half_viol'], halving_viol=res['halving_viol'],
               selfloop_mismatch=res['selfloop_mismatch'], center_k=res['center_k'],
               unfinished=res.get('unfinished', False),
               widths=[float(w) for w in res['widths']],
               center_err_over_W=res.get('center_err_over_W', 0), deletable=res.get('deletable', 0))
    if v_true is not None:
        out['v_err'] = float(max(abs(a.ln() - b.ln()) for a, b in zip(res['value'], v_true)))
    if verbose:
        print(name, {k: v for k, v in out.items() if k != 'widths'},
              'W:', ['%.3g' % w for w in out['widths']], flush=True)
    return out


if __name__ == '__main__':
    pass
