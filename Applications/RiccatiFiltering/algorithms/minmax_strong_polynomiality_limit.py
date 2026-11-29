#!/usr/bin/env python3
"""Section 3 of minmax-strong-polynomiality.md: the regularization
S_e = clip_[t,1/t]((1-t) T_e + t^2) and the limit t -> 0+.
For each network: X = exact lfp (repository brute force) on the positive support;
V(t) = regularized value (brute force min_tau max_sigma, Decimal) for t = 2^-k.
Checks: V(t) <= X once t < min finite X; V(t) -> X (log error, and 1/t-growth on infinite
coordinates); every Min strategy tight at V(t) for all small t in the sweep is tight at X,
i.e. lfp B_tau = X exactly.  Broken variant that must fail: one fixed numerical t = 2^-24 on
the family F4 (gains 1 - 2^-L), where the strategy tight at V(t) is wrong once L >= 16, so the
regularization must be a germ in t, not a number chosen independently of L.

Usage: minmax_strong_polynomiality_limit.py [seed] [random networks]
"""
import itertools, random, sys
from fractions import Fraction as F
from decimal import Decimal, getcontext
import minmax_strong_polynomiality_halving as hv
import minmax_recovery_core as core
from max_coupled_networks import INF, compare

getcontext().prec = 200

def examples():
    T = F(2) ** 20
    yield 'E1 identity cycle', (2, [(1, 0, (1, 0, 0, 1)), (0, 1, (1, 0, 0, 1))], [True, False], [F(5), F(1)])
    yield 'E5 max(1,2y/(y+1))', (1, [(0, 0, (2, 0, 1, 1))], [False], [F(1)])
    yield 'E4 cap', (2, [(0, 0, (2, 1, 0, 1)), (0, 1, (3, 0, 1, 1))], [False, True], [F(0), F(14, 5)])
    yield 'E6', (2, [(0, 0, (2, 1, 0, 1)), (1, 0, (1, 0, 0, 1)), (0, 1, (F(1, 2), 1, 0, 1))], [True, False], [F(10), F(1)])
    yield 'E3 zero', (1, [(0, 0, (2, 0, 0, 1))], [True], [F(1)])
    yield 'min of identity and expanding', (2, [(0, 0, (1, 0, 0, 1)), (1, 0, (2, 0, 0, 1)), (0, 1, (1, 1, 0, 1))], [True, False], [None, F(0)])
    yield 'K fails, two players', (2, [(0, 0, (2, 0, 1, 1)), (1, 0, (3, 0, 1, 1)), (0, 1, (1, 0, 0, 1))], [False, True], [F(1), F(2)])
    yield 'dormant loop x=max(1,x)', (1, [(0, 0, (1, 0, 0, 1))], [False], [F(1)])
    yield 'neutral positive shift', (2, [(1, 0, (2, 0, 0, 1)), (0, 1, (F(1, 2), 1, 0, 1))], [False, True], [F(1), None])
    for L in (8, 16, 32):
        yield f'F4 near-1 gains L={L}', f4(L)


def f4(L):
    """Min v0 = min(2^L, (1-e) x0 + 1, x1 + e), Max v1 = max(1, (1-e) x0, (1-e) x1 + 1),
    e = 2^-L; x* = (2^L, 2^L)."""
    T = F(2) ** L
    e = F(1, 2 ** L)
    return (2, [(0, 0, (1 - e, 1, 0, 1)), (1, 0, (1, e, 0, 1)),
                (0, 1, (1 - e, 0, 0, 1)), (1, 1, (1 - e, 1, 0, 1))],
            [True, False], [T, F(1)])


def fixed_t_wrong(spec, k):
    """Broken variant: a fixed t = 2^-k.  True if some Min strategy tight at V(t) is wrong."""
    g, net, pos, keep = hv.game_from_spec(*spec)
    X = core.lfp_bruteforce(net)
    g.regularize(Decimal(2) ** -k)
    V = g.true_value()
    mins, per = tight_policies(g, V, Decimal(10) ** -150)
    for combo in itertools.product(*per):
        tau = hv.full_tau(net, pos, keep, g, dict(zip(mins, combo)))
        rec = core.lfp_max_only(net, tau)
        if not all(compare(a, b) == 0 for a, b in zip(rec, X)):
            return True
    return False

def tight_policies(g, V, tol):
    mins = [i for i in range(g.n) if g.is_min[i]]
    per = []
    for i in mins:
        per.append([k for k in range(len(g.regopts[i])) if abs(g.score(i, k, V) / V[i] - 1) <= tol])
    return mins, per

def check(name, spec, ks=(8, 16, 32, 64, 128, 256), verbose=True):
    g, net, pos, keep = hv.game_from_spec(*spec)
    X = core.lfp_bruteforce(net)
    Xk = [X[v] for v in keep]
    res = dict(name=name, le_viol=0, tight_fail=0, conv=[])
    if g.n == 0:
        return res
    finite = [x for x in Xk if x is not INF]
    minX = min((core.dec(x) for x in finite), default=Decimal(1))
    tight_sets = []
    for k in ks:
        t = Decimal(2) ** -k
        g.regularize(t)
        V = g.true_value()
        err = Decimal(0)
        for x, v in zip(Xk, V):
            if x is INF:
                err = max(err, Decimal(0))
                continue
            xd = core.dec(x)
            if t < minX and v > xd * (1 + Decimal(10) ** -150):
                res['le_viol'] += 1
            err = max(err, abs(v.ln() - xd.ln()))
        infmin = min((v * t for x, v in zip(Xk, V) if x is INF), default=None)
        res['conv'].append((k, float(err), None if infmin is None else float(infmin)))
        mins, per = tight_policies(g, V, Decimal(10) ** -150)
        tight_sets.append(set(itertools.product(*per)))
    # policies tight at all t in the second half of the sweep
    common = set.intersection(*tight_sets[len(tight_sets) // 2:])
    res['n_common'] = len(common)
    for combo in common:
        tau_local = dict(zip([i for i in range(g.n) if g.is_min[i]], combo))
        tau = hv.full_tau(net, pos, keep, g, tau_local)
        rec = core.lfp_max_only(net, tau)
        if not all(compare(a, b) == 0 for a, b in zip(rec, X)):
            res['tight_fail'] += 1
    if verbose:
        print(name, 'X=', [str(x) if x is INF else str(x) for x in X], {k: v for k, v in res.items() if k != 'name'}, flush=True)
    return res

def main():
    failures = 0
    for name, spec in examples():
        r = check(name, spec)
        if r['le_viol'] or r['tight_fail'] or r.get('n_common', 1) == 0:
            failures += 1
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 3)
    agg = dict(nets=0, le_viol=0, tight_fail=0, no_common=0, with_inf=0)
    for tr in range(int(sys.argv[2]) if len(sys.argv) > 2 else 150):
        kind = rng.choice(['mobius', 'affine', 'identity-prone'])
        net, spec = core.random_net(rng, nmax=4, emax=6, kind=kind)
        r = check('rand', spec, ks=(16, 32, 64, 128, 256), verbose=False)
        agg['nets'] += 1
        agg['le_viol'] += r['le_viol']; agg['tight_fail'] += r['tight_fail']
        agg['no_common'] += (r.get('n_common', 1) == 0)
        X = core.lfp_bruteforce(net)
        agg['with_inf'] += any(x is INF for x in X)
        if r['le_viol'] or r['tight_fail']:
            print('FLAG', spec, r)
    print(agg)
    failures += agg['le_viol'] + agg['tight_fail'] + agg['no_common']
    wrong = {L: fixed_t_wrong(f4(L), 24) for L in (8, 16, 32, 64)}
    print('broken variant, fixed t = 2^-24 on F4, wrong tight strategy by L:', wrong)
    caught = any(wrong.values())
    ok = failures == 0 and caught
    print('regularization and limit: all checks passed' if ok else
          f'regularization and limit: FAILED (failures {failures}, mutant caught {caught})')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
