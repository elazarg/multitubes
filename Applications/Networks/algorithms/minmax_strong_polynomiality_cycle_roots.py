#!/usr/bin/env python3
"""The large-log-error estimates for cycle roots of products of nonnegative 2x2 (Mobius)
matrices, as in the paragraph 'Large log errors' of minmax-strong-polynomiality.md.

For a cycle product [[A,B],[C,D]] of regularized local matrices (a,b,d>0, c>=0, ad>=bc):
  * z = positive root of C z^2 + (D-A) z - B = 0;
  * C>0, |A-D| <= 8 sqrt(BC):  z ~ sqrt(B/C);
  * otherwise z ~ (A-D)/C (A>D) or B/(D-A) (D>A);
  * A>=A0=prod a, D>=D0=prod d, AD-BC<=A0 D0, (A-A0)D<=BC, (D-D0)A<=BC;
  * if max(A,D)<2min(A,D) and |A-D|>8sqrt(BC): |A0-D0| within const of |A-D|;
  * log|A0-D0| = max(log A0, log D0) + log(1-e^{-|s|}), s = sum log(a/d).
The script measures every ratio exactly (Fractions) or at 200 digits, on random,
log-uniform and adversarial (hill-climbed) instances, reports the worst constants, and fails
unless each lies within the constant that the argument gives (BOUNDS below).  Two broken
variants must fail: the sqrt(B/C) estimate used for every C > 0, and log|A0-D0| replaced by
max(log A0, log D0) without the correction log|s| for small |s|.

Usage: minmax_strong_polynomiality_cycle_roots.py [seed] [instances] [climbs]
"""
import math
import random
import sys
from decimal import Decimal, getcontext
from fractions import Fraction as F

getcontext().prec = 200
LN2 = Decimal(2).ln()


def D_(x):
    return Decimal(x.numerator) / Decimal(x.denominator)


def ln(x):
    return D_(x).ln() if isinstance(x, F) else x.ln()


def matmul(M, N):
    (a, b), (c, d) = M
    (e, f), (g, h) = N
    return ((a * e + b * g, a * f + b * h), (c * e + d * g, c * f + d * h))


def monomial_max_logs(mats):
    """Log of the largest monomial in each entry of the product mats[-1] ... mats[0]
    (dynamic programming over the path of choices; exact max of sums of logs)."""
    # state: entry (i,j) of the partial product = sum over index paths
    NEG = None
    best = [[Decimal(0), NEG], [NEG, Decimal(0)]]  # identity: log 1 on diagonal
    for M in mats:  # new = M * old
        lg = [[(ln(M[i][j]) if M[i][j] > 0 else NEG) for j in range(2)] for i in range(2)]
        new = [[NEG, NEG], [NEG, NEG]]
        for i in range(2):
            for j in range(2):
                for k in range(2):
                    if lg[i][k] is NEG or best[k][j] is NEG:
                        continue
                    v = lg[i][k] + best[k][j]
                    if new[i][j] is NEG or v > new[i][j]:
                        new[i][j] = v
        best = new
    return best


def analyse(mats, mutant=None):
    P = ((F(1), F(0)), (F(0), F(1)))
    for M in mats:
        P = matmul(M, P)
    (A, B), (C, Dd) = P
    k = len(mats)
    A0 = math.prod(M[0][0] for M in mats)
    D0 = math.prod(M[1][1] for M in mats)
    out = {}
    # exact identities
    det = A * Dd - B * C
    out['A>=A0'] = A >= A0
    out['D>=D0'] = Dd >= D0
    out['det<=A0D0'] = det <= A0 * D0
    out['(A-A0)D<=BC'] = (A - A0) * Dd <= B * C
    out['(D-D0)A<=BC'] = (Dd - D0) * A <= B * C
    if C == 0 and not Dd > A:
        return out, None  # no positive finite root
    Ad, Bd, Cd, Dd_ = D_(A), D_(B), D_(C), D_(Dd)
    if C == 0:
        z = Bd / (Dd_ - Ad)
    else:
        disc = ((Dd_ - Ad) ** 2 + 4 * Bd * Cd).sqrt()
        z = (-(Dd_ - Ad) + disc) / (2 * Cd)
    lz = z.ln()
    lm = monomial_max_logs(mats)
    lA, lB, lC, lD = lm[0][0], lm[0][1], lm[1][0], lm[1][1]
    # entry approximation errors
    ent_err = max(abs(Ad.ln() - lA), abs(Bd.ln() - lB), abs(Dd_.ln() - lD),
                  abs(Cd.ln() - lC) if C > 0 else Decimal(0))
    out['entry_err/((k-1)ln2)'] = float(ent_err / ((k - 1) * LN2)) if k > 1 else 0.0
    sq = (Bd * Cd).sqrt()
    absAD = abs(Ad - Dd_)
    if C > 0 and (absAD <= 8 * sq or mutant == 'sqrt-everywhere'):
        case = 'sqrt'
        ratio = lz - (Bd / Cd).sqrt().ln()
        approx = (lB - lC) / 2
    else:
        # log|A-D| approximations
        if max(Ad, Dd_) >= 2 * min(Ad, Dd_):
            case = 'diag-dominant'
            psi = lA if Ad > Dd_ else lD
            out['|A-D|/max'] = float(absAD / max(Ad, Dd_))
        else:
            case = 'near-diag'
            if C > 0:
                rep = abs(D_(A0) - D_(D0)) / absAD
                out['|A0-D0|/|A-D|'] = float(rep)
            s = (D_(A0).ln() - D_(D0).ln())
            if s == 0:
                out['s=0 in near-diag'] = True
                psi = None
            else:
                # exact identity check
                lhs = abs(D_(A0) - D_(D0)).ln()
                rhs = max(D_(A0).ln(), D_(D0).ln()) + (1 - (-abs(s)).exp()).ln()
                out['identity_err'] = float(abs(lhs - rhs))
                corr = abs(s).ln() if abs(s) < 1 else Decimal(0)
                if mutant == 'no-log-correction':
                    corr = Decimal(0)
                out['|log(1-e^-|s|) - corr|'] = float(abs((1 - (-abs(s)).exp()).ln() - corr))
                psi = max(D_(A0).ln(), D_(D0).ln()) + corr
        if Ad > Dd_:
            exact = (absAD / Cd).ln()
            approx = None if psi is None else psi - lC
        else:
            exact = (Bd / absAD).ln()
            approx = None if psi is None else lB - psi
        ratio = lz - exact
    out['case'] = case
    out['root/approx (ln)'] = float(ratio)
    if approx is not None:
        out['full_err'] = float(abs(lz - approx))
        out['full_err/k'] = float(abs(lz - approx)) / k
    out['k'] = k
    return out, z


def rand_mat(rng, spread, mode):
    while True:
        e = lambda: F(2) ** rng.randint(-spread, spread) * F(rng.randint(1, 64), rng.randint(1, 64))
        a, b, d = e(), e(), e()
        if mode == 'affine':
            c = F(0)
        elif mode == 'near-identity':
            a = F(1) + F(rng.randint(-8, 8), 2 ** rng.randint(1, spread))
            d = F(1)
            b = F(1, 2 ** rng.randint(0, spread))
            c = F(1, 2 ** rng.randint(0, spread)) if rng.random() < 0.7 else F(0)
            if c * b > a * d:
                c = a * d / b
        elif mode == 'det0':
            c = a * d / b  # constant-like (det 0)
        else:
            c = e() if rng.random() < 0.8 else F(0)
            if b * c > a * d:
                c = a * d / b * F(rng.randint(1, 100), 100)
        if a > 0 and d > 0 and b > 0 and a * d >= b * c:
            return ((a, b), (c, d))


# Constants from the argument (natural logarithms).
ROOT_SQRT = math.log((8 + math.sqrt(68)) / 2)   # |A-D| <= 8 sqrt(BC): factor (8+sqrt 68)/2
ROOT_FAR = math.log((1 + math.sqrt(17 / 16)) / 2)  # |A-D| > 8 sqrt(BC): factor < 1.016
REPLACE = math.sqrt(2) / 4                        # |A0-D0| = |A-D| (1 +- 2 sqrt 2 / 8)
CORR = -math.log(1 - math.exp(-1))                # |log(1 - e^-|s|) - log min(|s|, 1)|
TOL = 1e-12


def violations(out):
    """Names of the estimates that an analysed instance violates."""
    bad = []
    for key, v in out.items():
        if isinstance(v, bool) and (key.startswith('s=0') or not v):
            bad.append(key)
    if 'case' not in out:
        return bad
    k = out['k']
    r = out['root/approx (ln)']
    if abs(r) > (ROOT_SQRT if out['case'] == 'sqrt' else ROOT_FAR) + TOL:
        bad.append('root/approx [%s]' % out['case'])
    if out['entry_err/((k-1)ln2)'] > 1 + TOL:
        bad.append('entry_err')
    if '|A-D|/max' in out and not 0.5 - TOL <= out['|A-D|/max'] <= 1 + TOL:
        bad.append('|A-D|/max')
    if '|A0-D0|/|A-D|' in out and abs(out['|A0-D0|/|A-D|'] - 1) > REPLACE + TOL:
        bad.append('|A0-D0|/|A-D|')
    if out.get('identity_err', 0.0) > 1e-150:
        bad.append('identity_err')
    if out.get('|log(1-e^-|s|) - corr|', 0.0) > CORR + TOL:
        bad.append('log correction')
    if 'full_err' in out and out['full_err'] > 2 * (k - 1) * math.log(2) + ROOT_SQRT + TOL:
        bad.append('full_err')
    return bad


def random_instance(rng):
    k = rng.randint(1, 8)
    mode = rng.choice(['generic', 'affine', 'near-identity', 'det0', 'generic'])
    spread = rng.choice([4, 20, 60])
    return [rand_mat(rng, spread, mode) for _ in range(k)]


def main():
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    ntrials = int(sys.argv[2]) if len(sys.argv) > 2 else 4000
    nclimb = int(sys.argv[3]) if len(sys.argv) > 3 else 30
    worst = {}
    fails = {}
    counts = {}
    N = 0
    for trial in range(ntrials):
        mats = random_instance(rng)
        out, z = analyse(mats)
        N += 1
        for key in violations(out):
            fails[key] = fails.get(key, 0) + 1
        for key, v in out.items():
            if isinstance(v, bool) or key == 'k':
                continue
            elif key == 'case':
                counts[v] = counts.get(v, 0) + 1
            else:
                cur = worst.get(key)
                if key == 'root/approx (ln)':
                    kk = key + ' [' + out['case'] + ']'
                    lo, hi = worst.get(kk, (1e9, -1e9))
                    worst[kk] = (min(lo, v), max(hi, v))
                    continue
                if key == '|A0-D0|/|A-D|':
                    lo, hi = worst.get(key, (1e9, -1e9))
                    worst[key] = (min(lo, v), max(hi, v))
                    continue
                worst[key] = v if cur is None else max(cur, v)
    print('random instances:', N, 'cases:', counts)
    for key, v in sorted(worst.items()):
        print(f'  {key}: {v}')
    print('  bounds: sqrt case %.4f, other cases %.4f, |A0-D0|/|A-D| within 1 +- %.4f, '
          'log correction %.4f, full_err <= 2(k-1)ln2 + %.4f'
          % (ROOT_SQRT, ROOT_FAR, REPLACE, CORR, ROOT_SQRT))

    # adversarial hill climbing on full_err/k
    print('adversarial hill climbing (maximize full_err/k):')
    best_overall = 0.0
    for rep in range(nclimb):
        k = rng.randint(1, 6)
        mats = [rand_mat(rng, 30, rng.choice(['generic', 'near-identity'])) for _ in range(k)]
        out, _ = analyse(mats)
        score = out.get('full_err/k', 0.0)
        for it in range(150):
            i = rng.randrange(k)
            (a, b), (c, d) = mats[i]
            which = rng.randrange(4)
            fac = F(2) ** rng.randint(-6, 6) * F(rng.randint(1, 9), rng.randint(1, 9))
            vals = [a, b, c, d]
            vals[which] = vals[which] * fac if vals[which] != 0 else (fac if which == 2 else F(0))
            a2, b2, c2, d2 = vals
            if not (a2 > 0 and b2 > 0 and d2 > 0 and a2 * d2 >= b2 * c2):
                continue
            cand = list(mats)
            cand[i] = ((a2, b2), (c2, d2))
            o2, _ = analyse(cand)
            for key in violations(o2):
                fails['climb: ' + key] = fails.get('climb: ' + key, 0) + 1
            s2 = o2.get('full_err/k', 0.0)
            if s2 > score:
                mats, out, score = cand, o2, s2
        best_overall = max(best_overall, score)
    print('  climbs:', nclimb, 'max full_err/k found:', best_overall, '(in nats; ln 2 = 0.693)')
    print('violations (must be none):', fails or 'none')

    # broken variants: each must violate some estimate
    caught = {}
    mrng = random.Random(rng.randrange(2 ** 30))
    for trial in range(max(1, ntrials // 8)):
        mats = random_instance(mrng)
        for mutant in ('sqrt-everywhere', 'no-log-correction'):
            out, _ = analyse(mats, mutant)
            if violations(out):
                caught[mutant] = caught.get(mutant, 0) + 1
    print('mutants caught (each must be > 0):', caught)
    missed = [m for m in ('sqrt-everywhere', 'no-log-correction') if not caught.get(m)]
    ok = not fails and not missed
    print('cycle-root estimates: all checks passed' if ok else 'cycle-root estimates: FAILED')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
