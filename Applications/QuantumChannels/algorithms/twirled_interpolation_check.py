"""Exact checks of graph-label pairing, the scalar estimate and the untwirled example."""

from fractions import Fraction as Q
from random import Random


def paired_signs():
    """Every 2-by-3 graph on H, all masks on the second colour and every cut."""
    checked = 0
    for graph in range(64):
        edges = [(1 << i, 1 << (2+j)) for i in range(2) for j in range(3)
                 if graph >> (3*i+j) & 1]
        for cut in range(32):
            crossing = [(i, j) for i, j in edges if bool(i & cut) != bool(j & cut)]
            # Use rates 1/16, ..., 1/20 and clear the common denominator.
            raw = []
            for selection in range(32):
                x = (-1)**sum(bool(i & selection) and bool(j & selection) for i, j in crossing)
                for i in range(5):
                    if not (selection >> i & 1):
                        x *= 16+i
                raw.append(x)
            spec = [sum(x*(-1)**((s & a).bit_count()) for s, x in enumerate(raw))
                    for a in range(32)]
            assert min(spec) > 0
            for n in range(4, 32, 4):
                for a in range(32):
                    b = a ^ n
                    c, d = a ^ (cut & n), b ^ (cut & n)
                    assert spec[a]*spec[b] == spec[c]*spec[d]
                    assert 4*spec[a]*spec[b] <= (spec[c]+spec[d])**2
                    checked += 1
    return checked


def rank(rows):
    """Rank of a binary matrix represented by row masks."""
    pivots = {}
    for x in rows:
        while x:
            i = x.bit_length()
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def cut_ranks():
    """Compare the two reductions to local commutation of actual Pauli words."""
    count = 0
    for graph in range(64):
        adj = [0]*5
        for i in range(2):
            for j in range(3):
                if graph >> (3*i+j) & 1:
                    adj[i] |= 4 << j
                    adj[2+j] |= 1 << i
        for n in range(4, 32, 4):
            pivot = n & -n
            words = []
            for i in range(5):
                a = 1 << i
                if a == pivot:
                    continue
                x = a ^ (pivot if a & n else 0)
                z = adj[i] ^ (adj[pivot.bit_length()-1] if a & n else 0)
                words.append((x, z))
            for cut in range(32):
                left = [v & cut for i, v in enumerate(adj) if not (cut >> i & 1)]
                right = [v & ~cut for i, v in enumerate(adj) if cut >> i & 1]
                r = rank(left)
                k = rank(left + [n & cut]) + rank(right + [n & ~cut]) - 2*r
                for group, expected in ((words, r-(k == 0)), (words+[(0, n)], r+k-1)):
                    form = [sum(((((x & b) ^ (z & a)) & cut).bit_count() % 2) << i
                                for i, (a, b) in enumerate(group)) for x, z in group]
                    assert rank(form) == 2*expected
                count += 1
    return count


def scalar():
    """Generate rational n and sqrt(1-n^2), testing both signs of the kernel."""
    rng = Random(203)
    count = 0
    for _ in range(256):
        terms = []
        for _ in range(5):
            v = Q(rng.randrange(-20, 21), 20)
            n = 2*v/(1+v*v)
            x = Q(rng.randrange(-20, 21), 20)
            terms.append((x, n, (1-v*v)/(1+v*v)))
        if sum(x*n for x, n, _ in terms) < 0:
            terms = [(-x, n, a) for x, n, a in terms]
        p = sum(x*n for x, n, _ in terms)/5
        c = sum(a for _, _, a in terms)/5
        if not p:
            continue
        t2 = p*p/(1-c*c)
        assert 0 < t2 <= sum(x*x for x, _, _ in terms)/5 <= 1
        for u in map(Q, ['-99/100', '-3/4', '-1/4', '0', '1/4', '3/4', '99/100']):
            b = sum(x*x*(1+u*x*n)/(1-u*u*x*x) for x, n, _ in terms)/5
            a = sum((1-n*n)/(1+u*x*n) for x, n, _ in terms)/5
            assert (p+u*b)**2 <= b*(1+u*p+u*u*b-a)
            assert a*(1+u*p) >= c*c
            lhs = sum((1+j*n)*(1-x*x)/(1-j*u*x)
                      for x, n, _ in terms for j in (-1, 1))/10
            assert lhs == 1+u*p-(1-u*u)*b
            assert lhs <= (1-t2)*(1+u*p)/(1-u*u*t2)
            count += 1
    return count


def beta_substitution():
    """Cancel the fractional powers and check the remaining rational factor."""
    for i in range(-40, 41):
        x = Q(i, 41)
        k = (1+x)/(1-x)
        for y in map(Q, ['1/100', '1/3', '1', '5', '100']):
            w = k*y/(1+k*y)
            dw = k/(1+k*y)**2
            kernel = (1-x*x)/(1-(2*w-1)*x)
            # The beta density is (w/(1-w))**alpha / w up to normalization.
            assert w/(1-w) == k*y
            assert kernel*dw/w == (1-x)/(y*(1+y))


def star():
    t, r = Q(9, 41), Q(1, 10)
    u = r*r
    k = t*(1-u)/(1+u)
    c = (k*u, t*u, -t)
    signs = (1, 1, -1)
    w = [abs(a)/(1-k*s) for a, s in zip(c, signs)]
    assert all(a == (s-k)*v for a, s, v in zip(c, signs, w))
    assert sum(c) == -k and tuple(-a for a in c) == (-k*u, -t*u, t)
    slack = 1-u-2*sum(w)
    assert slack > 0 and slack**2*(1-k*k) > (2*r*(1+t))**2
    assert 0 < k < t < 1
    # Twirling by the leaf generators removes the YY,ZZ terms in E'.
    # The two eigenvalues of the resulting Bell-axis test are nonnegative.
    for s in (-1, 1):
        e = 1+s*u
        f = 1-sum(w)+s*(u+w[0])
        assert f >= 0 and e*e*(1-t*t) >= f*f*(1-k*k)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    beta_substitution()
    star()
    print('Verified the star, graph-label quadruples and scalar tests:', paired_signs(), scalar())
    print('Verified both local rank formulas:', cut_ranks())
