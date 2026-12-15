"""Rational checks for stabilizer support on a path attached at threshold."""

from fractions import Fraction as Q

from marked_capacity import ratio


def subsets(s):
    j = s
    while j:
        yield j
        j = (j-1) & s


def check(b, n, extend):
    a = 1/ratio(b)
    t = a*b
    assert 0 < t <= Q(23, 250)
    rate = (1-b)/(1-a)
    alpha = t/(1-a)
    assert 0 < alpha < rate < 1
    # Test (1+sqrt(alpha))**2 < 2(1-a).
    z = 2*(1-a)-1-alpha
    assert z > 0 and z*z > 4*alpha
    e = t*ratio(t)**2
    assert a < e < b
    c = (e/a-1)/(1-e/b)
    assert 0 < c < Q(1, 4)
    N = n+1
    q = e
    if extend:
        while q/a-1 > (alpha/rate)**N*min(q, 1-q/b):
            q = t*ratio(q)
            assert a < q < e
    before = (1 << N)-1
    all_bits = (1 << (N+1))-1
    p = [Q(1)]
    for x in [b]+[t]*n+[q]:
        p += [x*v for v in p]
    h = [(-1)**(s.bit_count()+(s & (s >> 1)).bit_count()) for s in range(len(p))]
    weights = [sum((h[j]*p[j | u] for j in subsets(all_bits ^ u)), p[u])
               for u in range(len(p))]
    gap = (1-b)**N*(q/a-1)
    assert weights[0] == -gap < 0
    for u in range(1, len(p)):
        first = (u & -u).bit_length()-1
        k = (u & before).bit_count()
        factor = q if u > before else 1-q/b
        assert weights[u] >= (1-a)**N*rate**first*alpha**k*factor
    forced = 0
    for s in range(len(p) if extend else before+1):
        if not extend:
            walked = all(c*rate**l <= alpha**((s >> (N-l)).bit_count())
                         for l in range(1, N+1))
            if c*rate**N <= alpha**s.bit_length():
                assert walked
            if not walked:
                continue
        assert weights[0]+gap*h[s]*h[s] == 0
        for u in subsets(s):
            assert weights[u] >= gap
            assert weights[u]+gap*h[s]*h[s ^ u] >= 0
        forced += 1
    if extend:
        assert forced == len(p)
    else:
        assert 2*forced > 1 << N
    return len(p), forced


def settings(m):
    """Check the actual path Pauli letters for every matrix entry at m pairs."""
    selected = sum(1 << (3*i+1) for i in range(m))
    vertices = (1 << (3*m+1))-1

    def stabilizer(x):
        return x, ((x << 1) ^ (x >> 1)) & vertices

    labels = [sum(((x >> (2*i)) & 3) << (3*i+1) for i in range(m))
              for x in range(4**m)]
    tests = [stabilizer(j << (3*i+1)) for i in range(m) for j in (1, 2, 3)]
    assert len({(x & selected, z & selected) for x, z in map(stabilizer, labels)}) == 4**m
    for s in labels:
        for t in labels:
            x, z = (a & selected | b & ~selected
                    for a, b in zip(stabilizer(s), stabilizer(t)))
            if s == t:
                assert (x, z) == stabilizer(s)
            else:
                assert any(((x & v) ^ (z & u)).bit_count() == 1 for u, v in tests)
    return len(labels)**2


def upper_limit():
    """Rational bounds for the binary-tree example and the arbitrary-axis estimate."""
    t = Q(23, 250)
    a = Q(117, 1000)
    assert a*a-(1-t)*a+t < 0
    alpha = Q(105, 1000)
    assert a/(1+a) < alpha
    assert Q(325, 1000)**2 > alpha and Q(1325, 1000)**2 < 2*(1-a)
    assert 256*alpha**3 < (1-a)**6
    assert 0 < (ratio(t)-1)/(1-a*ratio(t)**2) < Q(1, 4)
    assert (2*t+11)**2 > 125
    assert Q(17, 15)**23 > 16
    # Round down at each step so the lower bound stays rational and short.
    x = t
    for _ in range(28):
        if x >= 1:
            break
        x = Q(int(t*ratio(x)**2*10**9), 10**9)
    assert x >= 1
    assert (1-Q(1, 16))**2 > Q(3, 4)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    counts = [check(Q(k-1, k), n, extend)
              for k in (8, 9, 13, 25, 64) for n in range(8) for extend in (False, True)]
    print(sum(n for n, _ in counts), 'path weights,', sum(m for _, m in counts),
          'forced labels')
    upper_limit()
    print(sum(settings(m) for m in range(1, 5)), 'Pauli matrix entries')
