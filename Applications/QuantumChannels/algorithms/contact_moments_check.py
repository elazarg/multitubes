"""Exact scalar and signed-polynomial checks for copying with many contacts."""

from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, prod


def scalar():
    # Coefficients of m in increasing order and of the polynomial lower bound.
    m = [1, Q(3, 4), Q(17, 24), Q(1, 2), Q(1, 24)]
    p = [Q(0)]*14
    for j, v in enumerate(m):
        p[j] -= v
    for j in range(13):
        v = Q(2, 3)**j/factorial(j)
        p[j] += v
        p[j+1] += v
        if j >= 6 and j % 2 == 0:
            p[j] -= Q(1 + (j == 12), factorial(j))
    assert 2*64 < 13*14
    b = [sum(p[j]*8**j*comb(i, j)/comb(13, j) for j in range(i+1))
         for i in range(14)]
    assert b[0] == 0 and min(b[1:]) > Q(1, 6)
    assert sum(v*8**j for j, v in enumerate(m)) == 479
    assert sum(Q(4**j, factorial(j)) for j in range(13)) + 2*Q(4**13, factorial(13)) < 55
    assert 4*256 < 32*55 < 9*256-479
    for x in (Q(88, 1000), Q(1)):
        assert (1+x)**4 <= 16*x
    for x in (Q(37, 1000), Q(1)):
        assert (1+x)**4 <= 16*x*(2-x)
    # f evaluated at the mean, and the second derivative of its polynomial part.
    for l in map(Q, range(9)):
        y = l
        cost = (1+l*l+l**4 - (1+Q(5, 2)*l*l)*comb(int(l), 2)
                + 2*l*comb(int(l), 3) - comb(int(l), 4))
        assert cost == sum(v*y**j for j, v in enumerate(m))
        for y in map(Q, range(5)):
            second = 1+Q(5, 2)*l*l-2*l*(y-1)+y*y/2-Q(3, 2)*y+Q(11, 12)
            assert second == (y-2*l-Q(3, 2))**2/2 + (l-1)**2/2 + Q(7, 24)
    return min(b[1:])


def sub(mask):
    yield 0
    x = mask
    while x:
        yield x
        x = (x-1) & mask


def check(links, outside, rates, brates):
    """N has one mask per site into a first layer of B, followed by a second."""
    n, b = len(links), len(outside)
    all_b = (1 << len(brates))-1
    full = (1 << n)-1
    weight = [Q(1)]
    for v in rates + brates:
        weight += [v*x for x in weight]
    # Compute the all-minus sum directly on H, independently of the mask formula.
    adj = [s << n for s in links] + [s << (n+b) for s in outside]
    signs = []
    for s in range(len(weight)):
        e = sum((a & s).bit_count() for i, a in enumerate(adj) if (s >> i) & 1)
        signs.append((-1)**(s.bit_count()+e))
    z = sum(a*v for a, v in zip(signs, weight))
    flipped = sum(a*v*(-1)**((s & full).bit_count())
                  for s, (a, v) in enumerate(zip(signs, weight)))
    if z <= 0:
        return False

    def background(omit, mask=0):
        return sum(signs[s << n]*weight[s << n]*(-1)**((s & mask).bit_count())
                   for s in sub(all_b ^ omit))

    zb = background(0)
    assert zb > 0
    ratios = [background(0, i)/zb for i in range(1 << b)]
    deleted = [background(i)/zb for i in range(1 << b)]
    assert all(y >= d >= 1 for y, d in zip(ratios, deleted))
    r = [Q(0)]*(n+1)
    rs = []
    costs = []
    w = [t*ratios[a] for a, t in zip(links, rates)]
    l = sum(w)
    union = 0
    for a in links:
        union |= a
    overlap = all(n-sum((a >> j) & 1 for a in links) <= 4
                  for j in range(b) if union >> j & 1)
    high = Q(0)
    for s in range(full+1):
        mask = touched = 0
        for i, a in enumerate(links):
            if s >> i & 1:
                mask ^= a
                touched |= a
        k = s.bit_count()
        rs.append(weight[s]*ratios[mask])
        r[k] += rs[s]
        # Separate neighbour variables, squarefree inverse.
        c = -sum((-1)**a.bit_count()*rs[a]*costs[s ^ a] for a in sub(s) if a) if s else Q(1)
        assert 0 <= c <= 1
        costs.append(c)
        if k >= 6 and k % 2 == 0 and overlap:
            assert touched == union
            assert prod(ratios[a] for i, a in enumerate(links) if s >> i & 1) >= deleted[union]**(k-4)
            high += weight[s]*deleted[touched]**2
    assert sum(r) == flipped/zb and sum((-1)**i*x for i, x in enumerate(r)) == z/zb
    probabilities = [sum((-1)**(k-i)*comb(k, i)*r[k] for k in range(i, n+1))
                     for i in range(n+1)]
    assert min(probabilities) >= 0 and sum(probabilities) == 1
    assert all(sum(comb(j, k)*x for j, x in enumerate(probabilities)) == r[k]
               for k in range(n+1))
    assert r[1] == l and 2*r[2] <= l*l
    u = z/flipped
    assert 0 < u < 1 and 16*u*u/(1+u)**4 <= 2*(z/zb)**2*(1+l)/(1+u)
    # Ordinary reciprocal after setting all neighbour scales equal.
    c = [Q(1)]
    for k in range(1, n+1):
        c.append(-sum((-1)**i*r[i]*c[k-i] for i in range(1, k+1)))
        assert sum(v for s, v in enumerate(costs) if s.bit_count() == k) <= c[k]
    assert 1+c[2]+c[4]+high < (1+l)*sum(r)
    return True


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    print('Smallest nonconstant Bernstein coefficient', scalar())
    total = 0
    for links in product(range(4), repeat=4):
        for layer in product(range(2), repeat=2):
            total += check(links, layer, [Q(1, i) for i in range(7, 11)], [Q(1, 13)]*3)
    assert total == 1024
    print('Checked all backgrounds with four neighbours and layers of two and one', total)
    for n in (6, 8):
        for links in ([3]*n, [1, 2, 3, 3]*(n//4)+[3]*(n % 4), [0]*n):
            assert check(links, [1, 1], [Q(1, 4)]*n, [Q(1, 1000)]*3)
    print('Checked higher orders on six further examples')
