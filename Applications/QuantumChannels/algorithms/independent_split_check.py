"""Exact checks of the physical two-edge path rule in independent-split.md."""

from fractions import Fraction as Q
from itertools import product

from squarefree import _tables


def graph(m, edges):
    adj = [0]*(m+2)
    for i, j in product(range(m), range(2)):
        if edges >> (2*i+j) & 1:
            adj[i] |= 1 << (m+j)
            adj[m+j] |= 1 << i
    return tuple(adj)


def moments(t):
    out = [Q(1)]
    for x in t:
        out += [x*v for v in out]
    return out


def signed(sign, values, flip=0):
    return sum(s*v*(-1)**(i & flip).bit_count()
               for i, (s, v) in enumerate(zip(sign, values, strict=True)))


def interpolation(m, edges, scale):
    # Solve for the last coherence at threshold, then shrink all contacts.
    _, sign, _ = _tables(graph(m, edges))
    mask = (1 << m)-1
    fixed = [Q(1, 9), Q(1, 8)]
    init = [Q(1, 11+i) for i in range(m-1)]
    z0, z1 = [signed(sign, moments(init+[x]+fixed)) for x in (0, 1)]
    high = init+[z0/(z0-z1)]
    top = moments(high+fixed)
    assert signed(sign, top) == 0
    assert all(signed(sign, top, f) >= 0 for f in range(len(top)))
    low = moments([x/scale for x in high]+fixed)
    r = signed(sign, low, mask)/signed(sign, low)
    assert r >= (scale+1)/(scale-1)
    out = [0]*len(low)
    base = moments([0]*m+fixed)
    for selection in range(1, mask+1):
        k = selection.bit_count()
        weight = (r*(scale-1)**(m-k)-(-1)**k*(scale+1)**(m-k))/scale**m
        assert weight >= 0
        active = [v if i & mask & ~selection == 0 else 0 for i, v in enumerate(top)]
        factor = signed(sign, active)/signed(sign, base)
        for i in range(len(out)):
            out[i] += weight*(active[i]-factor*base[i])
    assert out == [v*(r-(-1)**(i & mask).bit_count()) for i, v in enumerate(low)]
    return len(out)


def erasures():
    count = 0
    for edges in range(64):
        _, sign, _ = _tables(graph(3, edges))
        values = moments([Q(1, j) for j in range(10, 15)])
        for mask in range(1, 32):
            bit = mask & -mask
            other = mask ^ bit
            zero = [0 if i & bit else v for i, v in enumerate(values)]
            z = signed(sign, values)
            u = signed(sign, zero)/z
            q = 1-1/u
            top = [v/q if i & bit else v for i, v in enumerate(values)]
            r = signed(sign, values, mask)/z
            r0 = signed(sign, zero, other)/signed(sign, zero)
            assert signed(sign, top) == 0
            assert 1 < u <= (1+r)/2 and u*r0 <= r
            assert 2-1/u <= 2*r/(r+1)
            h = (2*u-1)*r0**2
            assert h <= r*r
            for i, v in enumerate(values):
                flip = (-1)**(other & i).bit_count()
                lhs = (h-(-1)**(mask & i).bit_count())*v
                rhs = ((1-q)*h-(1+q)*flip)*zero[i]+q*(h+flip)*top[i]
                assert lhs == rhs
            count += 1
    return count


def split(a, d, edges, u, w):
    # Three contact sites, two more background sites and the path a,v,b.
    adj = graph(3, edges)
    _, sign, _ = _tables(adj)
    bg = moments([Q(1, k) for k in range(11, 16)])
    r, s, c = (signed(sign, bg, j)/signed(sign, bg) for j in (a, d, a ^ d))
    k = c/(r*s)
    assert 0 < k <= 1
    x, y = u, w*(1-u)/(1-k*u)
    z = k*x*y
    p = (1-x-y+z)/(1+x+y+z)
    assert 0 < p < 1 and 1+1/z > 4*r*r/(r+1)
    low = (1+p)*y
    f = ((1+p)*x+(1-low)/(1-k*low))/2
    l = (1-f)/(1-k*f)
    q = (1+p)*x*y/(f*l)
    assert 0 < q and 0 < (1+p)*x < f <= 1 and 0 < low < l <= 1
    assert x > q*f and y > q*l
    # Local order a,b,v. Include the signs from the ambient graph.
    big = tuple(m | ((a >> i & 1) << 5) | ((d >> i & 1) << 6)
                for i, m in enumerate(adj)) + (a | 128, d | 128, 96)
    _, labels, _ = _tables(big)
    rows = [
        {0: q, 1: q*f/r, 2: q*l/s, 3: q*f*l/(r*s)},
        {0: x-q*f, 1: (x-q*f)/r}, {0: y-q*l, 2: (y-q*l)/s},
        {0: p*x, 5: p*x/r}, {0: p*y, 6: p*y/s},
        {0: p*(1+2*z), 4: p, 3: -p*z/c, 7: p*z/c},
    ]
    evals = [signed(labels[32*j:32*(j+1)], bg) for j in range(8)]
    for row in rows:
        assert sum(evals[j]*v for j, v in row.items()) == 0
    actual = [sum(row.get(j, 0) for row in rows) for j in range(8)]
    assert actual == moments([x/r, y/s, p])
    # Verify both sectors on every bit word for arbitrary background selections.
    for i, j, xi in product(range(2), range(2), (-1, 1)):
        parity = xi*(-1)**(i+j)
        diag = (rows[-1][0]+parity*rows[-1][4])/(2*p)
        flip = (rows[-1][3]+parity*rows[-1][7])/(2*p)
        assert diag == (z if parity < 0 else 1+z)
        assert flip == (-z/c if parity < 0 else 0)
        if parity < 0:
            e = int(xi == 1)
            assert i == j ^ e
            assert (i*a) ^ (j*d) == (e*a) ^ (j*(a ^ d))
        else:
            assert ((1-i)*a) ^ (j*d) == ((i*a) ^ (j*d) ^ a)
    # Span after projecting away all coordinates omitting v.
    projections = [{j for j in row if j & 4} for row in rows[3:5]]
    projections.extend([{4}, {7}])
    assert projections == [{5}, {6}, {4}, {7}]


def star():
    w = Q(1, 1000)
    adj = (16,)*4+(15,)
    _, sign, _ = _tables(adj)
    values = moments([w/10]*4+[Q(9, 11)])
    assert min(signed(sign, values, f) for f in range(32)) > 0
    r = signed(sign, values, 15)/signed(sign, values)
    cost = {2: 1, 3: -7, 4: 2800}
    sep = sum(cost.get(i.bit_count(), 0)*10**i.bit_count()*values[i]
              *(r-(-1)**i.bit_count())/(r-1) for i in range(16))
    assert sep == 6*w**2-28*w**3*(1+6*w*w/100+w**4/10000)/(4*w+4*w**3/100)+2800*w**4
    assert sep < 0 and 7*(Q(100, 891)+Q(1, 100)) < 1


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    coefficients = sum(interpolation(m, edges, scale)
                       for m in range(1, 4) for edges in range(4**m)
                       for scale in [Q(11, 10), Q(2), Q(5)])
    count = 0
    for a, d in product(range(1, 8), repeat=2):
        if a & ~d:
            continue
        for edges in range(64):
            for u, w in [(Q(1, 4), Q(3, 5)), (Q(7, 8), Q(1, 7))]:
                split(a, d, edges, u, w)
                count += 1
    star()
    print(coefficients, 'interpolation coefficients,', erasures(), 'erasures,',
          count, 'splits, star obstruction OK')
