"""Sharp Pauli prices and exact column generation for an oriented even cycle.

Label the cycle 0,1,...,m,m+1 in order, with the priced edge from 0
to m+1. Pass m interior coherences to use the physical table, or None
for its full squarefree coefficient. All entries are in the K basis.
"""

from fractions import Fraction as Q
from functools import cache

from squarefree import _bits, _subsets, _tables


def cycle(n):
    """Return the adjacency masks for an even cycle."""
    if n < 4 or n % 2:
        raise ValueError("need an even length at least four")
    return tuple((1 << ((j-1) % n)) | (1 << ((j+1) % n)) for j in range(n))


def path_sum(t):
    """Signed sum on a path by conditioning on the final selection bit."""
    a, b = 1, 0
    for x in t:
        a, b = a+b, x*(b-a)
    return a+b


def rates(n, settings=None):
    """Return full mass, forward and reverse prefix capacities, in linear time."""
    cycle(n)
    m = n-2
    if settings is None:
        caps = [((l+2) << l)//2 for l in range(m, -1, -1)]
        return 1, caps, caps.copy()
    t = tuple(map(Q, settings))
    if len(t) != m or not all(0 < x < 1 for x in t):
        raise ValueError("one positive strict coherence per interior site")

    def side(t):
        suffix = [Q(1)]
        a, b = Q(1), Q(0)
        for x in reversed(t):
            a, b = a+b, x*(b-a)
            if a+b <= 0:
                raise ValueError("interior path must pass strictly")
            suffix.append(a+b)
        price = path_sum((*t[:-1], -t[-1]))/suffix[-1]
        weight = Q(1)
        caps = []
        for j, x in enumerate(t):
            caps.append(price*weight*suffix[m-j-1])
            weight *= x
        caps.append(price*weight)
        return weight, caps

    mass, a = side(t)
    return mass, a, side(t[::-1])[1]


def price(n, settings=None):
    """Minimum forward multiplier if the reverse orientation is unavailable."""
    mass, caps, _ = rates(n, settings)
    if n == 4:
        return Q(mass, caps[-1])
    return Q(2*mass, sum(caps)-caps[-2])


def feasible(n, settings, forward, reverse):
    """Sharp two-orientation test."""
    x, y = Q(forward), Q(reverse)
    if min(x, y) < 0:
        return False
    mass, a, b = rates(n, settings)
    if n == 4:
        return min(x*a[0]+y*b[-1], y*b[0]+x*a[-1]) >= mass
    return x*(sum(a)-a[-2])+y*(sum(b)-b[-2]) >= 2*mass


def routes(n, mass, caps):
    """Forward paths from the two alternating labels and their weights."""
    f, i = 1, 1 << (n-1)
    full = 2*i-1
    x = full//3
    y = full ^ x
    yield mass, (x, f)
    if n == 4:
        yield mass, (y, full ^ i)
        return
    for k in range(1, n):
        if k == n-2:
            continue
        weight = caps[k-1] - (mass if k == 1 else 0)
        prefix = (1 << k)-1
        t = y if k % 2 else y | (1 << k)
        s = full ^ i if k == n-1 else full ^ i ^ (1 << k)
        steps = [y] if k % 2 else [y, i, t]
        steps.append(s)
        if s != prefix:
            steps.append(prefix)
        yield weight, tuple(steps)


def target(n, settings, forward, reverse):
    """All K coefficients by direct evaluation or by the two ratio convolutions."""
    g = cycle(n)
    i, full = 1 << (n-1), (1 << n)-1
    interior = full ^ i ^ 1
    f, d = 2, i >> 1
    if settings is not None:
        t = tuple(map(Q, settings))
        z = path_sum(t)
        r = path_sum((-t[0], *t[1:]))/z
        s = path_sum((*t[:-1], -t[-1]))/z
        c = path_sum((-t[0], *t[1:-1], -t[-1]))/z
        weights = [Q(1)]
        for val in (1, *t, 1):
            weights += [val*u for u in weights]
        base = {0: c+(forward+reverse)*r*s, 1: forward*s, i: reverse*r, i+1: 1}
        return [weights[a]*base[a & (1 | i)] for a in range(full+1)]
    _, h, b = _tables(g)

    @cache
    def ratio(mask, j):
        return b[j]+sum(h[u]*(-1)**((u & mask).bit_count())*b[j ^ u] for u in _subsets(j))

    @cache
    def both(j):
        return ratio(d, j)+sum(ratio(f, u)*ratio(d, j ^ u) for u in _subsets(j))

    result = [0]*(full+1)
    for j in [0, *_subsets(interior)]:
        k = interior ^ j
        for u in [0, *_subsets(k)]:
            result[j] += b[k ^ u]*(ratio(f | d, u)+(forward+reverse)*both(u))
            result[j | 1] += b[k ^ u]*forward*ratio(d, u)
            result[j | i] += b[k ^ u]*reverse*ratio(f, u)
        result[j | i | 1] = b[k]
    return result


def forest_column(g, mask):
    """The product of I+K_C over the components of a proper selection."""
    col = {0: 1}
    while mask:
        new = mask & -mask
        component = new
        while new:
            bit = new & -new
            fresh = g[bit.bit_length()-1] & mask & ~component
            component |= fresh
            new = (new ^ bit) | fresh
        col.update({s | component: 1 for s in col})
        mask ^= component
    return col


def certificate(n, settings=None, forward=None, reverse=0):
    """Generate exact Pauli columns. Default to the minimum forward price."""
    g = cycle(n)
    mass, a, b = rates(n, settings)
    l = price(n, settings) if forward is None else Q(forward)
    r = Q(reverse)
    if not feasible(n, settings, l, r):
        raise ValueError("insufficient price")
    residual = target(n, settings, l, r)
    full = (1 << n)-1
    x = full//3
    y = x ^ full
    h = _tables(g)[1]

    def subtract(weight, col):
        assert weight >= 0
        for s, val in col.items():
            residual[s] -= weight*val
        return weight, col

    yield subtract(mass, {0: 1, x: -h[x], y: -h[y], full: 1})
    if n == 4:
        charges = ((x, 1, l*a[0]), (y, 8, r*b[0]))
        for root, single, limit in charges:
            w = min(mass, limit)
            for t, load in ((single, w), (full ^ single, mass-w)):
                if load:
                    yield subtract(load, {0: 1, root: h[root], t: -h[t], root ^ t: -h[root ^ t]})
    else:
        def reflect(s):
            return sum(1 << (n-bit.bit_length()) for bit in _bits(s))

        for caps, factor, rev in ((a, l, False), (b, r, True)):
            portion = factor*(sum(caps)-caps[-2])/(l*(sum(a)-a[-2])+r*(sum(b)-b[-2]))
            scale = Q(2*mass, sum(caps)-caps[-2])
            for amount, path in routes(n, mass, [scale*c for c in caps]):
                if not amount or not portion:
                    continue
                if rev:
                    path = tuple(map(reflect, path))
                for s, t in zip(path, path[1:]):
                    col = {0: 1, s: h[s], t: -h[t], s ^ t: -h[s ^ t]}
                    yield subtract(portion*amount, col)
    assert residual[full] == 0
    for mask in range(full-1, 0, -1):
        if residual[mask]:
            yield subtract(residual[mask], forest_column(g, mask))
    assert not any(residual)
