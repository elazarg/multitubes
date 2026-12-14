"""Check the flip projection by direct pairs and the two-price identity by convolution."""

from fractions import Fraction as Q
from functools import cache
from itertools import product

from incidence_split_check import sign, subsets, tables, times
from independent_split_check import graph, moments
from squarefree import _tables
from squarefree_check import blocks, connected


def components(g):
    """Enumerate pairs directly, independently of the triple implementation."""
    odd, h, b = _tables(g)
    full = len(h)-1
    counts = [0]*4
    for j, neighbors in enumerate(g):
        i = 1 << j
        left = {s for s in range(full+1) if s & i}
        counts[0] += neighbors.bit_count()
        while left:
            group = [left.pop()]
            for s in group:
                for t in tuple(left):
                    if s & odd[t] == t & odd[s]:
                        assert h[s]*h[t] == h[s ^ t]
                        group.append(t)
                        left.remove(t)
            for k in range(len(g)):
                f = 1 << k
                if neighbors & f:
                    values = [h[s]*b[full ^ s] for s in group if s & f]
                    mass = sum(values)
                    assert mass <= 0
                    counts[1] += 1
                    counts[2] += mass == 0
                    counts[3] += mass == 0 and bool(values)
    return counts


def square_family(k):
    # Left order i,u,v, right order f,g,R.
    right = (3, 7)+(6,)*k
    g = tuple(sum(8 << j for j, col in enumerate(right) if col >> a & 1)
              for a in range(3))+right
    odd, h, b = _tables(g)
    full = len(h)-1
    load = 0
    for j in range(1 << k):
        s = 27 | (j << 5)
        partners = [t for t in range(1, full+1, 2) if s != t and s & odd[t] == t & odd[s]]
        assert partners == [s ^ 24]
        assert h[s] == 1 and b[full ^ s] == 3**(k-j.bit_count())
        load += b[full ^ s]
    assert load == 4**k
    return 1 << k


def prices(g, a, d):
    """Expand every stabilizer coefficient of the physical preparation.

    Give the full support a price above the uniform sufficient bound.
    Other supports use the ordinary squarefree vertex, at prices (1,1).
    """
    _, h, inv = _tables(g)
    full = len(h)-1
    t = moments([Q(1, 12+j) for j in range(len(g))])

    @cache
    def z(omit, mask=0):
        return sum(h[v]*t[v]*sign(mask & v) for v in subsets(full ^ omit))

    assert min(z(0, mask) for mask in range(full+1)) > 0
    r, s, c = [z(0, mask)/z(0) for mask in (a, d, a | d)]
    ti = 1/(2*s)
    tf = (1-ti*s)/(r+ti*c)
    assert tf*r+ti*s+tf*ti*c == 1
    _, ratio = tables(g)
    rf, ri, joint = map(ratio, (a, d, a | d))
    w = [t[u]*z(u) for u in range(full+1)]
    price = [Q(1)]*full+[1+s]
    assert ti*s*price[full] > 1

    def remaining(j, mask, p, rate):
        cost = sum(w[j | y]*p[j | y]*ratio(mask)[y] for y in subsets(full ^ j))
        return w[j]-rate*cost

    # Basis order is neither endpoint, f, i, both.
    out = [[Q(0)]*4 for _ in range(full+1)]
    bf, bi, bc = [times(q, inv) for q in (rf, ri, joint)]
    both = times(rf, bi)
    for j in range(full+1):
        x = tf*remaining(j, d, price, ti)
        y = ti*remaining(j, a, [1]*(full+1), tf)
        assert x > 0 and y > 0
        delta = sum(weight*(value-z(j, mask)/z(j)) for weight, value, mask in
                    [(tf, r, a), (ti, s, d), (tf*ti, c, a | d)])
        assert delta > 0 if j else delta == 0
        q = tf*ti*w[j]
        for u in subsets(j):
            v = j ^ u
            out[u][0] += (w[j]*delta*inv[v]+x*bf[v]+y*bi[v]
                          + q*(bc[v]+(price[j]+1)*both[v]))
            out[u][1] += x*inv[v]+q*price[j]*bi[v]
            out[u][2] += y*inv[v]+q*bf[v]
            out[u][3] += q*inv[v]
    assert out == [[v, tf*v, ti*v, tf*ti*v] for v in t]


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions')
    for n in range(4, 9):
        counts = [components(g) for g in blocks(n)]
        print(n, *map(sum, zip(*counts)))
    print('Forced transfers', sum(square_family(k) for k in range(1, 8)))
    tested = 0
    for edges in range(16):
        g = graph(2, edges)
        if connected(g, 15):
            for a, d in product(range(1, 4), (4, 8, 12)):
                prices(g, a, d)
                tested += 1
    print('Price tests', tested)


if __name__ == '__main__':
    main()
