"""Exact path bounds and a physical failure of the simplest triangular rule."""

from fractions import Fraction as F
from itertools import product
from math import prod

from colour_overlap import Overlap, bits
from squarefree_check import connected
from squarefree_obstruction_check import example


def basis(g):
    """Build columns directly, including one even cut when needed."""
    val = [{0: 1}]
    h = [1]
    odd = [0]
    for t in range(1, 1 << len(g)):
        b = t & -t
        odd.append(odd[t ^ b] ^ g[b.bit_length()-1])
        h.append(h[t ^ b] * (1 if b & odd[-1] else -1))
        c = todo = b
        while todo:
            i = todo & -todo
            fresh = g[i.bit_length()-1] & t & ~c
            todo = (todo ^ i) | fresh
            c |= fresh
        if c != t:
            val.append({i | j: a*b for i, a in val[c].items() for j, b in val[t ^ c].items()})
        elif h[t] < 0:
            val.append({0: 1, t: 1})
        else:
            a = (t-1) & t
            while a:
                b = t ^ a
                if not (a & odd[b] or b & odd[a]):
                    break
                a = (a-1) & t
            assert a
            val.append({0: 1, t: 1, a: -h[a], b: -h[b]})
    return h, val


def eliminate(columns, p):
    a = p.copy()
    for s in range(len(a)-1, 0, -1):
        for j, c in columns[s].items():
            if s != j:
                a[j] -= a[s] * c
    return a


def products(x):
    p = [F(1)]
    for t in x:
        p.extend([a*t for a in p])
    return p


def paths(g, v, s, used=0):
    """Enumerate chordless paths stopping on first contact with the mark."""
    adj = g[v.bit_length()-1]
    if adj & s:
        yield used | v
        return
    for b in bits(adj & ~used):
        if not (g[b.bit_length()-1] & used):
            yield from paths(g, b, s, used | v)


def check(g):
    h, columns = basis(g)
    n = len(g)
    full = (1 << n) - 1
    t = [F(i+1, 2*n*(n+1)) for i in range(n)]
    checked = 0
    for v in bits(full):
        x = t.copy()
        x[v.bit_length()-1] = 0
        y = products(x)
        a = sum(z*k for z, k in zip(y, h))
        b = -sum(z*h[s | v] for s, z in enumerate(y))
        assert 0 < a < b
        slack = 2 - prod(1+t for t in x)**2
        assert slack > 0
        x[v.bit_length()-1] = a/b
        p = products(x)
        coeff = eliminate(columns, p)
        assert coeff[0] == 0
        for s in range(1, full+1):
            assert coeff[s] > 0
            if not s & v:
                total = sum(2**(u.bit_count()-1)*p[u ^ v] for u in paths(g, v, s))
                assert b*coeff[s] >= p[s]*slack*total > 0
                checked += 1
    return checked


def obstruction():
    g, left, _ = example(1)
    h, columns = basis(g)
    u = F(9, 10)
    right = [(d, u) for d in g[3:]]
    ov = Overlap(3, right)
    t = [F(1, 10**6)] * 3
    assert ov.prepare(t) is not None
    # Also test the exact colour boundary of the same one-parameter slice.
    p = products([0] + t[1:] + [u]*5)
    boundary = -sum(a*b for a, b in zip(p, h)) / sum(z*h[i | 1] for i, z in enumerate(p))
    assert t[0] < boundary < 1
    for x in (t[0], boundary):
        t[0] = x
        p = products(t + [u]*5)
        a = eliminate(columns, p)
        assert a[left]/p[left] == 1 + 2*u**2 - 4*u**3 == -F(37, 125)
        assert (a[0] == 0) == (x == boundary)
        assert min(ov.values(ov.ppt, [a*b for a, b in zip(t, ov.scale)])) >= 0
    print("Triangular coordinate / t_left = -37/125 at a strict pass and at the boundary.")


if __name__ == "__main__":
    count = graphs = 0
    for d in product(range(1, 8), repeat=3):
        g = [sum(8 << j for j, b in enumerate(d) if b >> i & 1) for i in range(3)] + list(d)
        if connected(g, 63):
            count += check(g)
            graphs += 1
    for n in range(2, 11):
        count += check([((1 << (i+1)) | ((1 << i) >> 1)) & ((1 << n)-1) for i in range(n)])
        graphs += 1
    print(graphs, "graphs,", count, "exact path lower bounds")
    obstruction()
