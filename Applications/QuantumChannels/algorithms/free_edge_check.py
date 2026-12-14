"""Direct checks of both free endpoints and descent between compatible flips."""

from fractions import Fraction as Q
from itertools import product
from math import prod

from colour_overlap import bits
from first_path_check import basis, eliminate, products
from squarefree import _tables, _subsets
from squarefree_check import connected, blocks


def walks(g, start, goal, allowed):
    """Inclusion-minimal connecting sets, obtained by deleting vertices."""
    def reaches(s):
        reached = start
        while True:
            last = reached
            for b in bits(last):
                reached |= g[b.bit_length()-1] & (s | goal)
            if reached & goal:
                return True
            if reached == last:
                return False

    for s in [0, *_subsets(allowed)]:
        if reaches(s) and all(not reaches(s ^ b) for b in bits(s)):
            yield s


def coefficients(g):
    h, cols = basis(g)
    full = len(h)-1
    n = len(g)
    t = [Q(i+1, 2*n*n) for i in range(n)]
    b = products(t)
    tests = edges = 0
    for i, row in enumerate(g):
        a = 1 << i
        for f in bits(row & (a-1)):
            e = a | f
            u = full ^ e
            total = prod(1+t[j] for j in range(n) if (1 << j) & u)
            assert total**2 < 2
            subsets = [0, *_subsets(u)]
            z = sum(b[j]*h[j] for j in subsets)
            z1 = {d: -sum(b[j]*h[d | j] for j in subsets) for d in (a, f, e)}
            # Raw endpoint coefficients. Saturate the permitted joint bias.
            p = {0: Q(1), a: total-1, f: total-1, e: Q(1)}
            scale = z/sum(p[d]*z1[d] for d in z1)
            p.update({d: p[d]*scale for d in z1})
            c = eliminate(cols, [b[s & u]*p[s & e] for s in range(full+1)])
            assert c[0] == 0 and min(c) >= 0
            for s in _subsets(full):
                if s & e:
                    part = s & e
                    other = total-1
                    cost = p[part] if part == e else max(p[part], p[e])
                    assert c[s] >= b[s & u]*(p[part]-cost*other)
                    tests += 1
            for d, value in z1.items():
                w = [Q(0)]*(full+1)
                for j in subsets:
                    w[j] = b[j]*value
                    w[j | d] = b[j]*z
                c = eliminate(cols, w)
                for s in _subsets(u):
                    leading = sum(2**j.bit_count()*b[j] for j in walks(g, d, s, u ^ s))
                    assert c[s] >= b[s]*(2-total**2)*leading
                    if d == e:
                        assert c[s] > 0
                    tests += 1
            edges += 1
    return edges, tests


def descent(g):
    odd, h, _ = _tables(g)
    single = double = total = 0
    for s in range(1, len(h)):
        if h[s] < 0:
            continue
        parts = [x for x in _subsets(s)
                 if x != s and not ((odd[x] & (s ^ x)) | (odd[s ^ x] & x))]
        for i in bits(s):
            for f in bits(s & g[i.bit_length()-1]):
                total += 1
                xs = [x for x in parts if i & x]
                if any(f & x for x in xs):
                    single += 1
                    continue
                assert xs
                for x in xs:
                    # Solve by exhaustive comparison with every proper mask.
                    assert any(t != s and t & i and t & f and x & odd[t] == t & odd[x]
                               for t in _subsets(s))
                double += 1
    return total, single, double


if __name__ == "__main__":
    graphs = []
    for rows in product(range(1, 8), repeat=3):
        g = [sum(8 << j for j, b in enumerate(rows) if b >> i & 1)
             for i in range(3)] + list(rows)
        if connected(g, 63):
            graphs.append(g)
    print(len(graphs), "graphs, edges and inequalities",
          *map(sum, zip(*(coefficients(g) for g in graphs))))
    print("Descents, direct, via one intermediate mask",
          *map(sum, zip(*(descent(g) for n in range(4, 10) for g in blocks(n)))))
