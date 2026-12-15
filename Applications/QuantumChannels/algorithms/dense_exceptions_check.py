"""Exact checks for exceptional sites on the random background."""

from fractions import Fraction as Q
from itertools import product
from math import isqrt

from dense_parity_check import columns, exp_bounds


def margins():
    """Rational upper bounds for (9)-(11) and the floor estimate."""
    bounds = []
    for j in range(50):
        l, u = Q(j, 50), Q(j+1, 50)
        a = 1+u
        b = 1/a
        s = Q(isqrt(200*j), 100)
        assert s*s <= l
        r_min = 1 + Q(2, 5)*l
        r_max = 1 + u/2
        assert r_min**2 <= 1+l and r_max**2 >= a
        bounds.append((
            ((2-l)*a*a-l)/4,
            a*u/(2*(1+s))*(a-b+(1-l)/(1+s)*(2+u/2)),
            (2-l)*a*a*u/(4*(1+r_min))+(1-l)*a*(1+r_max)/4*((2-l)*a-b),
        ))
    for row, limit in zip(zip(*bounds), (".80", ".78", ".91"), strict=True):
        assert max(row) < Q(limit), max(row)
        print("Interval bound:", max(row))
    d = Q(3, 4)
    a = 1 + d
    b = 1/a
    m = a*a/(4*d*d)
    assert d*(1-b)-d*(a-b)/4 > Q(".1")
    assert d*(a+b)/4 <= Q(5, 8) and d*(2+d/2)/4 <= Q(5, 8)
    assert (m-1)*(5*(m-1)/8+3*(m-1)**2/16-Q(".1")) < Q(".055")
    assert Q("1.3")**2 <= a <= Q("1.4")**2
    cost = m*a*a*d/(4*Q("2.3"))
    assert (d-cost)*d/(a*Q("2.4")) > Q(".061")


def count_patterns():
    """Test the unsigned and signed coefficients of (6) at fixed sizes.

    A random background site's parity on the retained opposite sites is a
    uniform word. Edges to increments affect its sign separately. Enumerate
    those word and sign choices and the edges between background sites.
    """
    from functools import cache

    @cache
    def side(size, bits, target, opposite):
        entries = []
        choices = list(product(range(1 << bits), (-1, 1) if opposite else (1,)))
        for selection in product(choices, repeat=size):
            word = 0
            sign = 1
            for v, factor in selection:
                word ^= v
                sign *= -factor
            entries.append(sign if word == target else 0)
        return sum(map(abs, entries)), sum(entries), len(entries)

    count = 0
    for a, b, k, l in product(range(3), repeat=4):
        x, y = Q(1, 1 << a), Q(1, 1 << b)
        for left, right in product((False, True), repeat=2):
            for t, z in product(range(1 << b if left else 1), range(1 << a if right else 1)):
                m, s, n = side(k, b, t, right)
                mm, ss, nn = side(l, a, z, left)
                interactions = [(-1)**word.bit_count() for word in range(1 << (k*l))]
                weight = Q(m*mm, n*nn)
                signed = Q(s*ss*sum(interactions), n*nn*len(interactions))
                assert weight == (y if k else int(t == 0)) * (x if l else int(z == 0))
                expected = int(t == z == k == l == 0)
                if k and not l and not right:
                    expected += (-1)**k * y
                if l and not k and not left:
                    expected += (-1)**l * x
                assert signed == expected
                count += 1
    print("Parity sums:", count)


def inversion():
    """Check F(J,S) in {0,h(J-S)} on all labelled graphs up to 3 by 3."""
    count = 0
    for a, b in product(range(1, 4), repeat=2):
        for edges in range(1 << (a*b)):
            graph = [0]*(a+b)
            for i, j in product(range(a), range(b)):
                if edges >> (i*b+j) & 1:
                    graph[i] |= 1 << (j+a)
                    graph[j+a] |= 1 << i
            odd, h, _, inv = columns(graph)
            for j, row in enumerate(inv):
                for s, factor in row.items():
                    assert factor in (0, h[j ^ s])
                    assert not factor or not s & odd[j ^ s]
            count += 1
    print("Graphs:", count)


def triangle():
    """Evaluate the doubled triangle support and bound the background."""
    graph = [3 << 5, 3 << 5, 5 << 5, 5 << 5, 6 << 5, 15, 19, 28]
    _, _, _, inv = columns(graph)
    s = 7 << 5
    p = Q(19, 20)
    total = sum(inv[s | j].get(s, 0) * p**j.bit_count() for j in range(32))
    assert total == 1+2*p*p-4*p**3 < Q("-.6")
    assert (1+p)**5 * (exp_bounds(Q("2e-10"))[1]-1) < (1-p)**5
    assert (1+p)**5 * (exp_bounds(Q("2e-6"))[1]-1) < Q(".001")
    assert (1-p)**5 < exp_bounds(Q("1e-6"))[0]-1


if __name__ == "__main__":
    triangle()
    margins()
    count_patterns()
    inversion()
