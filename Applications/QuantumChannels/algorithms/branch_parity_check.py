"""Check the marked operators on parallel three-edge paths by direct division."""

from itertools import product
from math import prod

from odd_parity_check import coefficients, graph, insert, sign
from squarefree import _tables


def overlaps():
    # Gaussian integers, small enough that all real and imaginary parts are exact.
    values = [p+q*1j for p in range(-2, 3) for q in range(-2, 3)]
    for b, x in product(values, repeat=2):
        def u(r, s):
            # Direct sum on the four internal words for each transpose choice.
            def overlap(y, z):
                return sum((-1)**(i*j)*(s*y)**i*(r*z)**j
                           for i, j in product(range(2), repeat=2))
            return overlap(b, x), overlap(-b.conjugate(), x.conjugate())

        def det(v, w):
            return v[0]*w[1]-v[1]*w[0]

        for s in (-1, 1):
            assert det(u(1, s), u(-1, s)).real == -8*s*b.real*x.real
            assert det(u(1, s), u(-1, -s)).real == 4*s*b.real*(1+x.real**2+x.imag**2)
        assert sum(det(u(r, 1), u(r, -1)) for r in (-1, 1)) == (
            8*b.real*(1-x.real**2-x.imag**2))
    return len(values)**2


def check(k):
    # Order a, b_1,...,b_k, x_1,...,x_k, v.
    a, v = 1, 2 << (2*k)
    n = (2 << k)-1
    edges = [(j, i+k) for i in range(1, k+1) for j in (0, i)]
    h = graph(2*k+1, edges)
    g = insert(h, n)
    odd, _, _ = _tables(g)
    c = coefficients(h, n)
    arms = range(1 << k)
    labels = range(2*v)

    def power(s, row):
        return prod(row[((s >> i) & 1)+2*((s >> (i+k)) & 1)]
                    for i in range(1, k+1))

    for s in labels:
        if s & v:
            value = power(s, (3, 1, 1, 1) if s & a else (9, 3, 1, 1))
        else:
            value = power(s, (14, 0, 2, 0))+power(s, (6, 0, 2, 0)) if not s & a else 0
        assert c[s] == value

    # Compute the transpose signs from crossing edges and the chosen labels.
    forced = {}
    for r in arms:
        if r and not r.bit_count() % 2:
            s = v | a | (r << 1) | (r << (k+1))
            assert [t for t in labels if odd[s] & t == odd[t] & s] == [0, s]
            assert c[s] == 3**(k-r.bit_count())
            forced[s] = 0
    for t in arms:
        cut = n ^ (t << 1) ^ (t << (k+1))
        minus = (2*v-1) ^ (t << 1)
        total = 0
        for s in labels:
            value = sign(s & minus)*sign(odd[s & cut] & s & ~cut)
            total += value*c[s]
            if s in forced:
                forced[s] += value
        assert total == 0
    assert len(forced) == (1 << (k-1))-1 and not any(forced.values())
    assert sum(c[s] for s in forced) == (4**k+2**k)//2-3**k
    return len(c), len(arms), len(forced)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    print(overlaps(), 'Gaussian integer pairs')
    totals = map(sum, zip(*(check(k) for k in range(1, 7))))
    print(*totals, 'coefficients, zero eigenvalues, isolated masks')
