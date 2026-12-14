"""Integer checks of the control subtraction, the cost at a cut and the GHZ example."""

from fractions import Fraction
from itertools import combinations_with_replacement
from math import prod

from incidence_split_check import subsets, tables, times
from odd_parity_check import graph
from outerplanar_check import insert
from reserve_check import walsh
from squarefree import _bits, _tables


def product_series(terms, size):
    result = (1,) + (0,)*(size-1)
    for factor in terms:
        result = times(result, factor)
    return result


def residual(g, mark):
    """Build Q of the larger graph from scratch and remove the active contribution."""
    d = 1 << len(g)
    b, rho = tables(g)
    r = rho(mark)
    q = _tables(insert(g, mark))[2][::-1]
    assert q[d:] == b[::-1]
    active = [(3 if (s & mark).bit_count() % 2 == 0 else 1)*v
              for s, v in enumerate(q[d:])]
    y = [x-z for x, z in zip(q, active)]
    direct = times(b, r)
    assert all(direct[d-1-s] == v for s, v in enumerate(q[:d]))
    return y, r, b


def check(g, k):
    n = len(g)
    d = 1 << n
    m = d >> k
    mark = d-m
    y, r, b = residual(g, mark)
    base = tuple(v & (m-1) for v in g[:-k])
    odd = _tables(g)[0]
    _, ratio = tables(base)
    one = {i: ratio(odd[i]) for i in _bits(mark)}
    merged = ratio(odd[mark])
    total = [0]*d
    for s in subsets(mark):
        if not s:
            continue
        removed = ratio(odd[s])
        coeff = r[s:s+m]
        if s.bit_count() % 2:
            coeff = [x-z for x, z in zip(coeff, removed)]
            assert all(x >= z for x, z in zip(
                coeff, product_series([one[i] for i in _bits(s)], m)))
        else:
            coeff = removed if k % 2 == 0 else coeff
        if k % 2 and s.bit_count() % 2:
            continue
        for t in subsets((d-1) ^ s):
            total[t] += sum(coeff[u]*b[(d-1) ^ s ^ t ^ u] for u in subsets((m-1) & ~t))
    if k % 2 == 0:
        for t in range(m):
            total[mark | t] -= b[m-1-t]
    assert [2*x for x in total] == y

    # Check every crossing graph, counting complementary cuts just once.
    for cut in range(d//2):
        f = tuple(v & (~cut if cut >> i & 1 else cut) for i, v in enumerate(g))
        odd_f, h, _ = _tables(f)
        assert min(walsh([a*v for a, v in zip(y, h)])) >= 0
        if k % 2:
            continue
        _, reduced = tables(tuple(v & (m-1) for v in f[:-k]))
        slack = [x-z for x, z in zip(merged, reduced(odd_f[mark]))]
        for i in _bits(mark):
            delta = [x-z for x, z in zip(one[i], reduced(odd_f[i]))]
            assert min(delta) >= 0
            gain = product_series([delta]+[one[j] for j in _bits(mark ^ i)], m)
            slack = [x+z for x, z in zip(slack, gain)]
        assert min(slack) >= 0
    return d, d*d//2


def example():
    g = graph(3, [(0, 2), (1, 2)])
    y, _, b = residual(g, 3)
    for lam in (0, 1, Fraction(9, 11), Fraction(47, 50)):
        v = [x+(1-lam)*(1 if i in (1, 2, 5, 6) else 3)*b[7-i]
             for i, x in enumerate(y)]
        assert walsh(v[:4]) == [68-36*lam, 48-24*lam, 48-24*lam, 32-24*lam]
        assert walsh(v[4:]) == [16-8*lam, 8, 8, 4-4*lam]
        assert (sum(abs(x) for x in v[4:]) <= 32-24*lam) == (lam <= Fraction(9, 11))
    for a, expected in [(942415226, -1), (942415227, 1)]:
        u = 1-Fraction(a, 10**9)
        x, z, d = 1+u, u/2, 1+3*u
        p = 81*u**4+162*u**3-35*u**2-68*u+4
        assert 2-d*d-x*z > 0
        assert p == 4*((2-d*d-x*z)**2-(d*d-x*x)*(d*d-z*z))
        assert p*expected > 0


def four_cycle():
    """Check a separating functional and two certificates on the unconditioned line."""
    g = graph(4, [(0, 2), (0, 3), (1, 2), (1, 3)])
    odd, h, b = _tables(g)
    signs = [-x if s in (7, 11) else x for s, x in enumerate(h)]
    for s in range(16):
        for t in range(16):
            if s & odd[t] == t & odd[s]:
                assert signs[s]*signs[t] == signs[s ^ t]
    old = _tables(graph(3, [(0, 2), (1, 2)]))[2][::-1]
    active = [x*(1 if (i & 3).bit_count() % 2 else 3) for i, x in enumerate(old)]+old
    assert sum(v*w for v, w in zip(signs, reversed(b))) == 4
    assert sum(v*w for v, w in zip(signs, active)) == 8

    # Coordinates ordered as I, X, Z, Y. Both leaves use a common
    # factor 1/sqrt(5) when nontrivial. Nonzero terms use both or neither.
    vectors = [(1, 0, 2, 1), (1, 0, 2, 1), (5, 3, 0, 4), (1, 0, 1, 0)]
    tilted = []
    for s in range(16):
        axes = [(s >> i & 1)+2*(odd[s] >> i & 1) for i in range(4)]
        value = prod(v[a] for v, a in zip(vectors, axes))
        if value:
            assert bool(axes[0]) == bool(axes[1])
            value *= 1 if axes[0] else 5
        edges = (s & 3).bit_count()*(s & 12).bit_count()
        tilted.append((-1)**(edges+axes.count(3)//2)*value)
    assert tilted == [25, 0, 0, 0, 12, 8, 8, -3]+[0]*8

    def add(weight, *generators):
        terms = {0: weight}
        for i in generators:
            assert all(s & odd[abs(i)] == abs(i) & odd[s] for s in terms)
            terms.update({s ^ abs(i): x if i > 0 else -x for s, x in terms.items()})
        assert weight >= 0
        for s, x in terms.items():
            coeff[s] += x

    for lam in (Fraction(1, 2), Fraction(5, 7)):
        coeff = [0]*16
        a, c = 1-lam, 9-3*lam
        add(a, -3, -12)
        add(a, 3, 13)
        add(a, -7, 11)
        add(c, 1, 2)
        add(4, -1, 2)
        add(4, 1, -2)
        add(3*a, 4, 8)
        add(6*a, 8)
        add(3*a, 9)
        add(3*a, 10)
        if lam == Fraction(1, 2):
            add(6, 4)
            add(3-lam, 5)
            add(3-lam, 6)
        else:
            add(Fraction(18, 7), 4)
            # Multiply the tilted product column by 50/7.
            for s, x in enumerate(tilted):
                coeff[s] += Fraction(2*x, 7)
        assert coeff == [v-lam*w for v, w in zip(reversed(b), active)]


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    example()
    four_cycle()
    cases = entries = spectra = 0
    for n in range(1, 7):
        for k in range(1, n+1):
            for a in range(n-k+1):
                for masks in combinations_with_replacement(range(1 << (n-k-a)), k):
                    for data in range(1 << (a*(n-k-a))):
                        edges = [(i, j) for i in range(a) for j in range(a, n-k)
                                 if data >> (i*(n-k-a)+j-a) & 1]
                        edges += [(i, n-k+j) for j, mask in enumerate(masks)
                                  for i in range(a, n-k) if mask >> (i-a) & 1]
                        e, s = check(graph(n, edges), k)
                        cases += 1
                        entries += e
                        spectra += s
    print(cases, 'cases,', entries, 'coefficients,', spectra, 'cut eigenvalues')
