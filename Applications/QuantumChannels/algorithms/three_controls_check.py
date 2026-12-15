"""Exact finite checks for signed graph spectra with three separate controls."""

from itertools import combinations, product
from pathlib import Path


def induced_signs(adj):
    return [(-1)**(s.bit_count()+sum((a & s).bit_count() for i, a in enumerate(adj)
                                    if s >> i & 1)//2) for s in range(1 << len(adj))]


def columns(adj):
    """Uniform control Pauli orbits, followed by triangles with the rest pinned."""
    size = 1 << len(adj)
    shifts = [(1 << i, a, (1 << i) ^ a) for i, a in enumerate(adj[:3])]
    supports = set()
    for choice in product(*shifts):
        orbit = {0}
        for v in choice:
            orbit |= {s ^ v for s in orbit}
        for x in range(size):
            if x not in orbit:
                supports.add(tuple(sorted(s ^ x for s in orbit)))
    for support in sorted(supports):
        yield [int(x in support) for x in range(size)]
    for triple in combinations(range(len(adj)), 3):
        if all(adj[i] >> j & 1 for i, j in combinations(triple, 2)):
            mask = sum(1 << i for i in triple)
            yield [[0, 1, 3, 4][(x & mask).bit_count()] for x in range(size)]


def check_triangle():
    # For the local vector (1, -a), a = -2 + sqrt(3), compute the
    # amplitudes as pairs representing x + y sqrt(3).
    def mul(p, q):
        x, y = p
        u, v = q
        return x*u + 3*y*v, x*v + y*u

    powers = [(1, 0)]
    for _ in range(3):
        powers.append(mul(powers[-1], (-2, 1)))
    squares = []
    for x in range(8):
        terms = []
        for s in range(8):
            k = s.bit_count()
            sign = (-1)**((s & x).bit_count()+k*(k-1)//2)
            terms.append(tuple(sign*v for v in powers[k]))
        amp = tuple(map(sum, zip(*terms)))
        squares.append(mul(amp, amp))
    assert squares[1] != (0, 0)
    for x, val in enumerate(squares):
        assert val == tuple([0, 1, 3, 4][x.bit_count()]*v for v in squares[1])


def verify(triangle, types, denominator, pairs):
    adj = [6, 5, 3] if triangle else [2, 5, 2]
    for mask in types:
        for i in range(3):
            if mask >> i & 1:
                adj[i] |= 1 << len(adj)
        adj.append(mask)
    table = list(columns(adj))
    n = 1 << len(adj)
    total = [0]*n
    assert denominator > 0 and len(pairs) % 2 == 0
    for index, weight in zip(pairs[::2], pairs[1::2]):
        assert index in range(len(table)) and weight > 0
        total = [a+weight*b for a, b in zip(total, table[index])]
    # Transform the proposed eigenvalues back to signed stabilizer coefficients.
    # Check reciprocal convolution directly, avoiding any search or LP arithmetic.
    h = induced_signs(adj)
    b = [h[n-1-i]*sum((-1)**((x & (n-1-i)).bit_count())*v
                      for x, v in enumerate(total)) for i in range(n)]
    for s in range(n):
        assert sum(b[s ^ i]*h[i] for i in range(n) if i & s == i) == denominator*(s == 0)


if __name__ == '__main__':
    check_triangle()
    lines = Path(__file__).with_name('three_controls_certificate.txt').read_text().splitlines()
    cases = [(tri, types) for tri in (False, True) for size in range(5)
             for types in combinations([3, 5, 6, 7], size)
             if tri or types not in ((), (3,), (6,))]
    assert len(lines) == len(cases) == 29
    for line, (tri, types) in zip(lines, sorted(cases, key=lambda c: (c[0], c[1][::-1]))):
        key, denom, *pairs = map(int, line.split())
        assert key == sum(1 << x for x in types)
        verify(tri, types, denom, pairs)
    print('Triangle amplitudes and 29 signed tables verified by integer convolution.')
