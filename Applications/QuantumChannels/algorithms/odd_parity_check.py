"""Integer checks of signed quotient domination and the four-contact obstruction."""

from fractions import Fraction
from functools import cache
from itertools import combinations

from incidence_split_check import sign, subsets, tables, times
from outerplanar_check import insert
from squarefree import _tables


def graph(n, edges):
    g = [0]*n
    for i, j in edges:
        g[i] |= 1 << j
        g[j] |= 1 << i
    return tuple(g)


@cache
def signed(g):
    h = _tables(g)[1]
    return tuple(tuple(x*sign(s & t) for s, x in enumerate(h)) for t in range(len(h)))


@cache
def inverse(g):
    return _tables(g)[2]


def comparisons(n):
    count = 0
    for k in range(1, n+1):
        # First n-k vertices form the background. Last k are independent.
        mark = (1 << n) - (1 << (n-k))
        edges = [(i, j) for i, j in combinations(range(n), 2) if i < n-k]
        graphs = [graph(n, (edge for i, edge in enumerate(edges) if mask >> i & 1))
                  for mask in range(1 << len(edges))]
        for mask, g in enumerate(graphs):
            inv = inverse(g)
            R = times(signed(g)[mark], inv)
            for sub in subsets(mask):
                f = graphs[sub]
                for h in signed(f):
                    # Direct numerator Z_F(sigma), common denominator Z_G.
                    q = times(h, inv)
                    q0 = [v if not s & mark else 0 for s, v in enumerate(q)]
                    upper = times(R, q0)
                    assert all(0 <= x <= y for x, y in zip(q, upper))
                    count += len(q)
    return count


def coefficients(g, mark):
    """Return the two halves of the full coefficient with the new site last."""
    full = (1 << len(g))-1
    inv, ratio = tables(g)
    diag = times(ratio(mark), [v if not s & mark else 0 for s, v in enumerate(inv)])
    return [0 if s & mark else diag[full ^ s] for s in range(full+1)] + inv[::-1]


def tilted(odd, signs, target, witness):
    """Verify one non-Pauli product orbit and the remaining signed Pauli columns."""
    # Nonzero entry (sign, squared Bloch component), with axes I, X, Z, Y.
    one = (1, Fraction(1))
    zero = (1, Fraction(0))
    b = (one, (1, Fraction(1, 3)), (1, Fraction(2, 3)), zero)
    x = (one, (1, Fraction(1, 2)), zero, (1, Fraction(1, 2)))
    axes = ((one, zero, zero, (-1, Fraction(1))), b, b, x, x,
            (one, (-1, Fraction(3, 4)), zero, (-1, Fraction(1, 4))))
    assert all(sum(v for _, v in row[1:]) == 1 for row in axes)

    column = []
    for s in range(64):
        phase = signs[s]*(-1)**(s.bit_count()+(s & odd[s]).bit_count()//2)
        square = Fraction(144)
        for i, row in enumerate(axes):
            direction, factor = row[(s >> i & 1)+2*(odd[s] >> i & 1)]
            phase *= direction
            square *= factor
        root = next(t for t in range(13) if t*t == square)
        column.append(phase*root)
    assert sum(x*w for x, w in zip(column, witness)) == -2

    # Signed generator masks. Each row in paired also contributes its reflection.
    fixed = [(15, (24, -40)), (12, (56,)), (1, (62,)), (35, (8, 16, 32)),
             (9, (38,)), (9, (33,)), (1, (39,))]
    paired = [(1, (42,)), (3, (3, 41)), (1, (3, 45)), (3, (-5, -48)),
              (1, (-5, -50)), (2, (46,)), (1, (8, 52)), (23, (8, -16, 32)),
              (4, (8, 36)), (23, (34,)), (2, (13, -48)), (2, (13, 52)), (3, (35,))]

    def swap(i):
        s = abs(i)
        return (-1 if i < 0 else 1)*((s & 33) | ((s & 10) << 1) | ((s & 20) >> 1))

    total = column.copy()
    for weight, group in fixed+paired+[(w, tuple(map(swap, row))) for w, row in paired]:
        assert weight > 0
        values = {0: 1}
        for entry in group:
            t = abs(entry)
            assert t not in values
            assert all(s & odd[t] == t & odd[s] for s in values)
            values.update({s ^ t: v if entry > 0 else -v for s, v in values.items()})
        assert sum(witness[s]*v for s, v in values.items()) == 0
        for s, v in values.items():
            total[s] += weight*v
    assert total == target


def obstruction():
    # Order a,b,c,x,y,f. The first five sites induce the path b-x-a-y-c.
    h = graph(5, [(1, 3), (0, 3), (0, 4), (2, 4)])
    g = insert(h, 7)
    odd = _tables(g)[0]
    d = coefficients(h, 7)
    values = []
    for s in range(64):
        a, b, c, x, y, f = (s >> i & 1 for i in range(6))
        values.append((-1)**(b+x+y+f+b*x+a*y+c*y+b*f+a*b*c*x*y))
    compatible = 0
    for s in range(64):
        for t in range(64):
            if s & odd[t] == t & odd[s]:
                assert values[s]*values[t] == values[s ^ t]
                compatible += 1
    assert sum(x*y for x, y in zip(values[:32], d[:32])) == 160
    assert sum(x*y for x, y in zip(values[32:], d[32:])) == -162
    assert [d[s] for s in (0, 8, 16, 24, 31, 63)] == [232, 40, 40, 8, 0, 1]

    tilted(odd, _tables(g)[1], d, values)

    # Pull back the witness to the seven-site graph. Add a new leaf
    # as bit 5 before the new centre at bit 6. In the Y group the
    # centre bit equals the parity of the four neighbouring bits.
    h7 = h + (0,)
    d7 = coefficients(h7, 39)
    y = [(v//2 if not s & 64 else v if sign(s & 39) == -1 else 0)
         for s, v in enumerate(d7)]
    assert all(v % 2 == 0 for v in d7[:64])
    # The old centre selection equals the leaf bit xor parity on abc.
    def pull(s):
        return (s & 31) | (((s >> 5 & 1) ^ ((s & 7).bit_count() % 2)) << 5)

    assert all(y[s] == d[pull(s)] for s in range(128)
               if sign(s & 103) == 1)
    # The conditional rotation and the seven-site graph must have
    # identical local commutation constraints on the Y-compatible subgroup.
    odd7 = _tables(insert(h7, 39))[0]
    allowed = [s for s in range(128) if sign(s & 103) == 1]
    assert set(map(pull, allowed)) == set(range(64))
    for s in allowed:
        for t in allowed:
            assert (s & odd7[t] == t & odd7[s]) == (
                pull(s) & odd[pull(t)] == pull(t) & odd[pull(s)])
    assert sum(v*values[pull(s)] for s, v in enumerate(y)) == -2
    return compatible


def closing_edge():
    # The weak-phase example at full CZ angle.
    path = [(0, 1), (1, 2), (2, 3)]
    t = [Fraction(1, n) for n in (3, 4, 6, 3)]
    z = [Fraction(1)]
    for x in t:
        z += [x*y for y in z]
    values = []
    for edges in (path, path+[(0, 3)]):
        h = signed(graph(4, edges))
        values.append(min(sum(x*y for x, y in zip(row, z)) for row in h))
    assert values == [0, -2*t[0]*t[3]*(1+t[1]+t[2]-t[1]*t[2])]


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    closing_edge()
    print(obstruction(), 'compatible ordered pairs', flush=True)
    print(sum(comparisons(n) for n in range(1, 5)), 'coefficients')
