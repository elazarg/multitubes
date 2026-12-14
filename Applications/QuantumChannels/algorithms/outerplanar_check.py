"""Exact checks for the marked path reduction away from the distinguished vertex."""

from itertools import product

from incidence_split_check import check_lift, sign, tables, times


def weights(i, j, x, y, p, q):
    """Constant, even and odd rows for the scalar slack divided by two."""
    alpha = i ^ j
    g = (p ^ i) + (q ^ j)
    base = 2*(i+j+x+y) + 4*(i*y+j*x) - (i ^ x) - (j ^ y)
    part = 2*(p+q+x+y) + 4*(p*y+q*x) - (i ^ x) - (j ^ y)
    correction = g*(base-1+alpha)
    even = part - (p ^ x) - (q ^ y) - 2*alpha + correction
    e, h = p ^ i ^ x, q ^ j ^ y
    odd = part + 2*(i+j) + 2*(1+2*j)*e + 2*(1+2*i)*h - alpha + correction
    return base-alpha, even, odd


def check_weights():
    for bits in product(range(2), repeat=6):
        i, j, x, y, _, _ = bits
        base, even, odd = weights(*bits)
        assert base >= 0
        if i == j:
            assert min(even, odd) >= 0
        else:
            assert even >= -2*(-1)**(x+y) and odd >= 2


def add(*args):
    return tuple(map(sum, zip(*args)))


def scale(n, v):
    return tuple(n*t for t in v)


def insert(g, mask):
    bit = 1 << len(g)
    return tuple(t | (bit if mask >> i & 1 else 0) for i, t in enumerate(g)) + (mask,)


def check_operator(target, inv, X, l, m, M, Y, S, r, s, c):
    """Account for the eight local stabilizer selections in the cost bound."""
    # Extract all omitted background masks at once. Use order I,P,U,PU,V,PV,UV,PUV.
    full = times(target, inv)
    q = add(scale(2, times(r, s)), scale(-1, c))
    values = [times(h, inv[:16]) for h in (
        X, times(X, q), times(X, c), times(X, r), times(X, s),
        l, m, times(l, s), times(m, r), M, Y, S)]
    for mask, terms in enumerate(zip(*values)):
        x, xq, xc, xr, xs, a, b, sa, rb, cross, y, total = terms
        first = [2*(xq+sa+rb+total-y), 0, 2*(xs+b), 0, 2*(xr+a), 0, 2*x, 0]
        rotations = [2*(xq+xc+sa+rb), 0, xs, xs, xr, xr, 0, 0]
        last = [xq+2*xc, xq, 0, 0, 0, 0, -x, x]
        reserve = [2*(sa+rb), 0, b, b, a, a, 0, 0]
        sectors = [2*total+y+cross, 2*total-y-cross, 0, 0, 0, 0, 0, 0]
        for j, entry in enumerate(zip(first, rotations, last, reserve, sectors)):
            local = ((j & 1) << 6) | ((j & 6) << 3)
            assert sum(entry) == full[mask | (112 ^ local)]


def check(g, D):
    # g has two right bits and two left bits. Bit 8 is the private
    # contact w on the a side, possibly shared with b.
    A, a, b, v = 8, 16, 32, 64
    _, rho = tables(g)
    _, small = tables(tuple(t & 7 for t in g[:3]))
    inv, large = tables(insert(insert(insert(g, A), D), a | b))
    r, s, c = map(rho, (A, D, A ^ D))
    s0, h = small(D & 7), small(g[3])

    def increment(J, bit, R):
        return add(times(rho(J), rho(R)), scale(2*bit-1, rho(J ^ R)))

    count = 0
    for J, K in product(range(4), repeat=2):
        X = times(rho(J), rho(K))
        X0 = times(small(J), small(K))
        for i, j, t, u in product(range(2), repeat=4):
            alpha = i ^ j
            if alpha and t == u and not D & A:
                continue
            l1, l2 = increment(J, i, A), increment(K, j, A)
            m1, m2 = increment(J, t, D), increment(K, u, D)
            y1 = increment(J, i ^ t, A ^ D)
            y2 = increment(K, j ^ u, A ^ D)

            def combine(c1, c2):
                return add(times(c1, rho(K)), times(c2, rho(J)))

            l, m, Y = combine(l1, l2), combine(m1, m2), combine(y1, y2)
            M = add(times(l1, m2), times(l2, m1))
            S = add(times(s, l), times(r, m), M)
            W = add(Y, times(c, [(1-(-1)**alpha*sign(k & A))*x for k, x in enumerate(X)]))
            slack = add(scale(2, S), scale(-1, times(r, W)))

            # Directly multiply the two quotients on the seven-site graph.
            first = large(J | a*i | b*t)
            second = large(K | a*j | b*u)
            actual = times(first, second)
            predicted = X + l + m + add(S, scale(-1, Y))
            predicted += (0,)*16 + scale(2, l) + scale(2, m) + scale(4, S)
            assert actual == predicted
            check_operator(actual, inv, X, l, m, M, Y, S, r, s, c)

            # Rebuild the slack independently on g-w, summing over
            # a monomial of s0 and an optional monomial of h.
            sums = [0]*16
            for B, C in product(range(8), repeat=2):
                if B & C:
                    continue
                x, y = t ^ ((B & J).bit_count() % 2), u ^ ((B & K).bit_count() % 2)
                p, q = i ^ ((C & J).bit_count() % 2), j ^ ((C & K).bit_count() % 2)
                base, even, odd = weights(i, j, x, y, p, q)
                if C == 0:
                    sums[B] += 2*s0[B]*base
                k = even if sign((C | A) & D) == 1 else odd
                sums[B | C | A] += 4*s0[B]*h[C]*k
            assert times(X0 + (0,)*8, sums) == slack and min(slack) >= 0
            count += 1
    return count


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    check_lift()
    check_weights()
    cases = 0
    for r1, r2 in product(range(4), repeat=2):
        g = insert(insert((0, 0), r1), r2)
        for d in range(4):
            cases += check(g, d << 2)
    print(cases, 'choices,', 128*cases, 'ratio coefficients,', 16*cases, 'slack coefficients')
