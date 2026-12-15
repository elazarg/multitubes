"""Exact scalar and Pauli checks for passing the copying conditions across an edge."""

from itertools import product

from incidence_split_check import tables, times
from outerplanar_check import add, insert, scale
from squarefree import _tables


def check_ratios(g, first, second, count):
    """Compute both ratios directly by signed subset sums on the extended graph."""
    _, ratios = tables(g)
    r, s, t = ratios(first), ratios(second), ratios(first ^ second)
    ext = g
    for _ in range(count):
        ext = insert(ext, first)
    ext = insert(ext, second)
    reciprocal, extended = tables(ext)
    size = 1 << len(g)
    extra = 1 << count
    unit = (1,) + (0,)*(size-1)
    zero = (0,)*size
    c = times(tuple(_tables(g)[1]) + (0,)*(len(reciprocal)-size), reciprocal)
    numerator, linear, cost, surplus = [], [], [], []
    pair = add(scale(2, times(r, r)), scale(-1, unit))
    mixed = add(scale(2, times(r, s)), scale(-1, t))
    assert c[3*size:4*size] == pair
    assert c[(extra+1)*size:(extra+2)*size] == mixed
    for subset in range(2*extra):
        k = (subset & (extra-1)).bit_count()
        single = bool(subset & extra)
        numerator.extend(((unit, r), (s, t))[single][k % 2])
        linear.extend((s if single else r if k else unit) if k + single <= 1 else zero)
        if single:
            cost.extend(mixed if k % 2 else zero)
            surplus.extend(add(scale(k-1, times(r, s)), scale(2, t))
                           if k % 2 else add(scale(2, s), scale(k, times(r, t))))
        else:
            cost.extend(unit if k == 0 else r if k % 2 else pair)
            surplus.extend(zero if k == 0 else scale(k, r) if k % 2 else
                           add(scale(2, unit), scale(k-2, times(r, r))))
    ratio = extended(len(c)-size)
    assert times(c, numerator) == ratio
    assert min(surplus) >= 0
    assert add(times(numerator, linear), scale(-1, cost)) == tuple(surplus)
    assert add(times(ratio, linear), scale(-1, times(c, cost))) == times(c, surplus)
    return len(c)


# Two-by-two matrices in row-major order. All entries are Gaussian integers.
I = (1, 0, 0, 1)
X = (0, 1, 1, 0)
Y = (0, -1j, 1j, 0)
Z = (1, 0, 0, -1)


def tensor(a, b):
    return tuple(a[2*i+j]*b[2*k+l] for i, k, j, l in product(range(2), repeat=4))


def multiply(a, b):
    return tuple(sum(a[i*4+k]*b[k*4+j] for k in range(4))
                 for i, j in product(range(4), repeat=2))


def check_leaf():
    # Background parity is Z. Vary an even E and odd D over Pauli bases.
    entries = 0
    for e, d, r, px, py in product((I, Z), (X, Y), range(1, 5), (I, X, Z), (I, Y, Z)):
        pz = add(scale(r, e), scale(-1, px), scale(-1, py))
        te, td = (multiply(tensor(I, Z), tensor(I, a)) for a in (e, d))
        xp = multiply(tensor(Z, Z), tensor(X, d))
        yp = scale(-1j, multiply(tensor(Z, Z), tensor(X, e)))
        assert xp == scale(1j, multiply(tensor(Y, I), td))
        assert yp == multiply(tensor(Y, I), te)
        pzp = add(tensor(I, add(scale(r, e), pz)), scale(r, tensor(X, d)))
        assert add(tensor(I, py), tensor(I, px), pzp) == scale(
            r, add(scale(2, tensor(I, e)), tensor(X, d)))
        for sign in (-1, 1):
            assert add(pzp, scale(sign*r, add(scale(2, tensor(I, d)), tensor(X, e)))) == add(
                tensor(I, add(pz, scale(sign*r, d))),
                scale(r, tensor(add(I, scale(sign, X)), add(e, scale(sign, d)))))
        entries += 5*16
    return entries


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    total = 0
    for pattern in range(16):
        g = (0, 0)
        for j in (pattern % 4, pattern // 4):
            g = insert(g, j)
        for first, second in product(range(4), repeat=2):
            total += check_ratios(g, first, second, 3)
    print(total, "ratio coefficients,", check_leaf(), "Pauli entries")
