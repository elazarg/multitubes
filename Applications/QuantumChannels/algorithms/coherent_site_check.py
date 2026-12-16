"""Finite checks of the Fourier slices and the Pauli identities at a coherent site."""

from itertools import combinations, product


def multiply(a, b):
    """Represent i^p X^x Z^z by (p, x, z)."""
    p, x, z = a
    r, y, w = b
    return (p+r+2*(z & y).bit_count()) % 4, x ^ y, z ^ w


def axes(n):
    bit = 1 << n
    p = (0, bit, bit-1)
    ident = (0, 0, 0)
    for mask in range(bit):
        ordinary = clique = ident
        for i in range(n):
            u = 1 << i
            if u & mask:
                ordinary = multiply(ordinary, (0, u, bit))
                # Y_v Y_i times Z on all other neighbours.
                clique = multiply(clique, (2, u | bit, 2*bit-1))
        odd = mask.bit_count() % 2
        assert multiply(p if odd else ident, ordinary) == clique
        assert (odd*(1+mask.bit_count())) % 2 == 0
        assert ((ordinary[1] & bit) == 0 and (ordinary[2] & bit) == odd*bit)
        with_v = multiply(p, ordinary)
        assert with_v[1] & bit and (with_v[2] & bit) == odd*bit


def slices(n):
    freq = set(product((-1, 1), repeat=n))
    for i, j in combinations(range(n), 2):
        classes = {}
        for word in freq:
            rest = tuple(x for k, x in enumerate(word) if k != i and k != j)
            key = (word[i]-word[j], rest)
            classes.setdefault(key, []).append(word)
        assert all(len(group) == 1 for (k, _), group in classes.items() if k)
        freq = {word for group in classes.values() if len(group) > 1 for word in group}
        if not freq:
            break
    assert not freq


if __name__ == '__main__':
    for n in range(1, 13):
        axes(n)
        if n >= 4 and n % 2 == 0:
            slices(n)
    print('8190 Pauli selections and even Fourier slices through degree 12 passed')
