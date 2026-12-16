"""Finite tests for the arbitrary-axis bound on noisy paths."""

from fractions import Fraction as F
from itertools import product


def local_test():
    """Either isolate one conflict or erase a commuting subword."""
    count = erasures = 0
    for k in range(1, 9):
        mask = (1 << k)-1
        parity = [(x >> 1) ^ ((x << 1) & mask) for x in range(mask+1)]
        for x, z in product(range(mask+1), repeat=2):
            if z == parity[x]:
                continue
            count += 1
            while True:
                # If no single conflict exists, search for a subword directly.
                if any(((x & w) ^ (z & y)).bit_count() == 1 for y, w in enumerate(parity)):
                    break
                y = x
                while y:
                    w = parity[y]
                    if not (w & ~z) and (w & x) == (y & z):
                        x ^= y
                        z ^= w
                        assert z != parity[x]
                        erasures += 1
                        break
                    y = (y-1) & x
                else:
                    raise AssertionError("No erasure available")
    return count, erasures


def mismatch(m):
    """Check induced parity failure between every eligible pair of even zeros."""
    words = []
    for letters in product(((1, 0), (1, 1), (0, 1)), repeat=m):
        x = [0]
        for a, b in letters:
            x.extend((a, x[-1] ^ b))
        x.extend((0, 0))
        z = [0]+[u ^ v for u, v in zip(x, x[2:])]+[0]
        assert tuple(zip(x[1:2*m:2], z[1:2*m:2])) == letters
        words.append((letters, x, z))
    count = 0
    for s, a, b in words:
        for t, x, z in words:
            if s == t or s[0] != t[0]:
                continue
            i = next(2*j+1 for j in range(m) if s[j] != t[j])
            mixed_x, mixed_z = x.copy(), z.copy()
            mixed_x[1::2], mixed_z[1::2] = a[1::2], b[1::2]
            for left in range(0, i-1, 2):
                for right in range(i+1, len(x), 2):
                    if not (x[left] or x[right]):
                        assert any(mixed_z[j] != mixed_x[j-1] ^ mixed_x[j+1]
                                   for j in range(left+1, right))
                        count += 1
    return count


def estimates():
    a = F(117, 1000)
    alpha = a/(1+a)
    rate = 2*alpha/(1-a)
    assert rate < F(1, 4) and rate/alpha < 3
    assert 256*F(105, 1000)**3 < (1-a)**8 and alpha < F(105, 1000)
    assert 3*rate**6 < alpha**3
    assert 36*3**16 < 4**16
    q, v = F(11, 10), (1, F(39, 40))
    assert F(9, 8)**4 < q**5
    for prev in range(2):
        row = [0, 0]
        for x, z in ((1, 0), (0, 1), (1, 1)):
            bit = prev ^ z
            row[bit] += q**(x+bit)
        assert row == ([q, q+q*q] if not prev else [1+q, q*q])
        assert row[0]+v[1]*row[1] <= 3*F(9, 8)*v[prev]


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    estimates()
    words, erased = local_test()
    print(words, 'nonstabilizers,', erased, 'erasures,', mismatch(5), 'mixed intervals')
