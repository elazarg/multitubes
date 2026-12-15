"""Exact checks of the three free axes and of elimination on a path interval."""

from collections import Counter

from squarefree import _bits, _subsets


# Complex arithmetic here is on Gaussian integers only. The kernel sums at
# five sites have absolute value at most 32 before squaring.
def graph(edges, n=5):
    adjacency = [0]*n
    for i in range(n):
        for j in range(i):
            if edges & 1:
                adjacency[i] |= 1 << j
                adjacency[j] |= 1 << i
            edges >>= 1
    odd = [0]
    normal = [1]
    for mask in range(1, 1 << n):
        bit = mask & -mask
        old = mask ^ bit
        odd.append(odd[old] ^ adjacency[bit.bit_length()-1])
        normal.append(normal[old] if odd[old] & bit else -normal[old])
    return adjacency, odd, normal


def norm(z):
    return z.real*z.real + z.imag*z.imag


def transform(data, phases):
    """Move the three free sites to eigenbases of the specified axes."""
    for i, phase in enumerate(phases):
        bit = 1 << i
        for mask in range(8):
            if not mask & bit:
                x, y = data[mask], phase*data[mask | bit]
                data[mask], data[mask | bit] = x+y, x-y
    return tuple(data)


def check_parity(kernel, counts):
    """Correct the three phases using powers of exp(i*pi/4)."""
    words = [i for i, a in enumerate(kernel) if a]
    assert len({i.bit_count() % 2 for i in words}) <= 1
    assert len({norm(kernel[i]) for i in words}) <= 1
    for parity in range(2):
        if any(not kernel[i] for i in range(8) if i.bit_count() % 2 == parity):
            counts["missing"] += 1
            continue
        a = kernel[parity]
        phases = []
        for i in (3, 5, 6):
            z = kernel[i ^ parity]
            phases.append(next(2*j for j in range(4) if z*1j**j == -a))
        x, y, z = phases
        angles = ((x+y-z)//2, (x+z-y)//2, (y+z-x)//2)
        total = 3*a
        for i in (3, 5, 6):
            angle = sum(v for j, v in enumerate(angles) if i >> j & 1)
            assert angle % 2 == 0
            total += kernel[i ^ parity]*1j**((angle//2) % 4)
        assert total == 0
        counts["full"] += 1


def check_axes():
    counts = Counter()
    for edges in range(1024):
        g, odd, normal = graph(edges)
        # Site 0 is old. Freeze a neighbour whenever one exists.
        freeze = next(_bits(g[0]), 2)
        triple = tuple(_bits(30 ^ freeze))
        for top in (30, 31):
            axes = odd[top] & 30
            if g[0]:
                assert (odd[top ^ 1] ^ axes) & freeze
            phase = 1j if axes & freeze else 1
            rest = [sum(bit for i, bit in enumerate(triple) if m >> i & 1)
                    for m in range(8)]
            local = [1j if axes & bit else 1 for bit in triple]
            # Pick the target eigenbasis on the old site.
            if top & 1:
                w = 1j if odd[top] & 1 else 1
                old = ((1, w), (1, -w))
            else:
                old = ((1, 0), (0, 1))
            for sign in (1, -1):
                for u, v in old:
                    values = [u*normal[m]+v*normal[m | 1] + sign*phase*(
                        u*normal[m | freeze]+v*normal[m | freeze | 1]) for m in rest]
                    check_parity(transform(values, local), counts)
                    counts["axes"] += 1
    return counts


def check_sparsity():
    counts = Counter()
    for edges in range(1 << 15):
        g, odd, _ = graph(edges, 6)
        freeze = next(_bits(g[0]), 2)
        freeze |= next(_bits(62 ^ freeze))
        for top in (62, 63):
            axes = odd[top] & 62
            compatible = [d for d in range(0, 64, 2) if odd[d] == d & axes]
            if any(d not in (0, 62) for d in compatible):
                continue
            rows = [s for s in range(64) if not (odd[s] ^ (s & axes)) & freeze]
            assert len(rows) == 2**4
            counts["sparse"] += 1
    return counts


def check_intervals():
    # Both endpoints of the interval can attach outside. If only one
    # attaches, the opposite end has degree one and hence uses Y.
    counts = Counter()
    for n in range(2, 18):
        full = (1 << n)-1
        interior = full ^ 1 ^ (1 << (n-1))
        for lost in _subsets(full):
            odd = (lost << 1) ^ (lost >> 1)
            if odd & interior:
                continue
            counts["intervals"] += 1
            kept = full ^ lost
            assert not kept & (kept >> 1)
            if not (odd ^ lost) & 1:
                assert not kept
                counts["tails"] += 1
    return counts


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    print(check_axes()+check_sparsity()+check_intervals())
