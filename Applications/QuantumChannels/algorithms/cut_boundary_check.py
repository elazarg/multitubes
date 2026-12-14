"""Check the cut construction, diagonal span and strict lift inequality at exact zeros."""

from fractions import Fraction as F
from itertools import product
from math import prod

from cut_ppt import ppt


def spectrum(levels, edges):
    """Entire colour-transposed spectrum with label zero denoting all plus."""
    values = [1]
    for j, level in enumerate(levels):
        adj = sum(1 << i for i, k in edges if k == j)
        values += [level*v*(-1)**(adj & s).bit_count() for s, v in enumerate(values)]
    for i in range(len(levels)):
        step = 1 << i
        for s in range(len(values)):
            if not s & step:
                a, b = values[s], values[s+step]
                values[s], values[s+step] = a+b, a-b
    return values


def connected(n, edges):
    seen = {0}
    while True:
        m = len(seen)
        for i, j in edges:
            if i in seen or j in seen:
                seen.update((i, j))
        if m == len(seen):
            return m == n


def lift(edges, twist):
    return [(2*i+k, 2*j+(k ^ (idx == twist))) for idx, (i, j) in enumerate(edges)
            for k in range(2)]


def verify(levels, edges, eigenvalues):
    # Compress the three occupied edge labels using their actual transposed weights.
    output = [F(0)]*64
    controls = list(enumerate(levels[3:], 3))
    weight = prod(1-t for _, t in controls)
    occupied = []
    for j, t in controls:
        b = (1-t)/(1+t)
        neighbours = sum(1 << i for i, k in edges if k == j)
        occupied.append([(u*neighbours | (v << j),
                          (1+(-1)**u*b+(-1)**v*t-(-1)**(u+v)*b*t)/4)
                         for u, v in [(0, 0), (0, 1), (1, 0)]])
    reached = set()
    for a in range(7):
        p = eigenvalues[56 | a]/(8*weight)
        assert p > 0
        for pairs in product(*occupied):
            label = a
            for shift, w in pairs:
                assert w > 0
                label ^= shift
            reached.add(label)
            output[label] += p*prod(w for _, w in pairs)
    assert reached == set(range(63))
    assert [64*q for q in output] == eigenvalues


def main():
    if not __debug__:
        raise SystemExit("Enable assertions.")
    candidates = list(product(range(3), range(3, 6)))
    inputs = twists = 0
    for mask in range(512):
        edges = [e for k, e in enumerate(candidates) if mask >> k & 1]
        if not connected(6, edges):
            continue
        # Solve the affine all-minus equation for the final coherence.
        prefix = [F(i, 100) for i in range(1, 6)]
        a = spectrum(prefix + [F(0)], edges)[-1]
        b = spectrum(prefix + [F(1)], edges)[-1]
        assert a > 0 > b
        levels = prefix + [a/(a-b)]
        values = spectrum(levels, edges)
        assert min(values[:-1]) > 0 == values[-1]
        assert ppt(levels, edges)
        verify(levels, edges, values)
        inputs += 1
        for i in range(len(edges)):
            cover = lift(edges, i)
            if connected(12, cover):
                assert not ppt([q for q in levels for _ in range(2)], cover)
                twists += 1
    print(f"Verified {inputs} singular inputs, their spans and {twists} connected double covers.")


if __name__ == "__main__":
    main()
