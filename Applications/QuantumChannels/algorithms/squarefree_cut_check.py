"""Check the two large rank-three representatives and the twin reduction.

The only argument is the path of the compiled squarefree_blocks.cpp verifier.
"""

from fractions import Fraction
from itertools import product
from subprocess import run
import sys

from squarefree_nauty_check import graph6


def dot_graph(n):
    """All nonzero binary triples on the first side, the first n-7 on the second."""
    edges = [0] * n
    for x in range(1, 8):
        for y in range(1, n-6):
            if (x & y).bit_count() % 2:
                edges[x-1] |= 1 << (y+6)
                edges[y+6] |= 1 << (x-1)
    return tuple(edges)


def sectors(t):
    """Enumerate phase errors in the basis of the parity and the remaining bits."""
    weights = {}
    for e in product((0, 1), repeat=len(t)):
        weight = Fraction(1)
        for bit, value in zip(e, t):
            weight *= (1 + (-1)**bit * value) / 2
        flag = tuple(b ^ e[0] for b in e[1:])
        weights.setdefault(flag, [0, 0])[e[0]] += weight
        for x in product((0, 1), repeat=len(t)):
            phase = sum(b*y for b, y in zip(e, x))
            transformed = e[0]*sum(x) + sum(b*y for b, y in zip(flag, x[1:]))
            assert (phase - transformed) % 2 == 0
    assert sum(map(sum, weights.values())) == 1
    p = q = Fraction(1)
    for value in t:
        p *= 1 + value
        q *= 1 - value
    peak = (p - q) / (p + q)
    a, b = weights[(0,)*(len(t)-1)]
    assert a+b > 0 and (a-b)/(a+b) == peak
    assert all(abs(a-b) <= peak*(a+b) for a, b in weights.values())


def main():
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit("Run with assertions and the path to the C++ verifier.")
    for n in range(1, 5):
        for t in product((Fraction(0), Fraction(1, 4), Fraction(2, 3), Fraction(1)), repeat=n):
            sectors(t)
    run([sys.argv[1]], input=graph6(dot_graph(13))+graph6(dot_graph(14)), check=True)


if __name__ == "__main__":
    main()
