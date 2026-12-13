"""Independent checks for signed interactions and the log-convex PPT region."""

from fractions import Fraction
from itertools import combinations, product
from math import prod
from random import Random

from graph_ppt import ppt


def check_coefficients(weights):
    """Calculate coefficients from Z times the derivative of minus log Z."""
    pairs = list(combinations(range(4), 2))
    z = {}
    connected = {}
    for subset in product((0, 1), repeat=4):
        sites = {i for i in range(4) if subset[i]}
        inside = [(a, b, w) for (a, b), w in zip(pairs, weights, strict=True)
                  if a in sites and b in sites]
        z[subset] = (-1) ** len(sites) * prod(w for _, _, w in inside)
        if sites:
            reached = {min(sites)}
            for _ in range(3):
                for a, b, w in inside:
                    if w != 1 and (a in reached or b in reached):
                        reached.update((a, b))
            connected[subset] = reached == sites
    zero = (0,) * 4
    del z[zero]
    coefficients = {zero: Fraction(0)}
    for m in product(range(3), repeat=4):
        if m == zero:
            continue
        i = next(j for j in range(4) if m[j])
        numerator = -m[i] * z.get(m, 0)
        for a, weight in z.items():
            if all(x <= y for x, y in zip(a, m, strict=True)):
                rest = tuple(y - x for x, y in zip(a, m, strict=True))
                numerator -= weight * rest[i] * coefficients[rest]
        value = Fraction(numerator, m[i])
        assert value >= 0 and (value > 0) == connected[tuple(int(j > 0) for j in m)]
        coefficients[m] = value


def main():
    rng = Random(2369)
    for weights in product((-1, 1), repeat=6):
        check_coefficients(weights)
    for _ in range(60):
        check_coefficients([Fraction(rng.randrange(-4, 5), 4) for _ in range(6)])
    print("Verified signs and connected support for 9,920 rational log coefficients.")

    passing = 0
    for _ in range(400):
        edges = [(i, j) for i in range(3) for j in range(3, 7) if rng.randrange(2)]
        a, b = ([Fraction(rng.randrange(8), 12) for _ in range(7)] for _ in range(2))
        if ppt([x*x for x in a], edges) and ppt([x*x for x in b], edges):
            assert ppt([x*y for x, y in zip(a, b, strict=True)], edges)
            passing += 1
    assert passing > 25
    print(f"Verified {passing} rational geometric midpoints.")


if __name__ == "__main__":
    main()
