"""Check the exact domino expansion, including heterogeneous PPT boundaries."""

from fractions import Fraction
from itertools import product
from math import prod
from random import Random

from domino_dephasing import EDGES, FULL, coefficients, product_factors
from graph_ppt import ppt


def partition_sign(support):
    """Give the sign of a support at the all-minus eigenvalue."""
    inside = sum(bool(support & (1 << u) and support & (1 << v)) for u, v in EDGES)
    return (-1) ** (support.bit_count() + inside)


def monomials(levels):
    """List the stabilizer coefficients of the rescaled dephased state."""
    return [prod(t for v, t in enumerate(levels) if mask & (1 << v))
            for mask in range(FULL + 1)]


def partition_sum(levels):
    """Evaluate the all-minus eigenvalue by direct enumeration."""
    return sum(partition_sign(mask) * t for mask, t in enumerate(monomials(levels)))


def check_expansion(levels):
    """Check all stabilizer coefficients and positivity of all weights."""
    weights = coefficients(levels)
    rebuilt = [Fraction(0)] * (FULL + 1)
    for support, weight in enumerate(weights):
        factors = product_factors(support)
        for choices in product((False, True), repeat=len(factors)):
            monomial, sign = 0, 1
            for include, (mask, scalar) in zip(choices, factors):
                if include:
                    monomial ^= mask
                    sign *= scalar
            rebuilt[monomial] += sign * weight
    assert rebuilt == monomials(levels), levels
    assert all(weight >= 0 for weight in weights), (levels, weights)


def check_local_compatibility():
    """Verify each projector product is diagonal in a product Pauli basis."""
    neighbors = [set() for _ in range(6)]
    for u, v in EDGES:
        neighbors[u].add(v)
        neighbors[v].add(u)
    for support in range(FULL + 1):
        factors = product_factors(support)
        assert sum(mask for mask, _ in factors) == support
        for vertex, adjacent in enumerate(neighbors):
            paulis = set()
            for mask, _ in factors:
                x = bool(mask & (1 << vertex))
                z = sum(bool(mask & (1 << v)) for v in adjacent) % 2
                if x or z:
                    paulis.add((x, z))
            assert len(paulis) <= 1, (support, vertex, paulis)


def mask_of(vertices):
    """Read a string of vertex names as a support mask."""
    return sum(1 << "uvabcd".index(vertex) for vertex in vertices)


def check_symbolic_weights():
    """Extract the multiaffine weight polynomials and check their corrections."""
    polynomials = [list(coefficients(tuple((mask >> i) & 1 for i in range(6))))
                   for mask in range(FULL + 1)]
    for vertex in range(6):
        bit = 1 << vertex
        for mask in range(FULL + 1):
            if mask & bit:
                for support in range(FULL + 1):
                    polynomials[mask][support] -= polynomials[mask ^ bit][support]

    expected = {}
    for naming in ("uvabcd", "vubadc", "uvcdab", "vudcba"):
        renaming = str.maketrans("uvabcd", naming)
        for support, monomials in (
            ("u", ("uvab", "uvabd", "uvcd", "uvbcd")),
            ("a", ("uvab", "uvabc", "uvabd")),
            ("uc", ("uvabc",)),
        ):
            expected[mask_of(support.translate(renaming))] = {
                mask_of(term.translate(renaming)): -1 for term in monomials
            }

    corrections = {}
    for support in range(FULL + 1):
        excluded = support
        for u, v in EDGES:
            if support & (1 << u):
                excluded |= 1 << v
            if support & (1 << v):
                excluded |= 1 << u
        difference = {}
        for mask in range(FULL + 1):
            remainder = mask ^ support
            allowed = mask & support == support and not (remainder & excluded)
            base = partition_sign(remainder) if allowed else 0
            delta = polynomials[mask][support] - base
            if delta:
                difference[mask] = delta
        if any(delta < 0 for delta in difference.values()):
            corrections[support] = difference
        if not support:
            assert not difference
    assert corrections == expected, corrections


def main():
    """Check exact expansions in the PPT region and on its boundary."""
    check_local_compatibility()
    check_symbolic_weights()
    uniform = [0] * 7
    for mask in range(FULL + 1):
        uniform[mask.bit_count()] += partition_sign(mask)
    assert uniform == [1, -6, 1, -4, -1, 2, -1]
    assert ppt((Fraction(168117, 10**6),) * 6, EDGES)
    assert not ppt((Fraction(168118, 10**6),) * 6, EDGES)
    rng = Random(36047)
    passing = 0
    for _ in range(400):
        scale = rng.choice((10, 35, 50))
        levels = tuple(Fraction(rng.randrange(11), scale) for _ in range(6))
        if ppt(levels, EDGES):
            check_expansion(levels)
            passing += 1
    for levels in (
        (0, 1, 0, 0, 1, 0),
        (Fraction(1, 2), Fraction(1, 3), 0, 0, 0, 0),
        (Fraction(1, 10),) * 6,
    ):
        assert ppt(levels, EDGES)
        check_expansion(levels)
        passing += 1

    critical = 0
    for vertex in range(6):
        for _ in range(45):
            levels = [Fraction(rng.randrange(1, 15), 50) for _ in range(6)]
            levels[vertex] = 0
            if not ppt(levels, EDGES):
                continue
            baseline = partition_sum(levels)
            levels[vertex] = 1
            endpoint = partition_sum(levels)
            if not baseline > 0 > endpoint:
                continue
            levels[vertex] = baseline / (baseline - endpoint)
            assert partition_sum(levels) == 0 and ppt(levels, EDGES), levels
            check_expansion(levels)
            levels[vertex] += min((1 - levels[vertex]) / 2, Fraction(1, 10**30))
            assert not ppt(levels, EDGES), levels
            critical += 1
    assert passing >= 100 and critical >= 100
    print(f"Verified {passing} PPT samples and {critical} exact heterogeneous boundaries.")


if __name__ == "__main__":
    main()
