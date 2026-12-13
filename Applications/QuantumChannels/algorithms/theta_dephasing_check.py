"""Verify exact parallel-path profiles and stabilizer expansions."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod
from random import Random

from fused_rings_check import invert, subsets
from graph_ppt import ppt
from theta_dephasing import Profile, coefficients, product_factors, profile, theta_edges


def expansions(sizes):
    """Check local Pauli compatibility and expand each projector product."""
    n = 2 + sum(sizes)
    neighbors = [0] * n
    for u, v in theta_edges(sizes):
        neighbors[u] |= 1 << v
        neighbors[v] |= 1 << u
    expansions = []
    for support in range(1 << n):
        factors = product_factors(sizes, support)
        for vertex, adjacent in enumerate(neighbors):
            paulis = {(bool(mask & (1 << vertex)), (mask & adjacent).bit_count() % 2)
                      for mask, _ in factors}
            paulis.discard((False, 0))
            assert len(paulis) <= 1, (sizes, support, vertex)
        terms = {0: 1}
        for mask, sign in factors:
            terms.update({previous ^ mask: scalar * sign for previous, scalar in terms.items()})
        assert terms[support] == 1 and max(terms) == support
        expansions.append(terms)
    return expansions


def correction_formula(sizes):
    """Construct sparse polynomials from induced sums and even complete-path corrections."""
    full = (1 << (2 + sum(sizes))) - 1
    edges = tuple((1 << u) | (1 << v) for u, v in theta_edges(sizes))

    def sign(subset):
        return (-1) ** (subset.bit_count() + sum(edge & subset == edge for edge in edges))

    weights = []
    for support in range(full + 1):
        closed = support
        for edge in edges:
            if edge & support:
                closed |= edge
        weights.append(Counter({support | extra: sign(extra) for extra in subsets(full ^ closed)}))

    pages = []
    start = 2
    for size in sizes:
        pages.append((((1 << size) - 1) << start,
                      sum(1 << v for v in range(start + 1, start + size, 2))))
        start += size
    for whole in range(3, full + 1, 4):
        complete = [(page, color) for page, color in pages if page & whole == page]
        if not complete or len(complete) % 2:
            continue
        core = 3 | sum(page for page, _ in complete)
        color = (3 if sizes[0] % 2 else 1) | sum(part for _, part in complete)
        exterior = [edge for edge in edges if edge & core != edge]
        incident = [edge for edge in exterior if edge & core]
        for support in subsets(whole):
            inside = support & core
            other = whole ^ support
            outside = other & ~core
            if not inside or (inside & color and inside & (core ^ color)):
                continue
            if any(edge & support and edge & other for edge in exterior):
                continue
            attachments = sum(bool(edge & outside) for edge in incident)
            weights[support][whole] += (-1) ** (inside.bit_count() + attachments) * sign(outside)
    return weights


def compare(pages, endpoints, terms=None):
    """Compare a reusable profile with bucket PPT and verify passing expansions."""
    sizes = tuple(map(len, pages))
    edges = theta_edges(sizes)
    interiors = tuple(t for page in pages for t in page)
    order = (*range(2, 2 + len(interiors)), 0, 1)
    result = profile(pages)
    accepted = 0
    for x, y in endpoints:
        levels = (x, y, *interiors)
        passes = ppt(levels, edges, order)
        assert passes == (result is not None and result.accepts(x, y)), (pages, x, y, result)
        if terms is not None:
            weights = coefficients(levels, sizes)
            assert passes == (min(weights) >= 0), (sizes, levels, weights.index(min(weights)))
            rebuilt = [Fraction(0)] * len(terms)
            for weight, expansion in zip(weights, terms):
                for monomial, sign in expansion.items():
                    rebuilt[monomial] += weight * sign
            assert rebuilt == [prod(t for v, t in enumerate(levels) if mask & (1 << v))
                               for mask in range(len(terms))]
        accepted += int(passes)
    return accepted


def check_singular():
    """Handle positive singular paths, zero interiors, and detached singular runs."""
    one, half, third = Fraction(1), Fraction(1, 2), Fraction(1, 3)
    unit = Profile(one, one, one)
    assert profile(((0,), (0,))) == unit
    assert unit.accepts(1, 1)
    assert profile(((1,), (0,))) == Profile(one, one, one, True, True)
    assert profile(((1, 0), (0, 0))) == Profile(one, one, one, True, False)
    assert profile(((0, 1), (0, 0))) == Profile(one, one, one, False, True)
    assert profile(((half, third), (0, 0))) == Profile(one, one, one, True, True)
    assert profile(((0, half, third, 0), (0, 0))) == unit
    assert profile(((1, 1), (0, 0))) is None
    endpoints = tuple(product((0, third, half, 1), repeat=2))
    for pages in (
        ((0,), (0,)), ((1,), (0,)), ((1, 0), (0, 0)), ((0, 1), (0, 0)),
        ((half, third), (0, 0)), ((0, half, third, 0), (0, 0)), ((1, 1), (0, 0)),
    ):
        compare(pages, endpoints)
    for sizes in ((), (1,), (1, 2), (0, 2)):
        try:
            theta_edges(sizes)
        except ValueError:
            continue
        raise AssertionError(("Accepted invalid sizes", sizes))


def check_reversal():
    """Compare one lengthening to simultaneous lengthening of all twelve paths."""
    for t, changed, expected in ((Fraction(77, 1000), 0, True),
                                 (Fraction(77, 1000), 1, False),
                                 (Fraction(78, 1000), 0, False),
                                 (Fraction(78, 1000), 12, True)):
        sizes = (3,) * changed + (1,) * (12 - changed)
        piece = profile(tuple((t,) * m for m in sizes))
        assert piece and piece.accepts(t, t) == expected
        n = 2 + sum(sizes)
        assert ppt((t,) * n, theta_edges(sizes), (*range(2, n), 0, 1)) == expected


def main():
    """Check the symbolic formulas, heterogeneous states and exact boundary points."""
    check_reversal()
    check_singular()
    rng = Random(914578)
    random_cases = critical = 0
    for sizes in ((1, 1), (1, 1, 1), (1, 1, 1, 1), (1, 3), (1, 3, 3),
                  (2, 2), (2, 2, 2), (2, 2, 4), (2, 4)):
        terms = expansions(sizes)
        for mask, (actual, expected) in enumerate(zip(invert(terms), correction_formula(sizes))):
            assert actual == expected, (sizes, mask, actual - expected, expected - actual)
        for trial in range(20):
            scale = 30 if trial % 2 else 55
            pages = tuple(tuple(Fraction(rng.randrange(11), scale) for _ in range(size))
                          for size in sizes)
            x, y = (Fraction(rng.randrange(11), scale) for _ in range(2))
            compare(pages, ((x, y),), terms)
            random_cases += 1

            result = profile(pages)
            if result is None or not result.accepts(0, y) or result.force_left_zero:
                continue
            slope = result.left - y * result.both
            cap = min(Fraction(1), 1 / result.left)
            if slope > 0:
                cap = min(cap, (1 - y * result.right) / slope)
            if 0 < cap < 1:
                above = cap + min(Fraction(1, 10**30), (1 - cap) / 2)
                assert compare(pages, ((cap, y), (above, y)), terms) == 1
                critical += 1
    assert critical > 100
    print(f"Verified {random_cases} theta cases, {critical} exact boundaries and symbolic weights.")


if __name__ == "__main__":
    main()
