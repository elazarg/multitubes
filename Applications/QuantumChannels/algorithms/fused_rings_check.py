"""Verify the fused-ring expansion against exact sparse polynomials."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod
from random import Random

from domino_dephasing import coefficients as domino_coefficients
from domino_dephasing import product_factors as domino_factors
from fused_rings import Profile, coefficients, fused_edges, product_factors, profile
from graph_ppt import ppt


def subsets(mask):
    """Yield all subsets in descending order."""
    subset = mask
    while subset:
        yield subset
        subset = (subset - 1) & mask
    yield 0


def expansions(page_sizes):
    """Expand each projector product in the stabilizer basis and check compatibility."""
    n = 2 + sum(page_sizes)
    adjacent = [set() for _ in range(n)]
    for u, v in fused_edges(page_sizes):
        adjacent[u].add(v)
        adjacent[v].add(u)
    result = []
    for support in range(1 << n):
        factors = product_factors(page_sizes, support)
        for vertex, neighbors in enumerate(adjacent):
            paulis = set()
            for mask, _ in factors:
                x = bool(mask & (1 << vertex))
                z = sum(bool(mask & (1 << v)) for v in neighbors) % 2
                if x or z:
                    paulis.add((x, z))
            assert len(paulis) <= 1, (page_sizes, support, vertex, paulis)
        terms = {}
        for selection in product((False, True), repeat=len(factors)):
            monomial, sign = 0, 1
            for include, (mask, scalar) in zip(selection, factors):
                if include:
                    monomial ^= mask
                    sign *= scalar
            terms[monomial] = sign
        assert terms[support] == 1 and max(terms) == support
        result.append(terms)
    return result


def invert(terms):
    """Perform triangular inversion with a sparse polynomial at each support."""
    weights = [Counter({support: 1}) for support in range(len(terms))]
    for support in range(len(terms) - 1, 0, -1):
        for mask, sign in terms[support].items():
            if mask != support:
                for monomial, coefficient in weights[support].items():
                    weights[mask][monomial] -= sign * coefficient
    return weights


def correction_formula(page_sizes):
    """Generate coefficients from the closed formula for odd complete-page counts."""
    n = 2 + sum(page_sizes)
    full = (1 << n) - 1
    edges = [(1 << u) | (1 << v) for u, v in fused_edges(page_sizes)]

    def partition_sign(mask):
        return (-1) ** (mask.bit_count() + sum(mask & edge == edge for edge in edges))

    expected = []
    for support in range(full + 1):
        closed = support
        for edge in edges:
            if edge & support:
                closed |= edge
        expected.append(Counter({support | remainder: partition_sign(remainder)
                                 for remainder in subsets(full ^ closed)}))

    pages = []
    start = 2
    for size in page_sizes:
        path = range(start, start + size)
        pages.append((sum(1 << v for v in path), sum(1 << v for v in path[1::2])))
        start += size
    for whole in range(3, full + 1, 4):
        complete = [(page, color) for page, color in pages if page & whole == page]
        if len(complete) % 2 == 0:
            continue
        core = 3 | sum(page for page, _ in complete)
        color = 1 | sum(part for _, part in complete)
        exterior_edges = [edge for edge in edges if edge & core != edge]
        incident_edges = [edge for edge in exterior_edges if edge & core]
        for support in subsets(whole):
            inside = support & core
            complement = whole ^ support
            outside = complement & ~core
            if not inside or (inside & color and inside & (core ^ color)):
                continue
            if any(edge & support and edge & complement for edge in exterior_edges):
                continue
            incident = sum(bool(edge & outside) for edge in incident_edges)
            expected[support][whole] += (
                (-1) ** (inside.bit_count() + incident) * partition_sign(outside)
            )
    return expected


def check_numeric(page_sizes, terms):
    """Compare exact coefficients with reconstruction at heterogeneous PPT points."""
    rng = Random(7183 + page_sizes[0])
    n = 2 + sum(page_sizes)
    edges = fused_edges(page_sizes)
    passed = 0
    for scale in (30, 55):
        for _ in range(25):
            levels = tuple(Fraction(rng.randrange(11), scale) for _ in range(n))
            if not ppt(levels, edges):
                continue
            weights = coefficients(levels, page_sizes)
            assert min(weights) >= 0, (page_sizes, levels, weights.index(min(weights)))
            rebuilt = [Fraction(0)] * (1 << n)
            for weight, expansion in zip(weights, terms):
                for monomial, sign in expansion.items():
                    rebuilt[monomial] += weight * sign
            assert rebuilt == [prod(t for v, t in enumerate(levels) if mask & (1 << v))
                               for mask in range(1 << n)]
            if page_sizes == (2, 2):
                assert weights == domino_coefficients(levels)
            passed += 1
    assert passed > 0
    return passed


def check_profiles():
    """Compare endpoint profiles and their products with bucket PPT."""
    half, third = Fraction(1, 2), Fraction(1, 3)
    zero = Fraction(0)
    one = Fraction(1)
    unit = Profile(one, one, one)
    assert profile(((0, 0),)) == unit
    assert profile(((1, 0),)) == Profile(one, one, one, True, False)
    assert profile(((0, 1),)) == Profile(one, one, one, False, True)
    assert profile(((half, third),)) == Profile(one, one, one, True, True)
    assert profile(((0, half, third, 0),)) == unit
    assert profile(((1, 1),)) is None
    assert profile(((0, 1, 1, 0),)) is None
    assert not unit.accepts(-1, 0)
    assert not unit.accepts(0, 2)
    assert unit.accepts(half, third)
    assert not unit.accepts(half, third + Fraction(1, 10**30))

    asymmetric = profile(((Fraction(1, 8), Fraction(1, 4)),))
    assert asymmetric == Profile(Fraction(29, 19), Fraction(37, 19), Fraction(43, 19))
    flags = profile(((1, 0), (0, 1)))
    assert flags is not None and asymmetric is not None
    assert asymmetric * flags == Profile(asymmetric.left, asymmetric.right,
                                         asymmetric.both, True, True)
    assert asymmetric * unit == unit * asymmetric == asymmetric

    def compare(pages, endpoints):
        page_sizes = tuple(map(len, pages))
        edges = fused_edges(page_sizes)
        interior = tuple(level for page in pages for level in page)
        order = (*range(2, 2 + len(interior)), 0, 1)
        result = profile(pages)
        parts = tuple(profile((page,)) for page in pages)
        if None in parts:
            assert result is None
        else:
            assert prod(parts, start=unit) == result
        for x, y in endpoints:
            accepts = result is not None and result.accepts(x, y)
            assert accepts == ppt((x, y, *interior), edges, order), (pages, x, y, result)

    endpoints = tuple(product((zero, Fraction(1, 8), half, one), repeat=2))
    for pages in (
        ((0, 0),),
        ((1, 0),),
        ((0, 1),),
        ((half, third),),
        ((0, half, third, 0),),
        ((1, 1),),
        ((0, 1, 1, 0),),
        ((1, 0, 0, third), (0, half)),
    ):
        compare(pages, endpoints)

    rng = Random(6211)
    for sizes in ((2,), (2, 4), (2, 2, 2), (2, 4, 6, 2)):
        for _ in range(45):
            values = (zero, Fraction(1, 20), Fraction(1, 10), Fraction(1, 5), third, half, one)
            pages = tuple(tuple(rng.choice(values) for _ in range(size)) for size in sizes)
            compare(pages, ((0, 0), (Fraction(1, 20), Fraction(1, 20)),
                            (rng.choice(values), rng.choice(values))))

    large = ((Fraction(1, 9),) * 240, (Fraction(1, 10),) * 180, (0,) * 200)
    compare(large, ((Fraction(1, 10), Fraction(1, 10)), (half, half)))


def check_thresholds():
    """Bracket uniform thresholds and check strict changes under both graph operations."""
    def bracket(sizes):
        low, high = Fraction(0), Fraction(1)
        for _ in range(45):
            t = (low + high) / 2
            result = profile(tuple((t,) * length for length in sizes))
            if result is not None and result.accepts(t, t):
                low = t
            else:
                high = t
        return low, high

    for r in (1, 2, 3, 6, 12):
        for m in (2, 4, 6):
            sizes = (2,) * (r - 1) + (m,)
            lower, upper = bracket(sizes)
            assert bracket(sizes + (2,))[1] < lower
            assert bracket(sizes[:-1] + (m + 2,))[1] < lower, (r, m, lower)
            if sizes == (2, 2):
                assert Fraction(168117, 10**6) < lower < upper < Fraction(168118, 10**6)


def main():
    """Check compatibility, the sparse coefficient identity and numerical weights."""
    for support in range(64):
        assert sorted(product_factors((2, 2), support)) == sorted(domino_factors(support))
    cases = 0
    for page_sizes in ((2, 2), (2, 4), (2, 6), (4, 4), (2, 2, 2), (2, 2, 4), (2, 2, 2, 2), (4,)):
        terms = expansions(page_sizes)
        for support, (actual, expected) in enumerate(
            zip(invert(terms), correction_formula(page_sizes))
        ):
            assert actual == expected, (page_sizes, support,
                                       dict(actual - expected), dict(expected - actual))
        cases += check_numeric(page_sizes, terms)
    print(f"Verified symbolic weights through ten vertices and {cases} exact PPT samples.")
    check_thresholds()
    check_profiles()
    print("Verified exact page profiles against bucket PPT, including 620 internal vertices.")


if __name__ == "__main__":
    main()
