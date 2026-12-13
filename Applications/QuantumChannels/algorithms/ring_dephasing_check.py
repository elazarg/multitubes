"""Check the even ring criterion against exact spectra and stabilizer expansions."""

from fractions import Fraction
from itertools import product
from math import cos, pi, prod, sqrt
from random import Random

from domino_dephasing import EDGES as DOMINO_EDGES
from graph_ppt import ppt
from ring_dephasing import _domino_capacity, edge_allocation, separable, separable_cactus


def active_edges(mask, n):
    """Count ring edges whose two vertices belong to the mask."""
    shifted = (mask << 1) | (mask >> (n - 1))
    return (mask & shifted).bit_count()


def all_partial_transposes_positive(levels, edges=None):
    """Check every partial transpose eigenvalue in the graph-state basis."""
    n = len(levels)
    full = (1 << n) - 1
    if edges is None:
        edges = [(i, (i + 1) % n) for i in range(n)]
    edge_masks = [(1 << u) | (1 << v) for u, v in edges]
    amplitude = [
        (-1) ** sum(mask & edge == edge for edge in edge_masks) for mask in range(full + 1)
    ]
    # Multiply by the common denominator to work with integer matrix entries.
    weight = [prod(t.numerator if mask & (1 << i) else t.denominator
                   for i, t in enumerate(levels)) for mask in range(full + 1)]
    # Interchanging row and column bits across a cut leaves each partial
    # transpose translation invariant after conjugating by the CZ phases.
    # Its eigenvalues are the Hadamard transform of that matrix's first row.
    passed = True
    for cut in range(full + 1):
        eigenvalues = [
            weight[mask] * amplitude[mask] * amplitude[mask & cut] * amplitude[mask & ~cut]
            for mask in range(full + 1)
        ]
        for bit in range(n):
            half = 1 << bit
            for start in range(0, full + 1, 2 * half):
                for i in range(start, start + half):
                    a, b = eigenvalues[i], eigenvalues[i + half]
                    eigenvalues[i], eigenvalues[i + half] = a + b, a - b
        if min(eigenvalues) < 0:
            passed = False
    return passed


def subsets(mask):
    """Yield all subsets of a bit mask, including the empty subset."""
    subset = mask
    while subset:
        yield subset
        subset = (subset - 1) & mask
    yield 0


def partition_sum(allowed, monomials, n):
    """Compute the alternating partition sum directly on an induced graph."""
    return sum((-1) ** (s.bit_count() + active_edges(s, n)) * monomials[s]
               for s in subsets(allowed))


def neighbors(mask, n):
    """Return the union of the ring neighbors of the mask's vertices."""
    full = (1 << n) - 1
    return ((mask << 1) | (mask >> (n - 1)) | (mask >> 1) | (mask << (n - 1))) & full


def component_unions(mask, n):
    """Generate all unions of whole connected components of the induced ring."""
    choices = [0]
    while mask:
        component = mask & -mask
        while True:
            expanded = component | (neighbors(component, n) & mask)
            if component == expanded:
                break
            component = expanded
        mask ^= component
        choices += [choice | component for choice in choices]
    return choices


def check_expansion(levels):
    """Check positivity and match every coefficient in the separable expansion."""
    n = len(levels)
    full = (1 << n) - 1
    color_a = sum(1 << i for i in range(0, n, 2))
    color_b = full ^ color_a
    monomials = [prod(levels[i] for i in range(n) if s & (1 << i))
                 for s in range(full + 1)]
    full_weight = monomials[full]
    coefficients = [Fraction(0)] * (full + 1)
    weights = [partition_sum(full, monomials, n), full_weight]
    coefficients[0] = weights[0] + full_weight
    coefficients[full] = full_weight
    coefficients[color_a] = coefficients[color_b] = -(-1) ** (n // 2) * full_weight
    for s in range(1, full):
        outside = full ^ (s | neighbors(s, n))
        weight = monomials[s] * partition_sum(outside, monomials, n)
        if s & color_a == s or s & color_b == s:
            weight += (-1) ** s.bit_count() * full_weight
        weights.append(weight)
        for union in component_unions(s, n):
            coefficients[union] += weight
    assert all(weight >= 0 for weight in weights), (levels, weights)
    assert coefficients == monomials, (levels, coefficients, monomials)


def check_case(levels, expected=None):
    """Compare the decision with the full spectra and verify passing expansions."""
    levels = tuple(map(Fraction, levels))
    decision = separable(levels)
    assert decision == separable_cactus(levels, [tuple(range(len(levels)))])
    if expected is not None:
        assert decision == expected, levels
    assert decision == all_partial_transposes_positive(levels), levels
    if decision:
        check_expansion(levels)


def check_cactus_case(levels, blocks, expected=None):
    """Validate the exact decision directly on the glued graph."""
    levels = tuple(map(Fraction, levels))
    edges = []
    for block in blocks:
        if len(block) == 2:
            edges.append(block)
        else:
            edges.extend(zip(block, block[1:] + block[:1]))
    decision = separable_cactus(levels, blocks)
    if expected is not None:
        assert decision == expected, (levels, blocks)
    assert decision == all_partial_transposes_positive(levels, edges), (levels, blocks)


def check_cactus():
    """Exercise stacked capacities, zero separators, and incidence validation."""
    check_cactus_case((), (), True)
    check_cactus_case((1, 1), (), True)
    check_cactus_case((0, 1, 1), ((0, 1), (0, 2)), True)
    check_cactus_case((Fraction(1, 10**30), 1, 1), ((0, 1), (0, 2)), False)
    check_cactus_case((Fraction(1, 4), Fraction(1, 3), Fraction(1, 3)),
                      ((0, 1), (0, 2)), True)
    check_cactus_case((Fraction(1, 4) + Fraction(1, 10**30), Fraction(1, 3), Fraction(1, 3)),
                      ((0, 1), (0, 2)), False)
    check_cactus_case((Fraction(1, 3), Fraction(1, 2), 0, 0, 1),
                      ((0, 1, 2, 3), (2, 4)), True)
    check_cactus_case((0, 1, 1, 0, 0), ((0, 1, 2, 3), (0, 4)), False)
    check_cactus_case([Fraction(1, 10)] * 7, ((0, 1, 2, 3), (3, 4, 5, 6)), True)
    assert separable([Fraction(1, 5)] * 4)
    check_cactus_case([Fraction(1, 5)] * 7, ((0, 1, 2, 3), (3, 4, 5, 6)), False)

    rng = Random(7803)
    for blocks in (
        ((0, 1, 2, 3), (2, 4), (4, 5)),
        ((0, 1, 2, 3), (3, 4, 5, 6)),
        ((0, 1), (1, 2, 3, 4), (2, 6), (6, 5)),
        ((0, 1, 2, 3, 4, 5), (2, 6)),
        ((0, 1), (1, 2), (1, 3), (4, 5)),
    ):
        n = 1 + max(v for block in blocks for v in block)
        for scale in (10, 35):
            for _ in range(8):
                order = rng.sample(range(n), n)
                relabeled = [tuple(order[v] for v in block) for block in blocks]
                rng.shuffle(relabeled)
                levels = tuple(Fraction(rng.randrange(11), scale) for _ in range(n))
                check_cactus_case(levels, relabeled)

    for blocks in (
        ((0, 1), (1, 2), (2, 0)),
        ((0, 1), (1, 0)),
        ((0, 1, 2),),
        ((0, 1, 2, 0),),
        ((0, 1, 2, 4),),
    ):
        try:
            separable_cactus((0, 0, 0, 0), blocks)
        except ValueError:
            continue
        raise AssertionError(("Accepted invalid blocks", blocks))


def check_domino_forest():
    """Compare individual capacities and mixed block forests with bucket PPT."""
    rng = Random(912683)
    for parent in range(6):
        neighbor = next(v if u == parent else u for u, v in DOMINO_EDGES if parent in (u, v))
        just_neighbor = [Fraction(0)] * 6
        just_neighbor[neighbor] = Fraction(1)
        assert _domino_capacity(just_neighbor, parent) == 0
        for scale in (10, 40):
            for _ in range(10):
                levels = [Fraction(rng.randrange(11), scale) for _ in range(6)]
                levels[parent] = Fraction(0)
                capacity = _domino_capacity(levels, parent)
                assert (capacity is not None) == ppt(levels, DOMINO_EDGES)
                if capacity is not None:
                    levels[parent] = capacity
                    assert ppt(levels, DOMINO_EDGES), (levels, parent, capacity)
                    if capacity < 1:
                        levels[parent] += min((1 - capacity) / 2, Fraction(1, 10**30))
                        assert not ppt(levels, DOMINO_EDGES), (levels, parent, capacity)

    for blocks, dominoes in (
        (((0, 6),), ((0, 1, 2, 3, 4, 5),)),
        (((4, 6, 7, 8), (8, 9)), ((0, 1, 2, 3, 4, 5),)),
        ((), ((0, 1, 2, 3, 4, 5), (5, 6, 7, 8, 9, 10))),
    ):
        n = 1 + max(v for block in blocks + dominoes for v in block)
        edges = [(block[u], block[v]) for block in dominoes for u, v in DOMINO_EDGES]
        for block in blocks:
            edges.extend((block,) if len(block) == 2 else zip(block, block[1:] + block[:1]))
        for scale in (10, 30, 50):
            for _ in range(16):
                order = rng.sample(range(n), n)
                relabeled = [tuple(order[v] for v in block) for block in blocks]
                relabeled_dominoes = [tuple(order[v] for v in block) for block in dominoes]
                levels = [Fraction(rng.randrange(11), scale) for _ in range(n)]
                assert separable_cactus(levels, relabeled, relabeled_dominoes) == ppt(
                    levels, [(order[u], order[v]) for u, v in edges]
                ), (levels, relabeled, relabeled_dominoes)

    for blocks, dominoes in (
        ((), ((0, 1, 2, 3, 4),)),
        ((), ((0, 1, 2, 3, 4, 4),)),
        (((0, 1),), ((0, 1, 2, 3, 4, 5),)),
    ):
        try:
            separable_cactus((0,) * 6, blocks, dominoes)
        except ValueError:
            continue
        raise AssertionError(("Accepted invalid blocks", blocks, dominoes))


def check_repetitions():
    """Check a product certificate or exhibit a failing cover for each test input."""
    def check(t):
        shares = edge_allocation(t)
        if shares is None:
            # Trace recurrence for the repeated word, seeded by a direct subset sum.
            n = len(t)
            terms = [prod(x for i, x in enumerate(t) if mask >> i & 1)
                     for mask in range(1 << n)]
            trace = partition_sum((1 << n) - 1, terms, n)
            det = 2**n * prod(t)
            prev, curr = 2, trace
            for copies in range(1, 257):
                if curr < 0:
                    assert not separable(t * copies)
                    return
                prev, curr = curr, trace * curr - det * prev
            raise AssertionError(("No failing cover in test range", t))
        for i, x in enumerate(shares):
            incoming = t[i] / x
            outgoing = shares[i - 1]
            assert 0 < x < 1 and outgoing + incoming + outgoing * incoming <= 1
        assert all(separable(t * k) for k in (1, 2, 3))

    for levels in product((Fraction(1, 10), Fraction(1, 6), Fraction(1, 5),
                           Fraction(1, 4)), repeat=4):
        check(levels)
    # Build a nonuniform double root from two complementary pairs of shares.
    shares = (Fraction(1, 3), Fraction(1, 2), Fraction(1, 4), Fraction(3, 5))
    t = tuple(x * (1 - shares[i - 1]) / (1 + shares[i - 1]) for i, x in enumerate(shares))
    assert edge_allocation(t) == shares
    assert edge_allocation((t[0] + Fraction(1, 10**30), *t[1:])) is None
    assert edge_allocation((t[0] - Fraction(1, 10**30), *t[1:])) is not None
    # A nonnegative trace and discriminant alone do not certify the base ring.
    assert edge_allocation((1,) * 8) is None
    assert separable((Fraction(1, 5),) * 4) and not separable((Fraction(1, 5),) * 8)


def main():
    """Exercise exact thresholds, singular cases, and heterogeneous rings."""
    for n in (4, 6, 8):
        check_case([Fraction(1, 6)] * n, True)
        check_case([Fraction(1, 4)] * n, False)
        check_case([1] * n, False)
    # Compare exact decisions on both sides of the uniform threshold formula.
    for size in (4, 6, 8, 12, 32, 120, 128, 512):
        c = cos(pi / (2 * size))
        threshold = (sqrt(2) * c - sqrt(2 * c * c - 1)) ** 2
        below = Fraction(int(threshold * 10**9), 10**9)
        assert separable([below] * size)
        assert not separable([below + Fraction(1, 10**9)] * size)
    check_case((1, 0, 1, 0), True)
    check_case((1, 0, 1, 1, 0, 0), False)
    check_case((0, Fraction(1, 3), Fraction(1, 2), 0), True)
    check_case((0, Fraction(1, 3), Fraction(1, 2) + Fraction(1, 10**30), 0), False)

    # With the first three coherences fixed, Z is affine in the last.
    first = (Fraction(1, 10),) * 3
    constant, endpoint = [
        partition_sum(15, [prod(levels[i] for i in range(4) if s & (1 << i))
                           for s in range(16)], 4)
        for levels in (first + (0,), first + (1,))
    ]
    boundary = constant / (constant - endpoint)
    check_case(first + (boundary,), True)
    check_case(first + (boundary + Fraction(1, 10**30),), False)

    for levels in product((0, Fraction(1, 8), Fraction(1, 3), 1), repeat=4):
        check_case(levels)
    rng = Random(1926)
    for n in (6, 8):
        for scale in (10, 30):
            for _ in range(15):
                check_case(tuple(Fraction(rng.randrange(11), scale) for _ in range(n)))
    print("Verified all partial transpose signs and passing expansions on 331 even rings.")
    check_repetitions()
    print("Verified edge allocations or failing covers on 256 squares and a double root.")
    check_cactus()
    print("Verified all partial transpose signs on 90 bipartite cacti.")
    check_domino_forest()
    print("Verified 126 domino capacities and 144 mixed block forests against bucket PPT.")


if __name__ == "__main__":
    main()
