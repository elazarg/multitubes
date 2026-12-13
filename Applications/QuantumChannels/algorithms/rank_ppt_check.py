"""Check rank-decomposition PPT against bucket elimination and complete bipartite graphs."""

from fractions import Fraction
from itertools import product
from math import prod
from random import Random

from graph_ppt import ppt as bucket_ppt
from rank_ppt import ppt


def random_tree(leaves, rng):
    """Build a random ordered binary tree after permuting the leaves."""
    if len(leaves) == 1:
        return leaves[0]
    split = rng.randrange(1, len(leaves))
    return random_tree(leaves[:split], rng), random_tree(leaves[split:], rng)


def compare(levels, edges, tree=None, expected=None):
    """Compare both tree choices with the independent bucket test."""
    reference = bucket_ppt(levels, edges)
    if expected is not None:
        assert reference == expected, (levels, edges)
    assert ppt(levels, edges) == reference, (levels, edges)
    if tree is not None:
        assert ppt(levels, edges, tree) == reference, (levels, edges, tree)


def check_examples():
    """Exercise singular components and a misleading positive final sum."""
    compare((), (), expected=True)
    compare((1,), (), 0, True)
    compare((Fraction(1, 2), Fraction(1, 3)), ((0, 1),), (1, 0), True)
    compare((Fraction(1, 2), Fraction(1, 3), Fraction(1, 10**30)),
            ((0, 1), (1, 2)), ((0, 1), 2), False)
    compare((1, 0, 1, 1), ((0, 1), (1, 2)), ((3, 1), (2, 0)), True)
    compare((1, 1, 1, 0), ((1, 2),), (0, ((1, 3), 2)), False)
    compare((Fraction(1, 2), Fraction(1, 3), Fraction(1, 3), Fraction(1, 2)),
            ((0, 1), (2, 3)), ((0, 2), (1, 3)), True)

    ring = tuple((i, (i + 1) % 8) for i in range(8))
    final = sum((-1) ** (mask.bit_count() + sum(
        bool(mask & (1 << u) and mask & (1 << v)) for u, v in ring
    )) for mask in range(1 << 8))
    assert final > 0
    compare((1,) * 8, ring, (((0, 7), (1, 6)), ((2, 5), (3, 4))), False)

    for invalid in ((0, 0), (0, (1, 2)), (0, 1, 2), (True, 0), 0):
        try:
            ppt((0, 0), (), invalid)
        except ValueError:
            continue
        raise AssertionError(("Accepted an invalid decomposition", invalid))
    try:
        ppt((0, 0, 0), ((0, 1), (0, 2), (1, 2)))
    except ValueError:
        return
    raise AssertionError("Accepted a nonbipartite crossing graph.")


def check_random():
    """Use independent random graphs, decompositions and exact noise levels."""
    rng = Random(913140)
    values = (0, Fraction(1, 15), Fraction(1, 8), Fraction(1, 3), Fraction(1, 2), 1)
    for n in range(2, 13):
        for _ in range(65):
            order = rng.sample(range(n), n)
            split = rng.randrange(1, n)
            edges = [(u, v) for u, v in product(order[:split], order[split:])
                     if rng.randrange(3)]
            levels = tuple(rng.choice(values) for _ in range(n))
            compare(levels, edges, random_tree(rng.sample(range(n), n), rng))


def check_dense():
    """Test low-rank dense graphs via their exact closed-form PPT criterion."""
    rng = Random(16705)
    signs = set()
    for m, n in ((4, 7), (18, 24), (42, 39)):
        edges = tuple(product(range(m), range(m, m + n)))
        for scale in (1, 4, 12):
            levels = tuple(Fraction(rng.randrange(10), scale * (m + n))
                           for _ in range(m + n))
            a = prod((1 + t) / (1 - t) for t in levels[:m]) - 1
            b = prod((1 + t) / (1 - t) for t in levels[m:]) - 1
            expected = a * b <= 2
            signs.add(expected)
            assert ppt(levels, edges) == expected
            assert ppt(levels, edges, random_tree(rng.sample(range(m + n), m + n), rng)) == expected
            if m + n < 15:
                assert bucket_ppt(levels, edges) == expected
    assert signs == {False, True}
    assert ppt((Fraction(1, 2), Fraction(1, 3)), ((0, 1),))


def check_deep():
    """Exercise nonrecursive traversal on a long left-associated decomposition."""
    n = 1100
    tree = 0
    for leaf in range(1, n):
        tree = tree, leaf
    levels = (Fraction(1, 12),) * n
    edges = tuple((i - 1, i) for i in range(1, n))
    assert ppt(levels, edges, tree)


if __name__ == "__main__":
    check_examples()
    check_random()
    check_dense()
    check_deep()
    print("Verified 715 random graphs, dense rank-two cuts and a depth-1099 decomposition.")
