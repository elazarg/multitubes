"""Compare exact boundary profiles with bucket elimination before and after gluing."""

from fractions import Fraction
from itertools import combinations, product
from random import Random

from graph_ppt import ppt
from ppt_boundary import profile, profile_by_elimination


def compare(terminals, interiors, edges, options):
    """Test a whole list of terminal assignments against the original graph."""
    boundary = profile(terminals, interiors, edges)
    reverse = tuple(reversed(range(terminals, terminals + len(interiors))))
    assert profile_by_elimination(terminals, interiors, edges) == boundary
    assert profile_by_elimination(terminals, interiors, edges, reverse) == boundary
    for endpoint in options:
        expected = ppt((*endpoint, *interiors), edges)
        assert (boundary is not None and boundary.accepts(endpoint)) == expected, (
            terminals, interiors, edges, endpoint, boundary
        )
    return boundary


def check_examples():
    """Exercise singular, detached, and completely dephased interiors."""
    zero, one = Fraction(0), Fraction(1)
    half, third = Fraction(1, 2), Fraction(1, 3)
    opts = tuple(product((zero, third, half, one), repeat=2))
    empty = compare(0, (), (), ((),))
    assert empty is not None and empty.accepts(())
    terminal_edge = compare(2, (), ((1, 0),), opts)
    assert terminal_edge is not None and terminal_edge.accepts((third, half))
    assert not terminal_edge.accepts((third, half + Fraction(1, 10**30)))

    parity = compare(2, (half,), ((0, 2), (1, 2)), opts)
    assert parity is not None and parity.ratios == (1, 3, 3, 1)
    forced = compare(2, (half, third, zero), ((0, 2), (2, 3), (1, 4), (3, 4)), opts)
    assert forced is not None and forced.forced_zero == 1
    assert forced.ratios == (1,) * 4
    detached = compare(2, (half, third, zero), ((1, 0), (2, 3), (3, 4)), opts)
    assert detached == terminal_edge
    assert compare(2, (1, 1, 0), ((2, 3), (0, 4)), opts) is None

    # Marked neighbors of singular components force different terminal zeros.
    left = profile(2, (1, half), ((0, 2), (1, 3)))
    right = profile(2, (1,), ((1, 2),))
    assert left is not None and right is not None
    combined = left * right
    assert combined.forced_zero == 3 and combined.ratios == (1,) * 4
    assert combined == profile(2, (1, half, 1), ((0, 2), (1, 3), (1, 4)))
    assert combined.accepts((0, 0)) and not combined.accepts((0, third))
    try:
        terminal_edge * parity
    except ValueError:
        return
    raise AssertionError("Accepted mismatched terminal graphs.")


def check_distinction():
    """Detect a difference visible only if all terminals have nonzero coherence."""
    square = profile(2, (Fraction(1, 5),) * 2, ((0, 1), (0, 2), (2, 3), (1, 3)))
    leaves = profile(2, (Fraction(3, 10),) * 2, ((0, 1), (0, 2), (1, 3)))
    assert square and leaves
    assert square.ratios == (1, Fraction(13, 7), Fraction(13, 7), Fraction(17, 7))
    assert leaves.ratios == (*square.ratios[:3], Fraction(169, 49))
    settings = (Fraction(23, 100),) * 2
    assert square.accepts(settings) and not leaves.accepts(settings)
    probe = square.distinguish(leaves)
    assert probe and square.accepts(probe) != leaves.accepts(probe)
    forced = profile(2, (1,), ((0, 1), (0, 2)))
    assert forced
    probe = leaves.distinguish(forced)
    assert probe and leaves.accepts(probe) and not forced.accepts(probe)
    for k in range(1, 6):
        masks = range(1, 1 << k)
        edges = [(j, k + s - 1) for s in masks for j in range(k) if s & (1 << j)]
        a = [Fraction(3, 5)] * len(masks)
        b = [Fraction(1, 3) if s.bit_count() % 2 else Fraction(7, 9) for s in masks]
        first = profile(k, a, edges)
        second = profile(k, b, edges)
        assert first and second
        assert first.ratios[:-1] == second.ratios[:-1]
        assert first.ratios[-1] != second.ratios[-1]
        probe = first.distinguish(second)
        assert probe and all(probe) and first.distinguish(first) is None
        order = (*range(k, k + len(masks)), *range(k))
        assert ppt((*probe, *a), edges, order) != ppt((*probe, *b), edges, order)


def check_random():
    """Compare composed profiles with direct construction and the bucket oracle."""
    rng = Random(76803)
    queries = 0
    for _ in range(350):
        terminal_count = rng.randrange(5)
        a_count, b_count = rng.randrange(6), rng.randrange(6)
        n = terminal_count + a_count + b_count
        cut = [rng.randrange(2) for _ in range(n)]
        terminal_edges, a_edges, b_edges = [], [], []
        for u, v in combinations(range(n), 2):
            if cut[u] == cut[v] or rng.randrange(3):
                continue
            if v < terminal_count:
                terminal_edges.append((u, v))
            elif v < terminal_count + a_count:
                a_edges.append((u, v))
            elif u < terminal_count or u >= terminal_count + a_count:
                b_edges.append((u, v))
        values = (0, Fraction(1, 10), Fraction(1, 5), Fraction(1, 3), Fraction(1, 2), 1)
        a_levels = tuple(rng.choice(values) for _ in range(a_count))
        b_levels = tuple(rng.choice(values) for _ in range(b_count))
        left = profile(terminal_count, a_levels, terminal_edges + a_edges)
        right = profile(
            terminal_count, b_levels,
            [(v, u) for u, v in terminal_edges] + [
                (u - a_count if u >= terminal_count else u, v - a_count) for u, v in b_edges
            ],
        )
        merged = terminal_edges + a_edges + b_edges
        options = [tuple(rng.choice(values) for _ in range(terminal_count)) for _ in range(10)]
        direct = compare(terminal_count, a_levels + b_levels, merged, options)
        order = rng.sample(range(terminal_count, n), a_count + b_count)
        assert profile_by_elimination(terminal_count, a_levels + b_levels, merged, order) == direct
        combined = None if left is None or right is None else left * right
        if left is not None and right is not None:
            probe = left.distinguish(right)
            if probe is None:
                assert left == right
            else:
                assert left.accepts(probe) != right.accepts(probe)
        assert combined == direct, (combined, direct, merged)
        queries += len(options)
    print(f"Verified 350 profile compositions and {queries} exact PPT decisions.")


def check_low_width():
    """Test a large interior with small buckets and an invalid input with many terminals."""
    terminals, size = 3, 300
    first, last = terminals, terminals + size - 1
    edges = [(v, v + 1) for v in range(first, last)]
    edges += [(0, first), (1, last), (2, first + size // 2)]
    interior = [Fraction(1, 9)] * size
    interior[size // 3] = Fraction(0)
    forward = tuple(range(first, last + 1))
    result = profile_by_elimination(terminals, interior, edges, forward)
    assert result is not None
    assert profile_by_elimination(terminals, interior, edges, forward[::-1]) == result
    for endpoint in product((0, Fraction(1, 10), Fraction(1, 2), 1), repeat=terminals):
        assert result.accepts(endpoint) == ppt((*endpoint, *interior), edges, (*forward, 0, 1, 2))
    interior[size // 2] = Fraction(1)
    assert profile_by_elimination(terminals, interior, edges, forward) is None
    assert profile_by_elimination(terminals, interior, edges, forward[::-1]) is None

    try:
        profile_by_elimination(75, (), ((0, 0),))
    except ValueError:
        return
    raise AssertionError("Accepted an invalid crossing graph.")


if __name__ == "__main__":
    check_examples()
    check_distinction()
    check_random()
    check_low_width()
    print("Verified interior elimination against exhaustive profiles and a 300-vertex path.")
