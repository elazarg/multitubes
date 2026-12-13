"""Check triangle certificates against Bellman equations and small partial orders."""

from itertools import combinations, permutations, product

from boundary_network import equilibria
from pinned_triangle import certify_minimum, scale_lower_bound


def _replay(counts: tuple[int, ...], scale: int) -> None:
    """Solve all equations at all Boolean requests and verify the prescribed counts."""
    result = certify_minimum(counts)
    assert result.status == "certified" and result.lower_bound == scale, (counts, result)
    assert result.network is not None
    for mask, request in enumerate(product(range(2), repeat=3)):
        observed = [0] * 8
        for a, b, c, *_ in equilibria(result.network, request):
            observed[4 * a + 2 * b + c] += 1
        expected = [scale * count if display & mask == mask else 0
                    for display, count in enumerate(counts)]
        assert observed == expected, (counts, request, observed, expected)


def check_certificates() -> None:
    """Test both orientations and duals, and exercise inconclusive and impossible cases."""
    heterogeneous = (1, 5, 3, 35, 2, 22, 15, 193)
    for order in permutations((4, 2, 1)):
        data = tuple(heterogeneous[sum(bit for bit, flag in zip(order, flags, strict=True)
                                       if flag)] for flags in product(range(2), repeat=3))
        _replay(data, 2)
        _replay(data[::-1], 2)
    for n in range(2, 5):
        for d in (n * n, n * n + 1, n ** 3 + 1):
            scale = (n ** 3 + d - 1) // d
            data = (1, 1, 1, n, 1, n, n, d)
            _replay(data, scale)
            _replay(data[::-1], scale)
    inconclusive = certify_minimum((1, 2, 2, 5, 2, 5, 5, 13))
    assert inconclusive.status == "inconclusive"
    assert inconclusive.lower_bound == 2 and inconclusive.network is None
    impossible = certify_minimum((1, 1, 1, 2, 1, 2, 2, 1))
    assert impossible.status == "infeasible"
    assert impossible.lower_bound is None and impossible.network is None
    print("Replayed all eight requests on 30 triangle certificates.")


def check_orders() -> None:
    """Enumerate upsets of small partial orders and test both triangle inequalities."""
    checked = 0
    for size in range(3, 6):
        pairs = tuple(combinations(range(size), 2))
        for choices in product(range(2), repeat=len(pairs)):
            relation = {pair for pair, chosen in zip(pairs, choices, strict=True) if chosen}
            if any((a, c) not in relation for a, b in relation for src, c in relation if b == src):
                continue
            upsets = tuple(state for state in product(range(2), repeat=size)
                           if all(state[a] <= state[b] for a, b in relation))
            for marks in combinations(range(size), 3):
                if any(pair in relation for pair in combinations(marks, 2)):
                    continue
                counts = [0] * 8
                for state in upsets:
                    a, b, c = (state[vertex] for vertex in marks)
                    counts[4 * a + 2 * b + c] += 1
                assert all(counts)
                f, a3, a2, b23, a1, b13, b12, c = counts
                assert b12 * b13 * b23 <= c * a1 * a2 * a3, counts
                assert a1 * a2 * a3 <= f * b12 * b13 * b23, counts
                assert scale_lower_bound(tuple(counts)) == 1, counts
                checked += 1
    print(f"Verified both triangle inequalities on {checked} marked partial orders.")


if __name__ == "__main__":
    check_certificates()
    check_orders()
