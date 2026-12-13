"""Replay projective three-port synthesis against the original Bellman equations."""

from itertools import product

from boundary_network import Network, equilibria
from three_port_pinned import realize_scaled_pinned

_DISPLAYS = tuple(product(range(2), repeat=3))


def _replay(network: Network, request: tuple[int, ...]) -> tuple[int, ...]:
    """Count solutions by their display at the given request."""
    observed = [0] * 8
    for first, second, third, *_ in equilibria(network, request):
        observed[4 * first + 2 * second + third] += 1
    return tuple(observed)


def check() -> None:
    """Check every small table and replay selected rational rewards at all requests."""
    tested = 0
    for counts in product(range(3), repeat=8):
        feasible = counts[7] > 0 and all(
            counts[x] * counts[y] <= counts[x & y] * counts[x | y]
            for x, y in product(range(8), repeat=2)
        )
        result = realize_scaled_pinned(counts)
        if not feasible:
            assert result is None, counts
            continue
        assert result is not None, counts
        scale, network = result
        assert isinstance(scale, int) and scale >= 1
        assert _replay(network, (0, 0, 0)) == tuple(scale * count for count in counts), counts
        tested += 1

    targets = (
        (3, 2, 2, 2, 2, 2, 2, 2),  # Rational all-off triple reward.
        (2, 2, 2, 2, 2, 2, 2, 3),  # Rational all-on triple reward.
        (0, 0, 0, 0, 2, 4, 1, 3),  # Forced terminal and a proper support with a diamond.
        (0, 0, 2, 0, 0, 0, 1, 3),  # Implications and unequal chain weights.
        (2,) * 8,                  # Independent chain to make the multiplier integral.
    )
    for counts in targets:
        result = realize_scaled_pinned(counts)
        assert result is not None, counts
        scale, network = result
        for mask, request in enumerate(_DISPLAYS):
            expected = tuple(scale * count if display & mask == mask else 0
                             for display, count in enumerate(counts))
            assert _replay(network, request) == expected, (counts, request)
    assert realize_scaled_pinned((1,)) is None
    assert realize_scaled_pinned((-1,) + (1,) * 7) is None
    for count in range(1, 18):
        counts = (0,) * 7 + (count,)
        result = realize_scaled_pinned(counts)
        assert result is not None
        scale, network = result
        assert scale == 1 and _replay(network, (0, 0, 0)) == counts
    print(f"Replayed {tested} feasible small tables and all requests on {len(targets)} targets.")


def check_bit_size() -> None:
    """Build large coprime rewards and a global factor using only linearly many bits."""
    low = (1 << 1024) + 23
    high = 2 * low + 1
    for counts in ((high,) + (low,) * 7, (low,) * 7 + (high,), (low,) * 8):
        result = realize_scaled_pinned(counts)
        assert result is not None
        scale, network = result
        assert scale == 1
        assert set(network.sizes) == {2}
        assert len(network.sizes) <= 4 * high.bit_length() + 4
        assert len(network.edges) <= 4 * len(network.sizes)
    print("Constructed Boolean networks for 1,026-bit counts within the linear size bounds.")


if __name__ == "__main__":
    check()
    check_bit_size()
