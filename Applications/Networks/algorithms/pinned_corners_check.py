"""Check minimum pinned scales by replay and exhaustive small marked orders."""

from collections import Counter
from itertools import combinations, product
from math import gcd

from boundary_network import Network, equilibria
from pinned_corners import minimum_corner_scale, realize_corner_minimum
from two_port_pinned import _Builder


def _pinned(network: Network, n: int) -> tuple[int, ...]:
    """All vertices in the constructed witnesses carry identity loops."""
    counts = Counter(x[:n] for x in equilibria(network))
    return tuple(counts[z] for z in product(range(2), repeat=n))


def _replay(counts: tuple[int, ...], scale: int) -> None:
    result = realize_corner_minimum(counts)
    assert result is not None and result[0] == scale == minimum_corner_scale(counts), counts
    assert _pinned(result[1], len(counts).bit_length() - 1) == tuple(scale * x for x in counts)


def check_examples() -> None:
    for n, j in product(range(1, 6), range(1, 5)):
        counts = tuple(j * n ** max(0, x.bit_count() - 1) for x in range(8))
        for target in (counts, counts[::-1]):
            _replay(target, n // gcd(n, j))
    # The numeric test never materializes the chains of a witness.
    large = (1 << 2048) + 1
    assert minimum_corner_scale(tuple(large ** max(0, x.bit_count() - 1)
                                      for x in range(8))) == large
    # Two separated exceptional corners. The primitive vectors are (1,2) and (1,3)
    # in opposite orientations, so the divisor 6 comes from the two ends together.
    counts = tuple((2 ** x.bit_count() * 3 ** (4 - x.bit_count()) + 5) // 6 for x in range(16))
    _replay(counts, 6)
    # An interacting pair in nonconsecutive positions and two singleton blocks.
    counts = tuple((1, 1, 2, 4)[2 * (x >> 3) + (x & 1)] * 2 ** ((x & 6).bit_count())
                   + (x == 0) for x in range(16))
    _replay(counts, 1)
    assert realize_corner_minimum((1,) + (2,) * 7) is None
    assert realize_corner_minimum(tuple((2, 2, 2, 1)[x & 3] for x in range(16))) is None

    # For three ports two corners are too many. A hidden bit gives 1 + 2^|S|.
    graph = _Builder()
    for _ in range(4):
        graph.chain(2)
    for port in range(3):
        h = graph.chain(2)
        graph.wire(h, port)
        graph.wire(h, 3)
    table = _pinned(graph.network(), 3)
    assert table == (2, 3, 3, 5, 3, 5, 5, 9)
    try:
        realize_corner_minimum(table)
    except ValueError:
        pass
    else:
        raise AssertionError("An unsupported two-corner table was classified.")


def check_orders() -> None:
    """Every six-point poset has a natural labelling. Try every antichain of marks."""
    pairs = tuple(combinations(range(6), 2))
    seen = set()
    tested = 0
    for relation in range(1 << len(pairs)):
        above = [0] * 6
        for k, (i, j) in enumerate(pairs):
            if relation >> k & 1:
                above[i] |= 1 << j
        if any(above[i] >> j & 1 and above[j] & ~above[i] for i, j in pairs):
            continue
        upsets = [x for x in range(64) if all(not (x >> i & 1) or not (u & ~x)
                                               for i, u in enumerate(above))]
        for n in (3, 4):
            for marks in combinations(range(6), n):
                if any(above[i] >> j & 1 for i, j in combinations(marks, 2)):
                    continue
                table = [0] * (1 << n)
                for x in upsets:
                    table[sum(((x >> i) & 1) << k for k, i in enumerate(marks))] += 1
                seen.add(tuple(table))
                tested += 1
    covered = 0
    for counts in seen:
        try:
            _replay(counts, 1)
            covered += 1
        except ValueError as exc:
            assert str(exc).startswith("No supported factorization")
    print(f"Checked {tested:,} marked orders, {len(seen):,} distinct tables, "
          f"{covered:,} in the minimum-scale class.")


if __name__ == "__main__":
    check_examples()
    check_orders()
