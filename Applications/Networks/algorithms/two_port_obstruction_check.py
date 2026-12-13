#!/usr/bin/env python3
"""Check the first histogram obstruction with both mixed displays present."""

from collections.abc import Iterator
from itertools import combinations, product

from two_port_search import _orders

Histogram = tuple[int, ...]
PAIRS = tuple(combinations(range(3), 2))


def candidate_histograms(unforced: int) -> Iterator[Histogram]:
    """Enumerate histograms passing TP2 and cellwise deletion at this unforced count."""
    for a in range(1, unforced + 1):
        for x in range(unforced - a + 1):
            for y in range(unforced - a - x + 1):
                z = unforced - a - x - y
                for h01, h10 in product(range(a + 1), repeat=2):
                    if not (h01 + x and h10 + y):
                        continue
                    for h11 in range(min(h01, h10) + 1):
                        for h12, h21 in product(range(x + 1), range(y + 1)):
                            if not (h11 + h12 + h21 + z):
                                continue
                            rows = ((a, h01, x), (h10, h11, h12), (y, h21, z))
                            if all(rows[i][k] * rows[j][l] >= rows[i][l] * rows[j][k]
                                   for i, j in PAIRS for k, l in PAIRS):
                                yield tuple(value for row in rows for value in row)


def mark_types(
    predecessors: tuple[int, ...], upsets: tuple[int, ...]
) -> Iterator[tuple[int, int, tuple[int, ...]]]:
    """Return admissible cuts and masks of hidden upsets in each port category."""
    size = len(predecessors)
    full = (1 << size) - 1
    for complement in upsets:
        lower = full ^ complement
        for upper in upsets:
            # Every predecessor of the mark must already precede every successor.
            if any(upper & (1 << i) and lower & ~predecessors[i] for i in range(size)):
                continue
            categories = [0, 0, 0]
            for i, upset in enumerate(upsets):
                status = 2 if upset & lower else int(upset & upper == upper)
                categories[status] |= 1 << i
            yield lower, upper, tuple(categories)


def realize_histograms(limit: int) -> list[set[Histogram]]:
    """Enumerate hidden orders and all ways to add two incomparable port marks."""
    results: list[set[Histogram]] = [set() for _ in range(limit + 1)]
    # Every hidden upset extends at zero request. Even a cyclic free port can stay off.
    # The hidden order therefore has at most limit upsets and at most limit - 1 points.
    # A free mark can be off or on. Its on status is deficient or supplied by its loop.
    category_maps = [
        tuple((3 * p + q, 3 * i + j)
              for i, j in product(range(3), repeat=2)
              for p in ((0, p_free) if i == 1 else (i,))
              for q in ((0, q_free) if j == 1 else (j,)))
        for p_free, q_free in product((1, 2), repeat=2)
    ]
    seen_categories: set[Histogram] = set()
    for total in range(1, limit + 1):
        for size in range(total):
            for predecessors, upsets in _orders(size, total):
                marks = list(mark_types(predecessors, upsets))
                for lower_p, upper_p, masks_p in marks:
                    for lower_q, upper_q, masks_q in marks:
                        # A path between marks would intersect the successor set
                        # of one mark and the predecessor set of the other.
                        if lower_p & upper_q or lower_q & upper_p:
                            continue
                        table = tuple((p & q).bit_count() for p in masks_p for q in masks_q)
                        if table in seen_categories:
                            continue
                        seen_categories.add(table)
                        for mapping in category_maps:
                            h = [0] * 9
                            for cell, source in mapping:
                                h[cell] += table[source]
                            unforced = h[0] + h[2] + h[6] + h[8]
                            if unforced <= limit:
                                results[unforced].add(tuple(h))
    return results


def main() -> None:
    """Compare every candidate through eleven unforced equilibria."""
    limit = 11
    obstruction = ((6, 3, 1), (4, 2, 1), (3, 2, 1))
    expected = {tuple(value for row in rows for value in row)
                for rows in (obstruction, tuple(zip(*obstruction, strict=True)))}
    realized = realize_histograms(limit)
    for unforced in range(1, limit + 1):
        candidates = set(candidate_histograms(unforced))
        assert realized[unforced] <= candidates, unforced
        failures = candidates - realized[unforced]
        assert failures == (expected if unforced == limit else set()), (unforced, failures)
        print(f"{unforced} unforced equilibria: {len(candidates)} candidates, "
              f"{len(failures)} infeasible")


if __name__ == "__main__":
    main()
