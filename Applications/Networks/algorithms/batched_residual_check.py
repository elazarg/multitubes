#!/usr/bin/env python3
"""Cross-check batched backward Möbius search and measure its oracle work."""

from __future__ import annotations

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from random import Random
from time import perf_counter

from batched_residual import BatchedParametricSearch, solve_batched
from max_coupled_networks import INF, Mobius, Surd, compare
from strongly_polynomial_networks import EXAMPLES, Network, Solution, Stats, solve
from strongly_polynomial_networks_check import (
    check_fields, finite_network, network, random_floors, random_map, random_network, same,
)


def check(net: Network, label: str,
          track_fields: bool = True) -> tuple[Solution, Solution, Solution]:
    serial = solve(net)
    batched = solve_batched(net, Stats(track_fields=track_fields))
    weighted = solve_batched(net, Stats(track_fields=track_fields), weighted=True)
    for vertex, (first, second) in enumerate(zip(serial.values, batched.values, strict=True)):
        assert same(first, weighted.values[vertex]), (label, "weighted", vertex)
        assert same(first, second), (label, net.vertices[vertex], first, second)
    for value, update in zip(batched.values, net.bellman(batched.values), strict=True):
        assert same(value, update), (label, "Bellman equation", value, update)
    if track_fields and net.vertices:
        check_fields(net, batched.values, batched.stats, label, Counter())
        check_fields(net, weighted.values, weighted.stats, label, Counter())
    return serial, batched, weighted


def check_examples() -> None:
    for name, request in EXAMPLES.items():
        if request.get("coupling") != "min":
            check(Network.from_json(request), name)

    identity = Mobius.make(1, 0, 0, 1)
    translation = Mobius.make(1, 1, 0, 1)
    bounded = Mobius.make(1, 0, 1, 1)
    check(network(0, [], []), "empty graph")
    check(network(2, [], [F(0), F(3, 4)]), "isolated zero and positive vertices")
    check(network(1, [(0, 0, Mobius.make(2, 0, 0, 1))], [F(0)]), "unseeded growth")
    check(network(1, [(0, 0, bounded)], [F(1)]), "floor equals asymptote")

    arcs = [(0, 0, translation, F(5), F(2)), (0, 0, translation, F(5), F(2)),
            (1, 1, translation), (1, 2, identity, F(3), F(4)),
            (1, 3, translation, F(8), F(0))]
    _, result, _ = check(network(4, arcs, [F(0)] * 4), "cap precedence and infinity")
    expected = [Surd(F(2)), INF, Surd(F(4)), Surd(F(0))]
    assert all(same(value, target) for value, target in zip(result.values, expected, strict=True))

    arcs = [(0, 0, Mobius.make(2, 1, 1, 1)), (0, 0, Mobius.make(3, 1, 1, 2))]
    _, result, _ = check(network(1, arcs, [F(0)]), "distinct residuals tied at an irrational root")
    assert same(result.values[0], Surd.make(F(1, 2), F(1, 2), F(5)))

    # Equivalent surds must be deduplicated by value before the binary search.
    # If both levels are queried, the second has already become an endpoint.
    stats = Stats()
    search = BatchedParametricSearch(network(1, [], [F(1)]), 0, stats)
    search.resolve_batch({Surd.make(F(0), F(1), F(2)), Surd.make(F(0), F(1, 2), F(8))})
    assert stats.oracle_calls == 1 and compare(search.hi, Surd.make(F(0), F(1), F(2))) == 0


def check_tournaments() -> None:
    """Force many unresolved comparisons after the guards have been processed."""
    for seed in range(6):
        rng = Random(seed)
        for count in (16, 64, 128):
            data = [(rng.randrange(40, 90), rng.randrange(10, 90)) for _ in range(count)]
            arcs = [(0, 0, Mobius.make(a, b, 0, 100)) for a, b in data]
            _, _, result = check(network(1, arcs, [F(1)]), f"affine forest {seed}, {count}")
            expected = max([F(1)] + [F(b, 100 - a) for a, b in data])
            assert same(result.values[0], Surd(expected))


def check_random(count: int) -> None:
    rng = Random(20261213)
    totals: Counter = Counter()
    for index in range(count):
        if index % 2 == 0:
            net = random_network(rng, 8)
        else:
            n = rng.randint(1, 8)
            arcs = []
            for _ in range(rng.randint(0, 4 * n)):
                floor = F(rng.randrange(7), rng.randint(1, 5))
                cap = rng.choice([None, None, F(rng.randrange(13), rng.randint(1, 5))])
                arcs.append((rng.randrange(n), rng.randrange(n), random_map(rng), floor, cap))
            net = network(n, arcs, random_floors(rng, n))
        first, second, weighted = check(net, f"random network {index}")
        totals["coordinates"] += len(second.values)
        totals["infinite"] += sum(value is INF for value in second.values)
        totals["irrational"] += sum(value is not INF and value.q != 0 for value in second.values)
        totals["serial calls"] += first.stats.oracle_calls
        totals["batched calls"] += second.stats.oracle_calls
        totals["weighted calls"] += weighted.stats.oracle_calls
        totals["weighted residuals"] += weighted.stats.residual_evaluations
        totals["serial residuals"] += first.stats.residual_evaluations
        totals["batched residuals"] += second.stats.residual_evaluations
    print(f"Random sample ({count} networks): {dict(totals)}")


def check_scaling() -> None:
    rng = Random(20261214)
    print("Scaling instances (calls and residuals, serial -> by layer -> weighted):")
    for n in (4, 8, 16, 24):
        m = 4 * n
        first, second, weighted = check(finite_network(rng, n, m), f"scaling {n}, {m}",
                                        track_fields=False)
        print(f"  n={n:2d}, m={m:2d}: calls {first.stats.oracle_calls:4d} ->"
              f" {second.stats.oracle_calls:4d} -> {weighted.stats.oracle_calls:4d}, residuals"
              f" {first.stats.residual_evaluations:6d} -> {second.stats.residual_evaluations:6d}"
              f" -> {weighted.stats.residual_evaluations:6d}")

    translation = Mobius.make(1, 1, 0, 1)
    print("Parallel capped loops (one vertex):")
    for m in (8, 32, 128, 512):
        arcs = [(0, 0, translation, F(0), F(cap)) for cap in range(1, m + 1)]
        first, second, weighted = check(network(1, arcs, [F(0)]), f"parallel caps {m}",
                                        track_fields=False)
        assert same(second.values[0], Surd(F(m)))
        assert second.stats.oracle_calls <= m.bit_length()
        assert weighted.stats.oracle_calls <= m.bit_length()
        print(f"  m={m:3d}: calls {first.stats.oracle_calls:3d} ->"
              f" {second.stats.oracle_calls:2d} -> {weighted.stats.oracle_calls:2d}, residuals"
              f" {first.stats.residual_evaluations:6d} -> {second.stats.residual_evaluations:5d}"
              f" -> {weighted.stats.residual_evaluations:5d}")


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--quick", action="store_true", help="use 120 random networks")
    parser.add_argument("--scaling", action="store_true", help="also run the scaling cases")
    args = parser.parse_args()
    start = perf_counter()
    check_examples()
    check_tournaments()
    check_random(120 if args.quick else 600)
    if args.scaling:
        check_scaling()
    print(f"All batched residual checks passed in {perf_counter() - start:.1f} s.")


if __name__ == "__main__":
    main()
