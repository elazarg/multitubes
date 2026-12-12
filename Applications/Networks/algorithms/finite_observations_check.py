#!/usr/bin/env python3
"""Check the threshold solver by enumerating equilibria from the original equations.

Usage: python3 finite_observations_check.py [--quick]
The full run exhausts all two-vertex Boolean networks with at most one edge per
ordered pair, all floors and all subsets of the nontrivial observations. Random
networks also cover unequal domains, parallel edges and repeated observations.
Each witness must be greatest, and each reported conflict is checked under all
single deletions. The Boolean maximum family requires all k + 1 observations.
"""

from __future__ import annotations

import argparse
from itertools import product
from random import Random

from finite_observations import Conflict, Edge, Observation, Witness, solve


def equilibria(sizes: list[int], edges: list[Edge], floors: list[int]) -> list[tuple[int, ...]]:
    """Enumerate fixed points by evaluating the finite max-equations directly."""
    result = []
    for candidate in product(*(range(size) for size in sizes)):
        update = floors.copy()
        for edge in edges:
            update[edge.target] = max(update[edge.target], edge.table[candidate[edge.source]])
        if candidate == tuple(update):
            result.append(candidate)
    return result


def satisfies(values: tuple[int, ...], obs: Observation) -> bool:
    """Evaluate an observation on a candidate independently of the threshold solver."""
    if obs.kind == "lower":
        return obs.level <= values[obs.vertex]
    return values[obs.vertex] <= obs.level


def check(sizes: list[int], edges: list[Edge], floors: list[int],
          observations: list[Observation], fixed: list[tuple[int, ...]]) -> Witness | Conflict:
    """Compare the solver result and any conflict deletions against exhaustive candidates."""
    result = solve(sizes, edges, floors, observations)
    matching = [x for x in fixed if all(satisfies(x, obs) for obs in observations)]
    case = (sizes, edges, floors, observations, result)
    if matching:
        assert isinstance(result, Witness) and result.values in matching, case
        assert all(all(xv <= yv for xv, yv in zip(x, result.values)) for x in matching), case
    else:
        assert isinstance(result, Conflict) and result.indices, case
        picks = result.indices
        assert picks == tuple(sorted(set(picks))), case
        assert all(0 <= i < len(observations) for i in picks), case
        assert sum(observations[i].kind == "lower" for i in picks) <= 1, case
        assert not any(all(satisfies(x, observations[i]) for i in picks) for x in fixed), case
        for removed in picks:
            assert any(all(satisfies(x, observations[i]) for i in picks if i != removed)
                       for x in fixed), (removed, case)
    return result


def exhaustive_boolean(quick: bool) -> int:
    """Exhaust the two-vertex Boolean cases, with only zero floors in quick mode."""
    sizes = [2, 2]
    endpoints = list(product(range(2), repeat=2))
    observations = [Observation(kind, v, level) for v in range(2)
                    for kind, level in (("lower", 1), ("upper", 0))]
    floor_options = [(0, 0)] if quick else list(product(range(2), repeat=2))
    tested = 0
    for maps in product((None, (0, 0), (0, 1), (1, 1)), repeat=len(endpoints)):
        edges = [Edge(u, v, table) for (u, v), table in zip(endpoints, maps) if table is not None]
        for low in floor_options:
            floors = list(low)
            fixed = equilibria(sizes, edges, floors)
            for use in product((False, True), repeat=len(observations)):
                bounds = [obs for obs, include in zip(observations, use) if include]
                check(sizes, edges, floors, bounds, fixed)
                tested += 1
    return tested


def random_cases(rng: Random, count: int) -> None:
    """Check mixed domain sizes, arbitrary monotone tables, and redundant bounds."""
    for _ in range(count):
        n = rng.randint(1, 4)
        sizes = [rng.randint(1, 4) for _ in range(n)]
        floors = [rng.randrange(size) for size in sizes]
        edges = []
        for _ in range(rng.randrange(3 * n + 1)):
            u, v = rng.randrange(n), rng.randrange(n)
            table = tuple(sorted(rng.randrange(sizes[v]) for _ in range(sizes[u])))
            edges.append(Edge(u, v, table))
        observations = []
        for _ in range(rng.randrange(10)):
            if observations and rng.randrange(5) == 0:
                observations.append(rng.choice(observations))
            else:
                vertex = rng.randrange(n)
                kind = rng.choice(("lower", "upper"))
                observations.append(Observation(kind, vertex, rng.randint(-1, sizes[vertex])))
        check(sizes, edges, floors, observations, equilibria(sizes, edges, floors))


def check_sharp_examples(rng: Random) -> None:
    """The maximum of k Boolean inputs gives a minimal conflict of size k + 1."""
    for k in range(10):
        sizes = [2] * (k + 1)
        edges = [Edge(v, target, (0, 1)) for v in range(k) for target in (v, k)]
        floors = [0] * (k + 1)
        bounds = [Observation("lower", k, 1), *(Observation("upper", v, 0) for v in range(k))]
        rng.shuffle(bounds)
        fixed = equilibria(sizes, edges, floors)
        assert check(sizes, edges, floors, bounds, fixed) == Conflict(tuple(range(k + 1)))
        for i in range(k + 1):
            assert isinstance(check(sizes, edges, floors, bounds[:i] + bounds[i + 1:], fixed),
                              Witness)


def check_set_cover() -> None:
    """Every selection of upper observations conflicts exactly when its sets cover."""
    n = 3
    masks = range(1 << n)
    inputs = range(n)
    output = n + len(masks)
    edges = [Edge(i, v, (0, 1)) for i in inputs for v in (i, output)]
    edges.extend(Edge(i, n + mask, (0, 1)) for mask in masks for i in inputs if mask & (1 << i))
    sizes, floors = [2] * (output + 1), [0] * (output + 1)
    fixed = equilibria(sizes, edges, floors)
    for chosen in product((False, True), repeat=len(masks)):
        union = 0
        bounds = [Observation("lower", output, 1)]
        for mask in masks:
            if chosen[mask]:
                union |= mask
                bounds.append(Observation("upper", n + mask, 0))
        answer = check(sizes, edges, floors, bounds, fixed)
        assert isinstance(answer, Conflict) == (union == (1 << n) - 1)


def check_boundaries() -> None:
    """Check empty instances, unsupported levels, large domains, and invalid tables."""
    assert solve([], [], []) == Witness(())
    # A lower observation is not a Bellman floor and cannot support this value.
    assert solve([2], [], [0], [Observation("lower", 0, 1)]) == Conflict((0,))
    assert solve([2], [Edge(0, 0, (1, 1))], [0], [Observation("upper", 0, 0)]) == Conflict((0,))

    size = 5_000
    identity = [Edge(0, 0, range(size))]
    assert solve([size], identity, [0], [Observation("upper", 0, size - 3)]) == Witness((size - 3,))
    raising = [Edge(0, 0, (*range(1, size), size - 1))]
    assert solve([size], raising, [0]) == Witness((size - 1,))
    for edges, floors, bounds in (
        ([Edge(0, 0, (0,))], [0], []),
        ([Edge(0, 0, (1, 0))], [0], []),
        ([Edge(0, 0, (0, 2))], [0], []),
        ([Edge(0, 1, (0, 1))], [0], []),
        ([], [2], []),
        ([], [0], [Observation("lower", 1, 0)]),
    ):
        try:
            solve([2], edges, floors, bounds)
        except ValueError:
            continue
        raise AssertionError((edges, floors, bounds))


def main() -> None:
    """Run the exhaustive and randomized checks."""
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--quick", action="store_true", help="use fewer floors and random cases")
    args = parser.parse_args()
    rng = Random(20261212)
    check_boundaries()
    check_set_cover()
    exact = exhaustive_boolean(args.quick)
    sampled = 200 if args.quick else 2_000
    random_cases(rng, sampled)
    check_sharp_examples(rng)
    print(f"Passed {exact:,} exhaustive Boolean cases, {sampled:,} random cases, "
          "and the sharp examples for k = 0 through 9.")


if __name__ == "__main__":
    main()
