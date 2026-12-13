#!/usr/bin/env python3
"""Minimize the number of hidden vertices realizing a finite-chain boundary summary.

Run with python3 boundary_minimize.py [INPUT], using - or no argument for stdin.
The JSON input lists port_sizes, closure output rows in lexicographic input order,
and the unforced port equilibria. For example, this identity closure on two
Boolean ports requires one hidden vertex:

    {"port_sizes":[2,2], "closure":[[0,0],[0,1],[1,0],[1,1]],
     "equilibria":[[0,0],[1,1]]}

Alternatively, provide "network" (sizes, floors and edges with source, target
and table) and "ports" (the number of leading vertices to keep). This route
uses one raised closure per vertex level and avoids full tables of port tuples.

The output gives the network, with the ports first, and a minimum chain
partition and maximum antichain of the join-irreducibles requiring hidden
vertices. Each chain uses one hidden vertex, whose levels are zero and its
successive generators. The antichain certifies the number of hidden vertices.
"""

from __future__ import annotations

import argparse
import json
import sys
from collections import deque
from collections.abc import Iterable, Mapping, Sequence
from dataclasses import asdict, dataclass
from itertools import combinations
from math import prod
from pathlib import Path

from boundary_network import (
    Edge, Network, State, bellman, canonical_piece, closure, configurations, join,
)


@dataclass(frozen=True, slots=True)
class MinimumPresentation:
    """A realizing network and a chain partition and antichain of equal size."""

    network: Network
    chains: tuple[tuple[State, ...], ...]
    antichain: tuple[State, ...]

    @property
    def hidden_vertices(self) -> int:
        """The minimum possible number of hidden vertices."""
        return len(self.chains)


def _port_sizes(port_sizes: Sequence[int]) -> State:
    try:
        sizes = tuple(port_sizes)
    except TypeError as error:
        raise ValueError("port sizes must be a sequence of positive integers") from error
    if any(type(size) is not int or size < 1 for size in sizes):
        raise ValueError("port sizes must be positive integers")
    return sizes


def _checked_state(values: Sequence[int], sizes: State, name: str) -> State:
    try:
        state = tuple(values)
    except TypeError as error:
        raise ValueError(f"invalid {name}: {values!r}") from error
    if len(state) != len(sizes) or any(type(level) is not int or not 0 <= level < size
                                       for level, size in zip(state, sizes)):
        raise ValueError(f"invalid {name}: {state!r}")
    return state


def _le(x: State, y: State) -> bool:
    return all(a <= b for a, b in zip(x, y, strict=True))


def _single_port(ports: int, p: int, level: int) -> State:
    return (0,) * p + (level,) + (0,) * (ports - p - 1)


def _validate_closure(sizes: State, closure: Mapping[State, Sequence[int]]) -> dict[State, State]:
    n = len(sizes)
    if not isinstance(closure, Mapping):
        raise ValueError("the closure table must map port tuples to port tuples")
    if len(closure) != prod(sizes):
        raise ValueError("the closure table must contain exactly one row for every port tuple")
    table = {_checked_state(x, sizes, "closure input"): _checked_state(y, sizes, "closure output")
             for x, y in closure.items()}
    for x, y in table.items():
        if not _le(x, y):
            raise ValueError(f"the closure is not extensive at {x}")
        if table[y] != y:
            raise ValueError(f"the closure is not idempotent at {x}")
        combined = (0,) * n
        for p, level in enumerate(x):
            if level + 1 < sizes[p]:
                successor = x[:p] + (level + 1,) + x[p + 1:]
                if not _le(y, table[successor]):
                    raise ValueError(f"the closure is not monotone from {x} to {successor}")
            combined = join(combined, table[_single_port(n, p, level)])
        if combined != y:
            raise ValueError(f"the closure does not decompose into single-port responses at {x}")
    return table


def _irreducibles(seeds: set[State], bottom: State) -> set[State]:
    reducible = {bottom}
    for x, y in combinations(seeds, 2):
        combined = join(x, y)
        if combined not in seeds:
            raise ValueError(f"the equilibria are not join-closed at {x} and {y}")
        if combined != x and combined != y:
            reducible.add(combined)
    return seeds - reducible


def _strict_generators(sizes: State, table: Mapping[State, State]) -> set[State]:
    """Generate the strict equilibria from the baseline and repeated responses.

    Above the baseline, two thresholds with the same response belong to the same
    strongly connected component. Every cyclic component of the strict presentation
    above the baseline contains at least two such thresholds.
    """
    baseline = table[(0,) * len(sizes)]
    seen = set()
    generators = {baseline}
    for p, size in enumerate(sizes):
        for level in range(baseline[p] + 1, size):
            response = table[_single_port(len(sizes), p, level)]
            if response in seen:
                generators.add(response)
            seen.add(response)
    return generators


def _alternating_paths(successors: list[list[int]], left: list[int], right: list[int],
                       roots: Iterable[int]) -> tuple[list[int], set[int], int]:
    """Search from exposed left vertices, stopping if an exposed right vertex is reached."""
    pending = deque(roots)
    visited_left = set(pending)
    predecessor = [-1] * len(right)
    while pending:
        p = pending.popleft()
        for q in successors[p]:
            if q == left[p] or predecessor[q] != -1:
                continue
            predecessor[q] = p
            mate = right[q]
            if mate == -1:
                return predecessor, visited_left, q
            if mate not in visited_left:
                visited_left.add(mate)
                pending.append(mate)
    return predecessor, visited_left, -1


def _chain_partition(points: list[State]
                     ) -> tuple[tuple[tuple[State, ...], ...], tuple[State, ...]]:
    """Match the strict order and extract a minimum chain partition and maximum antichain."""
    n = len(points)
    # The points are lexicographically sorted, a linear extension of coordinatewise order.
    successors = [[q for q in range(p + 1, n) if _le(points[p], points[q])] for p in range(n)]
    left, right = [-1] * n, [-1] * n
    for p in range(n):
        predecessor, _, q = _alternating_paths(successors, left, right, (p,))
        while q != -1:
            source = predecessor[q]
            previous = left[source]
            left[source] = q
            right[q] = source
            q = previous

    chains = []
    for start, mate in enumerate(right):
        if mate == -1:
            chain = []
            p = start
            while p != -1:
                chain.append(points[p])
                p = left[p]
            chains.append(tuple(chain))

    # An alternating search gives a minimum cover (unreached left, reached right).
    # Take the points for which neither copy belongs to that cover.
    roots = (p for p, mate in enumerate(left) if mate == -1)
    predecessor, reached, exposed = _alternating_paths(successors, left, right, roots)
    assert exposed == -1
    antichain = tuple(points[p] for p in sorted(reached) if predecessor[p] == -1)
    return tuple(chains), antichain


def minimize_boundary(port_sizes: Sequence[int], closure: Mapping[State, Sequence[int]],
                      unforced_equilibria: Iterable[Sequence[int]]) -> MinimumPresentation:
    """Realize the given summary with a minimum number of hidden finite chains.

    Keys and values of closure are port tuples with levels starting at zero.
    The equilibrium tuples must be join-closed, closed under the closure, and
    contain the strict canonical presentation's unforced equilibria.
    Malformed or inconsistent summaries raise ValueError.
    """
    sizes = _port_sizes(port_sizes)
    n = len(sizes)
    zero = (0,) * n
    table = _validate_closure(sizes, closure)
    try:
        seeds = {_checked_state(s, sizes, "equilibrium") for s in unforced_equilibria}
    except TypeError as error:
        raise ValueError("the equilibria must be a collection of port tuples") from error
    if any(table[s] != s for s in seeds):
        raise ValueError("each equilibrium must be fixed by the closure")
    missing = _strict_generators(sizes, table) - seeds
    if missing:
        raise ValueError(f"the equilibria omit a strict canonical equilibrium: {min(missing)}")
    baseline = table[zero]
    irreducibles = _irreducibles(seeds, baseline)

    return _present(canonical_piece(sizes, table), table, irreducibles)


def _present(core: Network, table: dict[State, State],
             irreducibles: set[State]) -> MinimumPresentation:
    """Only the baseline and single-port rows of the table are needed here."""
    sizes, baseline = core.sizes, core.floors
    n = len(sizes)
    port_generators = {}
    for p, size in enumerate(sizes):
        for level in range(1, size):
            port_generators.setdefault(table[_single_port(n, p, level)], (p, level))

    edges = list(core.edges)
    for generator in sorted(irreducibles & port_generators.keys()):
        p, level = port_generators[generator]
        edges.append(Edge(p, p, (0,) * level + (level,) * (sizes[p] - level)))

    chains, antichain = _chain_partition(sorted(irreducibles - port_generators.keys()))
    for v, chain in enumerate(chains, n):
        edges.append(Edge(v, v, tuple(range(len(chain) + 1))))
        for p in range(n):
            edges.append(Edge(v, p, (baseline[p], *(generator[p] for generator in chain))))
    network = Network(sizes + tuple(len(chain) + 1 for chain in chains),
                      core.floors + (0,) * len(chains), tuple(edges))
    return MinimumPresentation(network, chains, antichain)


def minimize_network(piece: Network, ports: int) -> MinimumPresentation:
    """Preserve all surrounding equilibria without enumerating the port product.

    The first ports vertices are visible. Each remaining vertex is hidden.
    Levels in each chain are consecutive integers starting at zero.
    """
    sizes = _port_sizes(piece.sizes)
    n = len(sizes)
    if type(ports) is not int or not 0 <= ports <= n:
        raise ValueError("ports must be a vertex count between zero and the network size")
    floors = _checked_state(piece.floors, sizes, "floor")
    for e in piece.edges:
        if any(type(i) is not int or not 0 <= i < n for i in (e.source, e.target)):
            raise ValueError(f"invalid edge endpoint: {e}")
        if (len(e.table) != sizes[e.source]
                or any(type(a) is not int or not 0 <= a < sizes[e.target] for a in e.table)
                or any(a > b for a, b in zip(e.table, e.table[1:]))):
            raise ValueError(f"invalid monotone table: {e}")

    base = closure(floors, piece.edges)[:ports]
    singles = {(0,) * ports: base}
    candidates = set()
    for v, size in enumerate(sizes):
        for level in range(1, size):
            raised = floors[:v] + (max(level, floors[v]),) + floors[v + 1:]
            x = closure(raised, piece.edges)
            if v < ports:
                singles[_single_port(ports, v, level)] = x[:ports]
            # Each port generator has a tight-cycle witness among these closures.
            if x[:ports] != base and bellman(piece.edges, floors, x) == x:
                candidates.add(x[:ports])

    irreducibles = set()
    for x in candidates:
        below = base
        for y in candidates:
            if x != y and _le(y, x):
                below = join(below, y)
        if below != x:
            irreducibles.add(x)
    return _present(canonical_piece(sizes[:ports], singles), singles, irreducibles)


def main() -> None:
    """Read a JSON summary and write its minimum presentation and certificate."""
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("input", nargs="?", default="-", help="JSON file, or - for standard input")
    args = parser.parse_args()
    try:
        source = sys.stdin.read() if args.input == "-" else Path(args.input).read_text("utf-8")
        data = json.loads(source)
        if "network" in data:
            raw = data["network"]
            edges = tuple(Edge(e["source"], e["target"], tuple(e["table"])) for e in raw["edges"])
            network = Network(tuple(raw["sizes"]), tuple(raw["floors"]), edges)
            result = minimize_network(network, data["ports"])
        else:
            sizes = _port_sizes(data["port_sizes"])
            table = dict(zip(configurations(sizes), data["closure"], strict=True))
            result = minimize_boundary(sizes, table, data["equilibria"])
    except (KeyError, OSError, TypeError, ValueError) as error:
        parser.error(str(error))
    print(json.dumps({**asdict(result), "hidden_vertices": result.hidden_vertices}, indent=2))


if __name__ == "__main__":
    main()
