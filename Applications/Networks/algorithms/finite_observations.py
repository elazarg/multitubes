#!/usr/bin/env python3
"""Greatest equilibrium or a minimal observation conflict on finite chains.

Vertex v has values 0 through domain_sizes[v] - 1. Its equilibrium value is the
maximum of its fixed floor and the results of applying incoming edge tables to
their source values. Observations are additional bounds on that equilibrium.

Usage: python3 finite_observations.py [INPUT]
With no input, run two examples. Supply a JSON file or use - for standard input:

    {"domain_sizes":[2], "floors":[0], "edges":[{"source":0,"target":0,"table":[0,1]}],
     "observations":[{"kind":"lower","vertex":0,"level":1}]}

This example returns {"witness":[1]}. A conflict is returned as zero-based
positions in the input observation list, for example {"conflict":[0,1]}.
"""

from __future__ import annotations

import argparse
import json
import sys
from collections.abc import Iterable, Sequence
from dataclasses import dataclass
from itertools import chain
from pathlib import Path
from typing import Literal


@dataclass(frozen=True, slots=True)
class Edge:
    """A directed edge whose table lists its values in ascending source order."""

    source: int
    target: int
    table: Sequence[int]


@dataclass(frozen=True, slots=True)
class Observation:
    """An inclusive lower or upper bound on one equilibrium coordinate."""

    kind: Literal["lower", "upper"]
    vertex: int
    level: int


@dataclass(frozen=True, slots=True)
class Witness:
    """The pointwise greatest equilibrium satisfying every observation."""

    values: tuple[int, ...]


@dataclass(frozen=True, slots=True)
class Conflict:
    """Positions of an infeasible subset that becomes feasible after any one deletion."""

    indices: tuple[int, ...]


def _reachable(adjacency: list[list[int]], starts: Iterable[int]) -> bytearray:
    marked = bytearray(len(adjacency))
    pending = []
    for start in starts:
        if not marked[start]:
            marked[start] = 1
            pending.append(start)
    while pending:
        for target in adjacency[pending.pop()]:
            if not marked[target]:
                marked[target] = 1
                pending.append(target)
    return marked


def _cyclic_roots(forward: list[list[int]], reverse: list[list[int]]) -> list[int]:
    """Use Kosaraju's algorithm to find one representative per cyclic component."""
    seen = bytearray(len(forward))
    finished = []
    for start in range(len(forward)):
        if seen[start]:
            continue
        seen[start] = 1
        stack = [(start, iter(forward[start]))]
        while stack:
            vertex, outgoing = stack[-1]
            target = next(outgoing, None)
            if target is None:
                finished.append(vertex)
                stack.pop()
            elif not seen[target]:
                seen[target] = 1
                stack.append((target, iter(forward[target])))

    seen = bytearray(len(forward))
    roots = []
    for root in reversed(finished):
        if seen[root]:
            continue
        seen[root] = 1
        pending = [root]
        size = 0
        while pending:
            vertex = pending.pop()
            size += 1
            for source in reverse[vertex]:
                if not seen[source]:
                    seen[source] = 1
                    pending.append(source)
        if size > 1 or root in forward[root]:
            roots.append(root)
    return roots


def solve(domain_sizes: Sequence[int], edges: Sequence[Edge], floors: Sequence[int],
          observations: Sequence[Observation] = ()) -> Witness | Conflict:
    """Find the greatest feasible equilibrium or an inclusion-minimal conflict.

    Floors and table entries are domain values. Observation levels may be any
    integer and keep their usual inequality semantics outside the domain.
    Conflicts contain at most one lower observation. Floors remain part of the
    system throughout. Raises ValueError for invalid domains, tables or bounds.
    """
    n = len(domain_sizes)
    if any(type(size) is not int or size < 1 for size in domain_sizes):
        raise ValueError("each domain size must be a positive integer")
    if len(floors) != n or any(type(floor) is not int or not 0 <= floor < size
                              for floor, size in zip(floors, domain_sizes)):
        raise ValueError("there must be one floor in each vertex domain")

    offsets = [0]
    for size in domain_sizes:
        offsets.append(offsets[-1] + size)
    forward: list[list[int]] = [[] for _ in range(offsets[-1])]
    reverse: list[list[int]] = [[] for _ in range(offsets[-1])]

    def add_arc(source: int, target: int) -> None:
        forward[source].append(target)
        reverse[target].append(source)

    for vertex, size in enumerate(domain_sizes):
        for level in range(1, size):
            add_arc(offsets[vertex] + level, offsets[vertex] + level - 1)
    for edge in edges:
        u, v, table = edge.source, edge.target, edge.table
        if type(u) is not int or type(v) is not int or not (0 <= u < n and 0 <= v < n):
            raise ValueError("edge endpoints must be vertex indices")
        if len(table) != domain_sizes[u] or any(type(level) is not int
                                               or not 0 <= level < domain_sizes[v]
                                               for level in table):
            raise ValueError("edge table must map every source level into the target domain")
        if any(table[level] > table[level + 1] for level in range(len(table) - 1)):
            raise ValueError("edge table must be nondecreasing")
        for level, image in enumerate(table):
            add_arc(offsets[u] + level, offsets[v] + image)

    first_violation: dict[int, int] = {}
    for index, obs in enumerate(observations):
        if obs.kind not in ("lower", "upper"):
            raise ValueError("observation kind must be 'lower' or 'upper'")
        v = obs.vertex
        if type(v) is not int or not 0 <= v < n or type(obs.level) is not int:
            raise ValueError("observations need a vertex index and an integer level")
        if obs.kind == "upper" and obs.level < domain_sizes[v] - 1:
            first_violation[index] = offsets[v] + max(0, obs.level + 1)

    forced = [offsets[v] + floor for v, floor in enumerate(floors)]
    cyclic_roots = _cyclic_roots(forward, reverse)

    def greatest_below_upper(indices: Iterable[int]) -> tuple[int, ...] | None:
        forbidden = _reachable(reverse, (first_violation[index] for index in indices))
        if any(forbidden[node] for node in forced):
            return None

        # A whole component is safe or forbidden, and every successor of a safe node is safe.
        safe_roots = (root for root in cyclic_roots if not forbidden[root])
        active = _reachable(forward, chain(forced, safe_roots))
        return tuple(next(level for level in range(size - 1, -1, -1)
                          if active[offsets[v] + level])
                     for v, size in enumerate(domain_sizes))

    greatest = greatest_below_upper(first_violation)
    failing_lower = None
    if greatest is not None:
        failing_lower = next((index for index, obs in enumerate(observations)
                              if obs.kind == "lower" and greatest[obs.vertex] < obs.level), None)
        if failing_lower is None:
            return Witness(greatest)

    # Shrinking the upper set can only increase the greatest feasible equilibrium.
    lower = observations[failing_lower] if failing_lower is not None else None
    kept = set(first_violation)
    for index in first_violation:
        kept.remove(index)
        trial = greatest_below_upper(kept)
        if trial is not None and (lower is None or trial[lower.vertex] >= lower.level):
            kept.add(index)
    if failing_lower is not None:
        kept.add(failing_lower)
    return Conflict(tuple(i for i in range(len(observations)) if i in kept))


def _json_result(result: Witness | Conflict) -> dict[str, tuple[int, ...]]:
    if isinstance(result, Witness):
        return {"witness": result.values}
    return {"conflict": result.indices}


def _demo() -> dict[str, dict[str, tuple[int, ...]]]:
    sizes = [2, 2, 2]
    edges = [Edge(v, w, (0, 1)) for v in (0, 1) for w in (v, 2)]
    floors = [0, 0, 0]
    bounds = [Observation("lower", 2, 1), Observation("upper", 0, 0)]
    return {
        "one input capped": _json_result(solve(sizes, edges, floors, bounds)),
        "both inputs capped": _json_result(solve(sizes, edges, floors,
                                                [*bounds, Observation("upper", 1, 0)])),
    }


def main() -> None:
    """Run the demonstrations or solve a JSON instance."""
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("input", nargs="?", help="JSON file, or - for standard input")
    args = parser.parse_args()
    if args.input is None:
        result = _demo()
    else:
        try:
            source = sys.stdin.read() if args.input == "-" else Path(args.input).read_text("utf-8")
            data = json.loads(source)
            result = _json_result(solve(data["domain_sizes"], [Edge(**e) for e in data["edges"]],
                                        data["floors"],
                                        [Observation(**o) for o in data.get("observations", [])]))
        except (KeyError, TypeError, ValueError, OSError) as error:
            parser.error(str(error))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
