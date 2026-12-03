#!/usr/bin/env python3
"""Decide finite heterogeneous pure binary privacy with interval promises, over exact rationals."""

import json
import sys
from dataclasses import dataclass
from fractions import Fraction
from heapq import heapify, heappop, heappush


def rational(value):
    """Read an exact integer, fraction or decimal string."""
    if type(value) not in (int, str, Fraction):
        raise ValueError("use integers or quoted rational numbers")
    try:
        return Fraction(value)
    except (ValueError, ZeroDivisionError) as error:
        raise ValueError(f"invalid rational {value!r}") from error


@dataclass
class Instance:
    floors: dict[str, Fraction]
    caps: dict[str, Fraction]
    edges: list[tuple[str, str, Fraction]]


def parse(request):
    """Read each named dataset's [floor, cap] and each undirected edge's factor."""
    if not isinstance(request, dict) or set(request) != {"bounds", "edges"}:
        raise ValueError("expected an object with bounds and edges")
    if not isinstance(request["bounds"], dict) or not isinstance(request["edges"], list):
        raise ValueError("bounds must be an object and edges a list")
    floors, caps = {}, {}
    for vertex, bounds in request["bounds"].items():
        if type(vertex) is not str or not isinstance(bounds, list) or len(bounds) != 2:
            raise ValueError("each named dataset needs two bounds")
        lower, upper = map(rational, bounds)
        if not (0 <= lower <= 1 and 0 <= upper <= 1):
            raise ValueError("each bound must be a probability in [0,1]")
        floors[vertex], caps[vertex] = lower, upper
    edges = []
    for edge in request["edges"]:
        if not isinstance(edge, list) or len(edge) != 3:
            raise ValueError("each edge needs two dataset names and a factor")
        source, target, raw = edge
        if any(type(v) is not str or v not in floors for v in (source, target)):
            raise ValueError("unknown edge endpoint")
        factor = rational(raw)
        if factor < 1:
            raise ValueError("privacy factors must be at least one")
        edges.append((source, target, factor))
    return Instance(floors, caps, edges)


def solve(instance):
    """Return the least feasible mechanism and its derivation, or a floor-to-cap conflict."""
    values = instance.floors.copy()
    adjacent = {v: [] for v in values}
    for edge, (s, t, factor) in enumerate(instance.edges):
        adjacent[s].append((t, edge, factor))
        adjacent[t].append((s, edge, factor))

    queue = [(-p, v) for v, p in values.items()]
    heapify(queue)
    parent = {}
    forest = []
    while queue:
        negated, vertex = heappop(queue)
        value = -negated
        if value != values[vertex]:
            continue
        if value > instance.caps[vertex]:
            start = vertex
            path = []
            while start in parent:
                start, edge = parent[start]
                path.append(edge)
            return {"feasible": False, "start": start, "edges": path[::-1],
                    "end": vertex, "forced": str(value)}
        if vertex in parent:
            forest.append([vertex, parent[vertex][1]])
        for target, edge, factor in adjacent[vertex]:
            candidate = max(value / factor, 1 - factor * (1 - value))
            if candidate > values[target]:
                parent[target] = vertex, edge
                values[target] = candidate
                heappush(queue, (-candidate, target))

    return {"feasible": True, "probabilities": {v: str(p) for v, p in values.items()},
            "parents": forest}


if __name__ == "__main__":
    try:
        print(json.dumps(solve(parse(json.load(sys.stdin))), indent=2))
    except ValueError as error:
        sys.exit(str(error))
