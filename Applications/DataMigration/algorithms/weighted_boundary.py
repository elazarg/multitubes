"""Port distances and cheapest changed returns for finite total conversions.

An edge is (source store, target store, image, cost). Its image is indexed by
source record and its cost is a nonnegative integer, common to all records.
Stores and their records are numbered from zero. None denotes no walk.
"""

from dataclasses import dataclass
from heapq import heappop, heappush
from itertools import accumulate


@dataclass(frozen=True)
class BoundaryDistances:
    """Distances between records in port order, then record order within each port."""

    sizes: tuple[int, ...]
    rows: tuple[tuple[int | None, ...], ...]


def _store_records(offsets, store):
    if not isinstance(store, int) or not 0 <= store < len(offsets) - 1:
        raise ValueError("store out of range")
    return range(offsets[store], offsets[store + 1])


def _lift(sizes, edges):
    if any(not isinstance(size, int) or size < 0 for size in sizes):
        raise ValueError("fiber sizes must be nonnegative integers")
    offsets = tuple(accumulate(sizes, initial=0))
    outgoing = [[] for _ in range(offsets[-1])]
    for source, target, image, cost in edges:
        if not isinstance(cost, int) or cost < 0:
            raise ValueError("edge costs must be nonnegative integers")
        sources = _store_records(offsets, source)
        targets = _store_records(offsets, target)
        if len(image) != len(sources):
            raise ValueError("wrong number of entries in edge image")
        for vertex, record in zip(sources, image, strict=True):
            if not isinstance(record, int) or not 0 <= record < len(targets):
                raise ValueError("edge image out of range")
            outgoing[vertex].append((targets[record], cost))
    return offsets, outgoing


def _shortest_paths(outgoing, start):
    """Yield vertices and their finalized distances in nondecreasing distance order."""
    queue = [(0, start)]
    distances = {start: 0}
    while queue:
        distance, vertex = heappop(queue)
        if distance != distances[vertex]:
            continue
        yield vertex, distance
        for target, cost in outgoing[vertex]:
            candidate = distance + cost
            known = distances.get(target)
            if known is None or candidate < known:
                distances[target] = candidate
                heappush(queue, (candidate, target))


def summarize(sizes, edges, ports):
    """Compute the exact matrix for an ordered list of port stores."""
    offsets, outgoing = _lift(tuple(sizes), edges)
    fibers = tuple(_store_records(offsets, port) for port in ports)
    records = tuple(record for fiber in fibers for record in fiber)
    rows = []
    for source in records:
        distances = dict(_shortest_paths(outgoing, source))
        rows.append(tuple(distances.get(target) for target in records))
    return BoundaryDistances(tuple(map(len, fibers)), tuple(rows))


def glue_summary(sizes, edges, boundary, attachments):
    """Attach a boundary to context stores and return a graph for repeated queries.

    Attachments give the context store for each port in boundary order. The
    attached fibers must have matching sizes, and records match by index.
    Several ports can attach to the same context store.
    """
    offsets, outgoing = _lift(tuple(sizes), edges)
    fibers = tuple(_store_records(offsets, store) for store in attachments)
    if tuple(map(len, fibers)) != boundary.sizes:
        raise ValueError("attachments must match the boundary fiber sizes")
    records = tuple(record for fiber in fibers for record in fiber)
    for source, row in zip(records, boundary.rows, strict=True):
        for target, cost in zip(records, row, strict=True):
            if cost is not None and source != target:
                outgoing[source].append((target, cost))
    return offsets, outgoing


def cheapest_changed_return(graph, root, seed):
    """Return the least cost to reach another record at root, or None."""
    offsets, outgoing = graph
    root_records = _store_records(offsets, root)
    if not isinstance(seed, int) or not 0 <= seed < len(root_records):
        raise ValueError("seed record out of range")
    start = root_records[seed]
    return next((distance for record, distance in _shortest_paths(outgoing, start)
                 if record in root_records and record != start), None)
