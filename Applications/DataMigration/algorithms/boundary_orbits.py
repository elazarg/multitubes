"""Experimental two-port summaries and direct baselines for finite record orbits.

Local vertices 0 and 1 are ports. An edge slot carries a total map of range(d).
Parts share vertices only through their ports. Global port 0 is the query root.
"""

from dataclasses import dataclass

from round_trip_audit import _components, _graph


@dataclass(frozen=True)
class Shape:
    size: int
    slots: tuple


@dataclass(frozen=True)
class Piece:
    shape: Shape
    labels: tuple
    ports: tuple


def compile_plan(shape):
    """Record the possible bypasses when eliminating local vertices in numeric order."""
    active = set(shape.slots)
    stages = []
    for pivot in range(2, shape.size):
        incoming = sorted(u for u, v in active if v == pivot and u != pivot)
        outgoing = sorted(v for u, v in active if u == pivot and v != pivot)
        stages.append((pivot, incoming, outgoing))
        active = {(u, v) for u, v in active if u != pivot and v != pivot}
        active.update((u, v) for u in incoming for v in outgoing)
    return stages


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def compose(first, second):
    """Relational composition in walk order, with one integer mask per source."""
    rows = []
    for mask in first:
        result = 0
        for intermediate in members(mask):
            result |= second[intermediate]
        rows.append(result)
    return rows


def closure(rows):
    """Reflexive transitive closure on the records over one vertex."""
    result = [targets | (1 << x) for x, targets in enumerate(rows)]
    for x, targets in enumerate(result):
        for source, mask in enumerate(result):
            if mask & (1 << x):
                result[source] |= targets
    return result


def specialize(shape, labels, stages, d):
    relations = {}
    for slot, label in zip(shape.slots, labels, strict=True):
        rows = relations.setdefault(slot, [0] * d)
        for x, y in enumerate(label):
            rows[x] |= 1 << y
    for pivot, incoming, outgoing in stages:
        loops = relations.get((pivot, pivot))
        repeat = closure(loops) if loops is not None else None
        for u in incoming:
            prefix = relations[u, pivot]
            if repeat is not None:
                prefix = compose(prefix, repeat)
            for v in outgoing:
                bypass = compose(prefix, relations[pivot, v])
                rows = relations.setdefault((u, v), [0] * d)
                for x, mask in enumerate(bypass):
                    rows[x] |= mask
    return {(u, v): rows for (u, v), rows in relations.items() if u < 2 and v < 2}


def search_plan(shape):
    outgoing = [[] for _ in range(shape.size)]
    for slot, (u, v) in enumerate(shape.slots):
        outgoing[u].append((v, slot))
    return outgoing


def search_summary(shape, labels, outgoing, d):
    """Traverse from each port record, ending a segment on the first port contact."""
    relations = {}
    for port in range(2):
        for seed in range(d):
            seen = [0] * shape.size
            stack = [(port, seed)]
            while stack:
                u, x = stack.pop()
                for v, slot in outgoing[u]:
                    y = labels[slot][x]
                    bit = 1 << y
                    if v < 2:
                        rows = relations.get((port, v))
                        if rows is None:
                            rows = [0] * d
                            relations[port, v] = rows
                        rows[seed] |= bit
                    elif not seen[v] & bit:
                        seen[v] |= bit
                        stack.append((v, y))
    return relations


def direct_graph(pieces, nports):
    """Keep edge functions so a single query expands only the records it visits."""
    arcs = [[] for _ in range(nports)]
    for piece in pieces:
        offset = len(arcs)
        arcs.extend([] for _ in range(piece.shape.size - 2))
        vertices = (*piece.ports, *range(offset, len(arcs)))
        for (u, v), label in zip(piece.shape.slots, piece.labels, strict=True):
            arcs[vertices[u]].append((vertices[v], label))
    return arcs


def summary_graph(pieces, nports, d, *, cache_labels, search=False):
    arcs = [[] for _ in range(nports)]
    plans = {}
    values = {}
    evaluations = 0
    plan_for = search_plan if search else compile_plan
    evaluate = search_summary if search else specialize
    for piece in pieces:
        shape = piece.shape
        if shape not in plans:
            plans[shape] = plan_for(shape)
        key = (shape, piece.labels)
        summary = values.get(key) if cache_labels else None
        if summary is None:
            evaluations += 1
            summary = evaluate(shape, piece.labels, plans[shape], d)
            if cache_labels:
                values[key] = summary
        for (u, v), rows in summary.items():
            arcs[piece.ports[u]].append((piece.ports[v], rows))
    return arcs, len(plans), evaluations


def direct_orbit(arcs, seed):
    seen = [0] * len(arcs)
    seen[0] = 1 << seed
    stack = [(0, seed)]
    while stack:
        vertex, x = stack.pop()
        for target, label in arcs[vertex]:
            y = label[x]
            if not seen[target] & (1 << y):
                seen[target] |= 1 << y
                stack.append((target, y))
    return seen[0]


def summary_orbit(arcs, seed):
    seen = [0] * len(arcs)
    seen[0] = 1 << seed
    stack = [(0, seed)]
    while stack:
        vertex, x = stack.pop()
        for target, rows in arcs[vertex]:
            fresh = rows[x] & ~seen[target]
            if fresh:
                seen[target] |= fresh
                stack.extend((target, y) for y in members(fresh))
    return seen[0]


def all_root_orbits(arcs, d):
    """Project reachability on the condensation of the entire lifted graph to the root."""
    edges = ((u * d + x, v * d + y)
             for u, outgoing in enumerate(arcs) for v, label in outgoing
             for x, y in enumerate(label))
    forward, reverse = _graph(len(arcs) * d, edges)
    belongs, roots = _components(forward, reverse)
    successors = [set() for _ in roots]
    for vertex, outgoing in enumerate(forward):
        source = belongs[vertex]
        for target, _ in outgoing:
            dest = belongs[target]
            if source != dest:
                # The audit's Kosaraju traversal numbers SCCs in topological order.
                assert source < dest
                successors[source].add(dest)
    masks = [0] * len(roots)
    for x in range(d):
        masks[belongs[x]] |= 1 << x
    for source in reversed(range(len(roots))):
        for dest in successors[source]:
            masks[source] |= masks[dest]
    return [masks[belongs[x]] for x in range(d)]
