"""Check weighted boundary composition against direct all-pairs distances."""

from itertools import product
from random import Random

from weighted_boundary import cheapest_changed_return, glue_summary, summarize


def direct_distances(sizes, edges, identifications=()):
    """Floyd–Warshall on store/record pairs, with explicit zero-cost identifications."""
    records = [(store, record) for store, size in enumerate(sizes) for record in range(size)]
    distances = {record: {record: 0} for record in records}

    def add_distance(source, target, cost):
        best = distances[source].get(target)
        if best is None or cost < best:
            distances[source][target] = cost

    for source, target, image, cost in edges:
        for record, output in enumerate(image):
            add_distance((source, record), (target, output), cost)
    for first, second in identifications:
        for record in range(sizes[first]):
            add_distance((first, record), (second, record), 0)
            add_distance((second, record), (first, record), 0)
    for middle in records:
        suffixes = tuple(distances[middle].items())
        for source in records:
            prefix = distances[source].get(middle)
            if prefix is not None:
                for target, suffix in suffixes:
                    add_distance(source, target, prefix + suffix)
    return distances


def check_instance(piece, ports, context, attachments):
    sizes, edges = piece
    context_sizes, context_edges = context
    boundary = summarize(sizes, edges, ports)
    local = direct_distances(sizes, edges)
    ports_records = [(port, record) for port in ports for record in range(sizes[port])]
    assert boundary.rows == tuple(tuple(local[a].get(b) for b in ports_records)
                                  for a in ports_records)

    offset = len(context_sizes)
    placed = tuple((u + offset, v + offset, image, cost) for u, v, image, cost in edges)
    identified = tuple((store, port + offset)
                       for store, port in zip(attachments, ports, strict=True))
    direct = direct_distances(context_sizes + sizes, context_edges + placed, identified)
    reduced = glue_summary(context_sizes, context_edges, boundary, attachments)
    answers = {}
    for root, size in enumerate(context_sizes):
        for seed in range(size):
            expected = min((cost for (store, record), cost in direct[root, seed].items()
                            if store == root and record != seed), default=None)
            actual = cheapest_changed_return(reduced, root, seed)
            assert actual == expected, (piece, ports, context, attachments, root, seed,
                                        actual, expected)
            answers[root, seed] = actual
    return answers


def probe_context(sizes, first, second, x, y):
    """Build the cost-zero test of the distance from (first, x) to (second, y)."""
    edges = ((0, first + 1, (x, x), 0),
             (second + 1, 0, tuple(int(z == y) for z in range(sizes[second])), 0))
    return (2, *sizes), edges


def check_examples():
    assert check_instance(((), ()), (), ((2,), ()), ())[0, 0] is None
    assert check_instance(((), ()), (), ((2,), ((0, 0, (1, 1), 0),)), ())[0, 0] == 0

    cost = 10**400
    direct = (2, 2), ((0, 1, (1, 0), cost), (0, 1, (1, 0), cost + 1))
    via_private = (2, 2, 2), ((0, 2, (0, 1), 7), (2, 1, (1, 0), cost - 7))
    assert summarize(*direct, (0, 1)) == summarize(*via_private, (0, 1))
    context = probe_context((2, 2), 0, 1, 0, 1)
    for piece in (direct, via_private):
        assert check_instance(piece, (0, 1), context, (1, 2))[0, 0] == cost
        miss = probe_context((2, 2), 0, 1, 0, 0)
        assert check_instance(piece, (0, 1), miss, (1, 2))[0, 0] is None

    piece = (3, 3), ((0, 1, (0, 1, 2), 2),)
    sizes, edges = probe_context((3, 3), 0, 1, 0, 2)
    context = sizes, (*edges, (2, 1, (1, 2, 2), 1))
    assert check_instance(piece, (0, 1), context, (1, 2))[0, 0] == 8

    piece = (2, 2), ((0, 1, (1, 0), 5),)
    assert check_instance(piece, (0, 1), ((2,), ()), (0, 0))[0, 0] == 5
    context = (2, 2), ((1, 0, (1, 1), 3),)
    assert check_instance(((2,), ()), (0, 0), context, (0, 1))[0, 0] == 3
    print("Matched targeted cases with repeated excursions, identified ports, and cost 10^400.")


def random_edges(rng, sizes):
    endpoints = [(u, v) for u, source_size in enumerate(sizes)
                 for v, target_size in enumerate(sizes) if not source_size or target_size]
    if not endpoints:
        return ()
    edges = []
    for _ in range(rng.randrange(22)):
        u, v = rng.choice(endpoints)
        image = tuple(rng.randrange(sizes[v]) for _ in range(sizes[u]))
        edges.append((u, v, image, rng.choice((0, 0, rng.randrange(10)))))
    return tuple(edges)


def check_random():
    rng = Random(817)
    for _ in range(500):
        sizes = tuple(rng.randrange(5) for _ in range(rng.randrange(1, 6)))
        ports = tuple(rng.randrange(len(sizes)) for _ in range(rng.randrange(6)))
        context_sizes = [2] + [rng.randrange(5) for _ in range(rng.randrange(5))]
        attachments = []
        for port in ports:
            matching = [store for store, size in enumerate(context_sizes) if size == sizes[port]]
            if matching and rng.randrange(2):
                attachments.append(rng.choice(matching))
            else:
                attachments.append(len(context_sizes))
                context_sizes.append(sizes[port])
        piece = sizes, random_edges(rng, sizes)
        context = tuple(context_sizes), random_edges(rng, context_sizes)
        check_instance(piece, ports, context, tuple(attachments))
    print("Matched both port distances and all context seed costs on 500 seeded random assemblies.")


def check_counting_family():
    size, max_cost = 2, 2
    sizes = (size, size + 1)
    pairs = tuple(product(range(size), repeat=2))
    observed = set()
    for costs in product(range(max_cost + 1), repeat=len(pairs)):
        edges = tuple((0, 1, tuple(j if x == i else size for x in range(size)), cost)
                      for (i, j), cost in zip(pairs, costs, strict=True))
        observations = []
        for i, j in pairs:
            context = probe_context(sizes, 0, 1, i, j)
            observations.append(check_instance((sizes, edges), (0, 1), context, (1, 2))[0, 0])
        assert tuple(observations) == costs
        observed.add(tuple(observations))
    expected = (max_cost + 1) ** (size * size)
    assert len(observed) == expected
    print(f"Distinguished {expected} cost tables with {expected * len(pairs)} two-record probes.")


if __name__ == '__main__':
    check_examples()
    check_random()
    check_counting_family()
