"""Differential checks and timings for the two-port orbit experiment."""

import argparse
import random
import sys
import tracemalloc
from itertools import product
from statistics import median
from time import perf_counter

from boundary_orbits import (
    Piece, Shape, all_root_orbits, compile_plan, direct_graph, direct_orbit, search_plan,
    search_summary, specialize, summary_graph, summary_orbit,
)


def check_instance(pieces, nports, d):
    arcs = direct_graph(pieces, nports)
    expected = [direct_orbit(arcs, x) for x in range(d)]
    assert expected == all_root_orbits(arcs, d)
    for piece in pieces:
        shape = piece.shape
        local = search_summary(shape, piece.labels, search_plan(shape), d)
        assert local == specialize(shape, piece.labels, compile_plan(shape), d)
    for cache, search in ((False, False), (True, False), (True, True)):
        reduced, _, _ = summary_graph(pieces, nports, d, cache_labels=cache, search=search)
        assert expected == [summary_orbit(reduced, x) for x in range(d)]
    return expected


def check():
    flip, identity = (1, 0), (0, 1)
    # A sheet swap only becomes a return by going through a different piece.
    shape = Shape(3, ((0, 2), (2, 1)))
    one = Piece(shape, (identity, flip), (0, 1))
    two = Piece(shape, (identity, identity), (1, 0))
    assert check_instance([one], 2, 2) == [1, 2]
    assert check_instance([one, two], 2, 2) == [3, 3]
    # A return into an absorbing record distinguishes forward reachability from SCC equality.
    reset = Piece(Shape(2, ((0, 0),)), ((0, 0),), (0, 1))
    assert check_instance([reset], 2, 2) == [1, 3]

    rng = random.Random(817)
    for _ in range(500):
        nports = rng.randint(1, 6)
        d = rng.randint(1, 7)
        pieces = []
        for _ in range(rng.randint(0, 9)):
            n = rng.randint(2, 7)
            slots = tuple((rng.randrange(n), rng.randrange(n)) for _ in range(rng.randrange(18)))
            labels = tuple(tuple(rng.randrange(d) for _ in range(d)) for _ in slots)
            ports = (rng.randrange(nports), rng.randrange(nports))
            pieces.append(Piece(Shape(n, slots), labels, ports))
        check_instance(pieces, nports, d)
    print("Matched all seed orbits on 3 targeted and 500 random assemblies.")


def check_probes():
    # All three parallel total maps on a three-record fiber, including duplicate slots.
    d = 3
    maps = list(product(range(d), repeat=d))
    tables = {tuple(sum(1 << y for y in {label[x] for label in labels}) for x in range(d))
              for labels in product(maps, repeat=d)}
    assert len(tables) == (2**d - 1)**d
    # The root has exactly two records. Only the tested output writes 1 there.
    checks = 0
    for rows in tables:
        # Realize each row on exactly d total edges, padding it by its first target.
        choices = [[y for y in range(d) if mask & (1 << y)] for mask in rows]
        labels = [tuple(row[i % len(row)] for row in choices) for i in range(d)]
        for x in range(d):
            for y in range(d):
                arcs = [[(1, (x, x))], [(2, label) for label in labels],
                        [(0, tuple(int(z == y) for z in range(d)))]]
                assert (direct_orbit(arcs, 0) == 3) == bool(rows[x] & (1 << y))
                checks += 1
    print(f"Distinguished all {len(tables)} two-port tables with {checks} root probes.")


def summary_counts(pieces, d):
    distinct = set()
    for piece in pieces:
        rows = specialize(piece.shape, piece.labels, compile_plan(piece.shape), d)
        distinct.add(tuple(sorted((ports, tuple(masks)) for ports, masks in rows.items())))
    return len(distinct)


def workload(count, d, distinct, band):
    # Bidirectional corridors with two loops and parallel forward slots.
    chain = (0, 2, 3, 4, 5, 6, 7, 1)
    forward = tuple(zip(chain, chain[1:]))
    slots = forward + tuple((v, u) for u, v in forward) + ((3, 3), (5, 5), (4, 5))
    rng = random.Random(34017)
    assert d % band == 0
    labels = []
    for _ in range(distinct):
        # Records come in bands. Each map can merge records within a band.
        labels.append(tuple(tuple(x - x % band + rng.randrange(band)
                                  for x in range(d)) for _ in slots))
    # Materialize separate equal tuples, so dictionary lookup pays structural comparison.
    return [Piece(Shape(8, tuple((u, v) for u, v in slots)),
                  tuple(tuple(y for y in label) for label in labels[i % distinct]),
                  (i, (i + 1) % count)) for i in range(count)]


def run_method(name, pieces, count, d):
    start = perf_counter()
    if name in ('direct', 'scc'):
        arcs = direct_graph(pieces, count)
        if name == 'scc':
            masks = all_root_orbits(arcs, d)
            query = masks.__getitem__
        else:
            query = lambda x: direct_orbit(arcs, x)
    else:
        arcs, _, _ = summary_graph(pieces, count, d, cache_labels=(name != 'plan'),
                                   search=(name == 'local'))
        query = lambda x: summary_orbit(arcs, x)
    built = perf_counter()
    first = query(0)
    once = perf_counter()
    answers = [query(x) for x in range(d)]
    end = perf_counter()
    assert answers[0] == first
    return answers, (built - start, once - built, end - once)


def benchmark(repeats):
    print(sys.version.split()[0], "medians of", repeats, "runs in ms; peak traced KiB")
    print("pieces d band label_sets evaluations method build one_seed all_seeds peak_KiB")
    cases = [(8, 4, 1), (8, 4, 48), (32, 4, 1), (32, 4, 48), (32, 32, 1), (32, 32, 48)]
    count = 48
    for d, band, distinct in cases:
        pieces = workload(count, d, distinct, band)
        expected = check_instance(pieces, count, d)
        print("distinct first-contact tables:", summary_counts(pieces, d))
        for name in ('direct', 'scc', 'plan', 'labels', 'local'):
            timings = []
            for _ in range(repeats):
                answers, times = run_method(name, pieces, count, d)
                assert answers == expected
                timings.append(times)
            tracemalloc.start()
            run_method(name, pieces, count, d)
            _, peak = tracemalloc.get_traced_memory()
            tracemalloc.stop()
            evaluations = '-'
            if name in ('plan', 'labels', 'local'):
                _, plans, evaluations = summary_graph(
                    pieces, count, d, cache_labels=name != 'plan', search=name == 'local')
                assert plans == 1
            numbers = ' '.join(f'{1000 * median(ts):.4f}' for ts in zip(*timings))
            print(count, d, band, distinct, evaluations, name, numbers, round(peak / 1024))


def reuse_sweep(repeats):
    print("48 pieces, 32 records, bands of 4; cold time for all seeds in ms")
    print("label_sets direct local_cache")
    for distinct in (1, 2, 4, 8, 12, 16, 24, 48):
        pieces = workload(48, 32, distinct, 4)
        times = {'direct': [], 'local': []}
        for _ in range(repeats):
            expected = None
            for name in times:
                answers, (build, _, all_seeds) = run_method(name, pieces, 48, 32)
                if expected is not None:
                    assert answers == expected
                expected = answers
                times[name].append(1000 * (build + all_seeds))
        print(distinct, *(f'{median(ts):.2f}' for ts in times.values()))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bench', action='store_true')
    parser.add_argument('--repeats', type=int, default=7)
    args = parser.parse_args()
    check()
    check_probes()
    if args.bench:
        benchmark(args.repeats)
        reuse_sweep(args.repeats)
