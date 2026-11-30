#!/usr/bin/env python3
"""Check edge_retuning.py against the exact solver on random networks.

For random max-coupled networks of nonnegative Mobius maps with positive floors, a rational cap
x*_w <= xi met by the least fixed point, and an entry vertex v:

- the entry witness z is a lax section with z_v = U and z_w <= xi;
- for random candidate edges u -> v, including candidates exactly at the boundary F(z_u) = U,
  the test F(z_u) <= U agrees with solving the network with the edge added;
- the edges that pass, added all at once, keep the cap.

usage: python3 edge_retuning_check.py [--quick]
"""

from __future__ import annotations

import sys
import time
from fractions import Fraction
from random import Random

from edge_retuning import retune
from max_coupled_networks import INF, Mobius, Surd, compare
from strongly_polynomial_networks import Edge, Network, solve


def random_mobius(rng: Random, linear_share: float = 0.3) -> Mobius:
    while True:
        a, b, c, d = (Fraction(rng.randint(0, 6), rng.randint(1, 4)) for _ in range(4))
        if rng.random() < linear_share:
            c = Fraction(0)
        if d > 0 and a * d >= b * c:
            return Mobius.make(a, b, c, d)


def random_network(rng: Random, n: int) -> Network:
    edges = [Edge(rng.randrange(n), rng.randrange(n), random_mobius(rng), f"e{i}")
             for i in range(rng.randint(n, 2 * n + 1))]
    floors = [Fraction(rng.randint(1, 6), rng.randint(1, 3)) for _ in range(n)]
    return Network([f"x{i}" for i in range(n)], edges, floors)


def with_edges(network: Network, extra: list[Edge]) -> Network:
    return Network(network.vertices, network.edges + extra, network.floors)


def reaches(network: Network, target: int) -> list[int]:
    """The vertices with a walk to `target`, `target` included."""
    found, stack = {target}, [target]
    while stack:
        vertex = stack.pop()
        for edge in network.edges:
            if edge.target == vertex and edge.source not in found:
                found.add(edge.source)
                stack.append(edge.source)
    return sorted(found)


def is_lax(network: Network, values) -> bool:
    return all(compare(edge(values[edge.source]), values[edge.target]) <= 0
               for edge in network.edges)


def main() -> int:
    quick = "--quick" in sys.argv
    rng = Random(11)
    start = time.time()
    instances = boundary = agree = candidates = passing_sets = infinite_bounds = 0
    failures = 0
    target = 150 if quick else 600
    while instances < target:
        n = rng.randint(1, 4)
        network = random_network(rng, n)
        base = solve(network).values
        cap_vertex = rng.randrange(n)
        if base[cap_vertex] is INF or base[cap_vertex].q != 0:
            continue          # a rational cap at or above a finite rational value
        level = base[cap_vertex].p * (1 if rng.random() < 0.3 else
                                      Fraction(rng.randint(10, 30), 10))
        reaching = reaches(network, cap_vertex)
        entry = rng.choice(reaching) if rng.random() < 0.9 else rng.randrange(n)
        result = retune(network, cap_vertex, level, entry)
        instances += 1
        if result.bound is INF:
            infinite_bounds += 1
        else:
            z = result.witness
            if not (is_lax(network, z) and compare(z[entry], result.bound) == 0
                    and compare(z[cap_vertex], Surd(level)) <= 0):
                failures += 1
                print("witness check failed", network.edges, level, entry)
        passed = []
        for _ in range(4):
            source = rng.randrange(n)
            mapping = random_mobius(rng)
            if rng.random() < 0.3 and result.bound is not INF and z[source] is not INF \
                    and z[source].q == 0:
                # an affine candidate exactly on the boundary F(z_u) = U, when b >= 0
                g = Fraction(rng.randint(0, 4), rng.randint(1, 3))
                b = result.bound.p - g * z[source].p
                if b >= 0:
                    mapping = Mobius.make(g, b, 0, 1)
                    boundary += 1
            verdict = result.admits(source, mapping)
            truth_values = solve(with_edges(network, [Edge(source, entry, mapping, "new")])).values
            truth = compare(truth_values[cap_vertex], Surd(level)) <= 0
            candidates += 1
            if verdict == truth:
                agree += 1
            else:
                failures += 1
                print("disagreement", [(e.source, e.target, e.mapping) for e in network.edges],
                      network.floors, cap_vertex, level, entry, source, mapping, verdict, truth)
            if verdict:
                passed.append(Edge(source, entry, mapping, f"new{len(passed)}"))
        if len(passed) > 1:
            passing_sets += 1
            joint = solve(with_edges(network, passed)).values
            if compare(joint[cap_vertex], Surd(level)) > 0:
                failures += 1
                print("passing edges fail jointly", network.edges, passed)
    print(f"{instances} networks ({infinite_bounds} with an infinite entry bound), {candidates} "
          f"candidate edges ({boundary} on the boundary F(z_u) = U): the test agrees with the "
          f"exact solver on {agree}; {passing_sets} sets of passing edges keep the cap jointly "
          f"({time.time() - start:.1f} s).")
    print("All checks passed." if not failures else f"FAILURES: {failures}")
    return failures


if __name__ == "__main__":
    sys.exit(1 if main() else 0)
