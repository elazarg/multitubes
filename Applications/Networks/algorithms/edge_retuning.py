#!/usr/bin/env python3
"""Which new edges into one vertex keep a cap on the least fixed point.

The network is max-coupled with clamped nonnegative Mobius edge maps and positive floors, as in
strongly_polynomial_networks.py, and its least fixed point x* meets the cap x*_w <= xi. For an
entry vertex v:

1. Backward relaxation from the cap gives the entry bound U, the largest value at v of a lax
   section between the floors and the cap.
2. One solve with the floor at v raised to U gives the entry witness z.
3. A candidate edge u -> v with a nondecreasing subhomogeneous map F keeps the cap exactly when
   F(z_u) <= U, and z witnesses every passing candidate at once.

The criterion is exists_cappedLaxMajorant_iff in Maths/Networks/EdgeRetuning.lean.
"""

from __future__ import annotations

import json
import sys
from dataclasses import dataclass
from fractions import Fraction
from typing import Any

from max_coupled_networks import INF, Mobius, Number, Surd, compare
from strongly_polynomial_networks import NEG, Edge, Network, compare_extended, solve


def entry_bound(network: Network, cap_vertex: int, cap_level: Number, entry: int) -> Number:
    """U: the value at `entry` of the greatest family below the cap closed under residuals.

    This is the backward relaxation of the decision oracle; it stabilizes within n rounds
    because the least fixed point meets the cap.
    """
    n = len(network.vertices)
    bound: list[Any] = [INF] * n
    bound[cap_vertex] = cap_level
    for _ in range(n + 1):
        new = list(bound)
        for edge in network.edges:
            candidate = edge.residual(bound[edge.target])
            if compare_extended(candidate, new[edge.source]) < 0:
                new[edge.source] = candidate
        if any(value is NEG for value in new):
            raise ValueError("the least fixed point does not meet the cap")
        if all(compare_extended(x, y) == 0 for x, y in zip(new, bound)):
            return bound[entry]
        bound = new
    raise ValueError("the least fixed point does not meet the cap")


@dataclass(frozen=True, slots=True)
class Retuning:
    bound: Number          # U
    witness: list[Number]  # z, the least fixed point with the floor at the entry raised to U

    def admits(self, source: int, mapping: Mobius) -> bool:
        """Does the candidate edge source -> entry with this map keep the cap?"""
        if self.bound is INF:
            return True
        return compare(mapping(self.witness[source]), self.bound) <= 0


def retune(network: Network, cap_vertex: int, cap_level: Fraction, entry: int) -> Retuning:
    """The entry bound and witness for a rational cap. Residuals of nonnegative Mobius maps send
    rationals to rationals, so the entry bound is rational or infinite."""
    if any(floor <= 0 for floor in network.floors):
        raise ValueError("every floor must be positive")
    bound = entry_bound(network, cap_vertex, Surd(Fraction(cap_level)), entry)
    if bound is INF:
        return Retuning(INF, [])
    assert bound.q == 0, "a rational cap gives a rational entry bound"
    floors = list(network.floors)
    floors[entry] = max(floors[entry], bound.p)
    return Retuning(bound, solve(Network(network.vertices, network.edges, floors)).values)


def demo() -> dict[str, Any]:
    """Floors 1, a base edge v -> u with map t/2 + 1, and the cap x*_v <= 10."""
    network = Network(["v", "u"], [Edge(0, 1, Mobius.make(1, 2, 0, 2), "base")],
                      [Fraction(1), Fraction(1)])
    result = retune(network, 0, Fraction(10), 0)
    return {"entry bound U": str(result.bound),
            "witness z": {name: str(value) for name, value in zip(network.vertices,
                                                                  result.witness)},
            "affine feedback u -> v, F(t) = g t + b, is admissible iff": "6 g + b <= 10"}


if __name__ == "__main__":
    json.dump(demo(), sys.stdout, indent=2)
    print()
