#!/usr/bin/env python3
"""Batched parametric search for least fixed points of max-coupled Möbius networks.

For one unknown coordinate, a round batches the residual guards, then each layer
of the vertexwise minimum tournaments, then the stabilization comparisons. The
floor comparisons, when needed, form one final batch. A batch sorts its interior
critical roots and binary searches them with the existing numeric decision oracle.
This uses O(log²(2 + n + m)) oracle calls per round and at most n rounds per
positive coordinate, for n vertices and m edges. With weighted=True, a weighted
median of the active tournament roots reduces the round bound to O(log(2+n+m)).
All root ordering is exact.
"""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction
from functools import cmp_to_key

from max_coupled_networks import INF, ZERO, Infinity, Number, Surd, compare
from strongly_polynomial_networks import (IDENTITY, NEG, Bound, Edge, Fractional, Network,
                                          ParametricSearch, Solution, Stats, constant,
                                          reduce_positive, roots, sign_left_of)


SymbolicBound = Fractional | Infinity | Bound
Polynomial = tuple[Fraction, Fraction, Fraction]
Limits = tuple[Fractional | None, Fractional, Fractional | None]
RATIONAL_ZERO = Fraction(0)


def residual_limits(edge: Edge) -> Limits:
    """Cap, least output before capping, and finite asymptote test, in that order."""
    mapping = edge.mapping
    cap = constant(edge.cap) if edge.cap is not None else None
    floor = constant(max(edge.floor, mapping.b / mapping.d))
    asymptote = constant(mapping.a / mapping.c) if mapping.c > 0 and mapping.a > 0 else None
    return cap, floor, asymptote


def _difference(first: Fractional, second: Fractional) -> Polynomial:
    """Cross-product difference in descending powers of the parameter."""
    return (first.al * second.ga - second.al * first.ga,
            first.al * second.de + first.be * second.ga - second.al * first.de
            - second.be * first.ga,
            first.be * second.de - second.be * first.de)


class BatchedParametricSearch(ParametricSearch):
    """Resolve independent symbolic branches together on the current open interval."""

    def resolve_batch(self, points: set[Surd]) -> None:
        ordered = sorted((point for point in points
                          if compare(self.lo, point) < 0 and compare(point, self.hi) < 0),
                         key=cmp_to_key(compare))
        distinct: list[Surd] = []
        for point in ordered:
            if not distinct or compare(distinct[-1], point) != 0:
                distinct.append(point)

        # Search for the first yes. Queried no and yes levels become the two
        # endpoints, so there is no critical root left in the open interval.
        left, right = 0, len(distinct)
        while left < right:
            middle = (left + right) // 2
            point = distinct[middle]
            self.resolve(point)
            if self.answers[point.p, point.q, point.r]:
                right = middle
            else:
                left = middle + 1

    def sign_batch(self, pairs: Sequence[tuple[Fractional, Fractional]]) -> list[int]:
        self.stats.comparisons += len(pairs)
        polynomials: list[Polynomial] = []
        critical: set[Surd] = set()
        for first, second in pairs:
            if first == second:
                polynomials.append((RATIONAL_ZERO, RATIONAL_ZERO, RATIONAL_ZERO))
                continue
            if self.stats.track_fields:
                for value in (first, second):
                    for point in roots(RATIONAL_ZERO, value.ga, value.de):
                        if compare(self.lo, point) < 0 and compare(point, self.hi) < 0:
                            self.stats.denominator_roots_inside += 1
            # The denominators stay positive on the open interval. A residual
            # is inverted only after its target bound passes the asymptote guard.
            polynomial = _difference(first, second)
            polynomials.append(polynomial)
            critical.update(roots(*polynomial))
        self.resolve_batch(critical)
        return [sign_left_of(polynomial, self.hi) if any(polynomial) else 0
                for polynomial in polynomials]

    def residual_batch(self, bound: Sequence[SymbolicBound],
                       limits: Sequence[Limits]) -> list[SymbolicBound]:
        targets = [bound[edge.target] for edge in self.network.edges]
        signs = iter(self.sign_batch([(value, limit)
                                      for value, guards in zip(targets, limits)
                                      if isinstance(value, Fractional)
                                      for limit in guards if limit is not None]))
        candidates: list[SymbolicBound] = []
        for edge, value, (cap, _, asymptote) in zip(self.network.edges, targets, limits):
            if not isinstance(value, Fractional):
                candidates.append(value)
                continue
            cap_sign = next(signs) if cap is not None else -1
            floor_sign = next(signs)
            asymptote_sign = next(signs) if asymptote is not None else -1
            mapping = edge.mapping
            if cap_sign >= 0:
                candidates.append(INF)
            elif floor_sign < 0:
                candidates.append(NEG)
            elif mapping.a == 0 or asymptote_sign >= 0:
                candidates.append(INF)
            else:
                candidates.append(Fractional.make(
                    mapping.d * value.al - mapping.b * value.ga,
                    mapping.d * value.be - mapping.b * value.de,
                    -mapping.c * value.al + mapping.a * value.ga,
                    -mapping.c * value.be + mapping.a * value.de,
                ))
        return candidates

    def minimum_batch(self, bound: Sequence[SymbolicBound],
                      candidates: Sequence[SymbolicBound]) -> list[SymbolicBound]:
        """One balanced tournament per vertex after ruling out empty residuals."""
        groups = [[value] if isinstance(value, Fractional) else [] for value in bound]
        for edge, value in zip(self.network.edges, candidates):
            if isinstance(value, Fractional):
                groups[edge.source].append(value)
        active = [vertex for vertex, group in enumerate(groups) if len(group) > 1]
        while active:
            signs = iter(self.sign_batch([(first, second)
                                          for vertex in active
                                          for first, second in zip(groups[vertex][::2],
                                                                   groups[vertex][1::2])]))
            for vertex in active:
                group = groups[vertex]
                winners = [first if next(signs) <= 0 else second
                           for first, second in zip(group[::2], group[1::2])]
                if len(group) % 2:
                    winners.append(group[-1])
                groups[vertex] = winners
            active = [vertex for vertex in active if len(groups[vertex]) > 1]
        return [group[0] if group else INF for group in groups]

    def run(self, limits: Sequence[Limits] | None = None) -> Number:
        if limits is None:
            limits = [residual_limits(edge) for edge in self.network.edges]
        bound: list[SymbolicBound] = [INF] * len(self.network.vertices)
        bound[self.vertex] = IDENTITY
        for _ in self.network.vertices:
            candidates = self.residual_batch(bound, limits)
            if any(value is NEG for value in candidates):
                break
            new = self.minimum_batch(bound, candidates)
            if all((old is INF) == (current is INF) for old, current in zip(bound, new)):
                changes = self.sign_batch([(old, current) for old, current in zip(bound, new)
                                           if isinstance(old, Fractional)
                                           and isinstance(current, Fractional)])
                if not any(changes):
                    floors = self.sign_batch([(constant(floor), value)
                                              for floor, value in zip(self.network.floors, bound)
                                              if isinstance(value, Fractional)])
                    if all(order <= 0 for order in floors):
                        raise RuntimeError("batched parametric run answered yes on (lo, hi)")
                    break
            bound = new
        return self.hi


def _weighted_select(points: list[tuple[Surd, int]], rank: int) -> Surd:
    """Select by one-based cumulative integer weight using median-of-medians pivots."""
    key = cmp_to_key(compare)
    while len(points) > 5:
        medians = []
        for i in range(0, len(points), 5):
            group = sorted((p for p, _ in points[i:i + 5]), key=key)
            medians.append((group[len(group) // 2], 1))
        pivot = _weighted_select(medians, (len(medians) + 1) // 2)
        left, right = [], []
        below = equal = 0
        for p, w in points:
            sign = compare(p, pivot)
            if sign < 0:
                left.append((p, w))
                below += w
            elif sign > 0:
                right.append((p, w))
            else:
                equal += w
        if rank <= below:
            points = left
        elif rank <= below + equal:
            return pivot
        else:
            rank -= below + equal
            points = right
    for p, w in sorted(points, key=lambda pair: key(pair[0])):
        rank -= w
        if rank <= 0:
            return p
    raise ValueError("rank out of range")


class WeightedParametricSearch(BatchedParametricSearch):
    """Release each comparison as soon as its two operands are known."""

    def minimum_batch(self, bound: Sequence[SymbolicBound],
                      candidates: Sequence[SymbolicBound]) -> list[SymbolicBound]:
        groups = [[value] if isinstance(value, Fractional) else [] for value in bound]
        for edge, value in zip(self.network.edges, candidates, strict=True):
            if isinstance(value, Fractional):
                groups[edge.source].append(value)

        # Number leaves and then internal nodes in bottom-up order. None denotes
        # a pending comparison. Infinity leaves are omitted by giving byes.
        values: list[Fractional | None] = []
        trees = []
        finals = []
        for group in groups:
            indices = list(range(len(values), len(values) + len(group)))
            values.extend(group)
            level = 0
            while len(indices) > 1:
                parents = []
                for i in range(1, len(indices), 2):
                    parents.append(len(values))
                    trees.append((len(values), indices[i - 1], indices[i], level))
                    values.append(None)
                indices = parents + (indices[-1:] if len(indices) % 2 else [])
                level += 1
            finals.append(indices[0] if indices else None)

        highest = max((level for _, _, _, level in trees), default=0)
        pending: dict[int, tuple[Polynomial, list[Surd]]] = {}
        previous = None
        while True:
            active = []
            for index, i, j, level in trees:
                a, b = values[i], values[j]
                if values[index] is not None or a is None or b is None:
                    continue
                if index not in pending:
                    self.stats.comparisons += 1
                    poly = _difference(a, b)
                    pending[index] = (poly, roots(*poly))
                poly, cuts = pending[index]
                interior = [c for c in cuts if compare(self.lo, c) < 0 and compare(c, self.hi) < 0]
                if interior:
                    active.extend((c, 4 ** (highest - level)) for c in interior)
                else:
                    values[index] = a if sign_left_of(poly, self.hi) <= 0 else b
                    del pending[index]
            if not active:
                assert all(v is not None for v in values)
                return [values[i] if i is not None else INF for i in finals]
            total = sum(w for _, w in active)
            assert previous is None or 4 * total <= 3 * previous
            previous = total
            self.resolve(_weighted_select(active, (total + 1) // 2))


def solve_batched(network: Network, stats: Stats | None = None, *,
                  weighted: bool = False) -> Solution:
    """Compute the least fixed point with layer batches or weighted tournaments."""
    stats = stats if stats is not None else Stats()
    reduced, kept = reduce_positive(network)
    limits = [residual_limits(edge) for edge in reduced.edges]
    values: list[Number] = [ZERO] * len(network.vertices)
    search = WeightedParametricSearch if weighted else BatchedParametricSearch
    for index, vertex in enumerate(kept):
        values[vertex] = search(reduced, index, stats).run(limits)
    return Solution(values, stats)
