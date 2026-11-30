#!/usr/bin/env python3
"""Least fixed points of clamped Mobius max-networks by forward selection of closed-walk thresholds.

The network is that of strongly_polynomial_networks.py. After the positivity reduction, each
vertex b gets the seed max(floor_b, theta_b), where theta_b is the largest threshold of a closed
walk at b of length at most n; n - 1 forward relaxations from the seeds give x*.

- best_walk is the numeric primitive: from level t at b, n synchronous forward rounds return the
  best value H_b(t) that comes back to b and a closed walk attaining it.
- maximum_cycle_threshold finds theta_b by comparing path maps in batches and jumping to the
  threshold of each improving walk, with O(n (n + m) log(2 + n + m)) operations per layer.
- greedy_cycle_threshold jumps on the maximizing walk at the current level, with
  O(M^6 log^4(2M)) jumps per vertex, M = n(n + m), and O(M^5 log^4(2M)) or O(nL) for unclamped
  maps with L-bit data.
- solve(..., witnesses=True) also returns, at each positive vertex, a floor or a simple cycle
  whose threshold seeds a simple path attaining the value.

usage: python3 lasso_selection.py [--greedy] < network.json
"""

from __future__ import annotations

import json
import math
import sys
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cmp_to_key

from max_coupled_networks import INF, ZERO, Mobius, Number, Surd, compare
from strongly_polynomial_networks import Network, reduce_positive, roots, show
from strongly_polynomial_networks import sign_left_of, threshold

ID = Mobius.make(1, 0, 0, 1)


def difference(f, g):
    return (f.a*g.c - g.a*f.c, f.a*g.d + f.b*g.c - g.a*f.d - g.b*f.c,
            f.b*g.d - g.b*f.d)


def constant(value):
    return Mobius.make(0, value, 0, 1)


@dataclass(frozen=True)
class Walk:
    raw: Mobius = ID
    low: Surd = ZERO
    high: Number = INF
    previous: Walk | None = None
    edge: int | None = None

    def extend(self, index, e):
        return Walk(e.mapping.after(self.raw), e(self.low), e(self.high), self, index)

    def pieces(self):
        # Bounds are images of rational endpoints.
        result = [self.raw, constant(self.low.p)]
        if self.high is not INF:
            result.append(constant(self.high.p))
        return result

    def left_piece(self, point):
        raw, low, *high = self.pieces()
        if sign_left_of(difference(raw, low), point) < 0:
            return low
        if high and sign_left_of(difference(raw, high[0]), point) > 0:
            return high[0]
        return raw

    def level(self):
        key = cmp_to_key(compare)
        return min(self.high, max(self.low, threshold(self.raw), key=key), key=key)

    def indices(self):
        result = []
        step = self
        while step.previous is not None:
            result.append(step.edge)
            step = step.previous
        return result[::-1]


def crossings(f, g):
    # Include internal clamp switches as well as intersections between active formulas.
    pieces = f.pieces() + g.pieces()
    result = []
    for i, h in enumerate(pieces):
        for k in pieces[:i]:
            result.extend(roots(*difference(h, k)))
    return result


def best_walk(net, base, point):
    """Numeric finite-horizon DP; missing labels represent unreachable vertices."""
    labels = [None] * len(net.vertices)
    labels[base] = (point, Walk())
    for _ in net.vertices:
        updated = labels.copy()
        for i, e in enumerate(net.edges):
            old = labels[e.source]
            if old is None:
                continue
            value = e(old[0])
            incumbent = updated[e.target]
            if incumbent is None or compare(value, incumbent[0]) > 0:
                updated[e.target] = (value, old[1].extend(i, e))
        labels = updated
    return labels[base]


def maximum_cycle_threshold(net, base):
    """Return a closed walk maximizing its threshold among walks of length at most n."""
    lower, upper = ZERO, INF
    labels = [None] * len(net.vertices)
    labels[base] = Walk()
    for _ in net.vertices:
        groups = [[w] if w is not None else [] for w in labels]
        for i, e in enumerate(net.edges):
            if labels[e.source] is not None:
                groups[e.target].append(labels[e.source].extend(i, e))
        while any(len(group) > 1 for group in groups):
            pairs = [(v, a, b, crossings(a, b)) for v, group in enumerate(groups)
                     for a, b in zip(group[::2], group[1::2])]
            next_groups = [group[-1:] if len(group) % 2 else [] for group in groups]
            needed = (len(pairs) + 1) // 2
            while True:
                ambiguous = []
                critical = []
                for v, a, b, levels in pairs:
                    inside = [r for r in levels if compare(lower, r) < 0 and compare(r, upper) < 0]
                    if inside:
                        ambiguous.append((v, a, b, inside))
                        critical.extend(inside)
                    else:
                        sign = sign_left_of(difference(a.left_piece(upper), b.left_piece(upper)),
                                            upper)
                        next_groups[v].append(a if sign >= 0 else b)
                if len(ambiguous) < needed or not ambiguous:
                    for v, a, b, _ in ambiguous:
                        next_groups[v].extend((a, b))
                    break
                critical.sort(key=cmp_to_key(compare))
                pivot = critical[len(critical)//2]
                value, walk = best_walk(net, base, pivot)
                if compare(value, pivot) <= 0:
                    upper = pivot
                else:
                    jump = walk.level()
                    if jump is INF or compare(best_walk(net, base, jump)[0], jump) <= 0:
                        return walk
                    lower = jump
                pairs = ambiguous
            groups = next_groups
        labels = [group[0] if group else None for group in groups]
    return labels[base]


def start_level(net):
    """A level below every positive threshold of a closed walk of length at most n.

    J bounds the cleared integer entries of the edge matrices and the numerators and
    denominators of the finite clamp endpoints. A walk endpoint is the image of a clamp
    endpoint, 0 or infinity under a raw suffix, so a positive one is at least 1/D0 with
    D0 = (2J)^(n+1). A positive raw threshold is (a-d)/c >= 1/D0 when b = 0, and for b > 0 the
    raw map exceeds the identity at x0 = 1/(4 D0 + 2).
    """
    height = 2
    for e in net.edges:
        entries = (e.mapping.a, e.mapping.b, e.mapping.c, e.mapping.d)
        denom = math.lcm(*(v.denominator for v in entries))
        height = max(height, *(abs(int(v * denom)) for v in entries))
        for bound in (e.floor, e.cap):
            if bound is not None:
                height = max(height, bound.numerator, bound.denominator)
    return Surd(Q(1, 4 * (2*height)**(len(net.vertices) + 1) + 2))


def greedy_cycle_threshold(net, base):
    """Jump to the threshold of a walk maximizing the return at the current level."""
    point = start_level(net)
    last = Walk()
    while True:
        value, walk = best_walk(net, base, point)
        if compare(value, point) <= 0:
            return last
        last = walk
        point = walk.level()
        if point is INF:
            return last


def trace(net, edges):
    walk = Walk()
    for i in edges:
        walk = walk.extend(i, net.edges[i])
    return walk


def propagate(net, edges, initial):
    value = initial
    for i in edges:
        value = net.edges[i](value)
    return value


def last_loop(net, edges):
    if not edges:
        return None
    seen = {net.edges[edges[-1]].target: len(edges)}
    for i in reversed(range(len(edges))):
        v = net.edges[edges[i]].source
        if v in seen:
            return i, seen[v]
        seen[v] = i
    return None


def simple_witness(net, base, closed, tail):
    """A floor or simple-cycle threshold, followed by a simple path in the reduced graph."""
    if closed:
        level = trace(net, closed).level()
        while True:
            i, j = last_loop(net, closed)
            short = closed[:i] + closed[j:]
            shortened = trace(net, short)
            # Above the diagonal immediately to the left of the winning threshold.
            if sign_left_of(difference(shortened.left_piece(level), ID), level) > 0:
                closed = short
                continue
            tail = closed[j:] + tail
            closed = closed[i:j]
            base = net.edges[closed[0]].source
            break
    seed = trace(net, closed).level() if closed else Surd(net.floors[base])
    target_value = propagate(net, tail, seed)
    while (repeat := last_loop(net, tail)) is not None:
        i, j = repeat
        short = tail[:i] + tail[j:]
        if compare(propagate(net, short, seed), target_value) >= 0:
            tail = short
        else:
            closed = tail[i:j]
            base = net.edges[closed[0]].source
            tail = tail[j:]
            seed = trace(net, closed).level()
            break
    assert compare(propagate(net, tail, seed), target_value) == 0
    return base, closed, tail


def solve(net, *, greedy=False, witnesses=False):
    """x*; with witnesses, also (reduced network, original indices, one certificate per vertex).

    A certificate (base, cycle, path) is a floor at base (cycle empty) or the threshold of a
    simple cycle at base, carried along a simple path to the vertex.
    """
    reduced, kept = reduce_positive(net)
    choose = greedy_cycle_threshold if greedy else maximum_cycle_threshold
    walks = [choose(reduced, b) for b in range(len(kept))]
    values = [max(Surd(f), w.level(), key=cmp_to_key(compare))
              for f, w in zip(reduced.floors, walks)]
    parents = []
    for _ in range(1, len(kept)):
        updated = values.copy()
        layer = [None] * len(kept)
        for i, e in enumerate(reduced.edges):
            y = e(values[e.source])
            if compare(y, updated[e.target]) > 0:
                updated[e.target], layer[e.target] = y, i
        values = updated
        if witnesses:
            parents.append(layer)
    result = [ZERO] * len(net.vertices)
    for v, x in zip(kept, values):
        result[v] = x
    if not witnesses:
        return result
    certificates = []
    for target in range(len(kept)):
        b, tail = target, []
        for layer in reversed(parents):
            i = layer[b]
            if i is not None:
                tail.append(i)
                b = reduced.edges[i].source
        seeded = compare(walks[b].level(), Surd(reduced.floors[b])) > 0
        closed = walks[b].indices() if seeded else []
        certificates.append(simple_witness(reduced, b, closed, tail[::-1]))
    return result, (reduced, kept, certificates)


if __name__ == "__main__":
    network = Network.from_json(json.load(sys.stdin))
    print(json.dumps([show(x) for x in solve(network, greedy="--greedy" in sys.argv)]))
