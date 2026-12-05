#!/usr/bin/env python3
"""Recognize projective charts that make an unclamped Mobius max-network affine, and solve in them.

A pole section assigns to each vertex a point of the projective line outside (0, oo) that every
nonconstant edge map carries to the point of its target. The pole chart -1/(x - p), or the
identity when p = oo, then makes every nonconstant edge map affine with positive slope.

- recognize finds, on each weakly connected component, the pole sections and a second real
  section, by transport along a spanning tree and the fixed points of the first nonscalar
  discrepancy.
- solve uses a second section when there is one: translated by it, every edge multiplies by a
  positive gain, and two blocks of Bellman-Ford sweeps give the least fixed point. Otherwise it
  minimizes each coordinate of the monotone two-variable inequalities by exact Fourier-Motzkin
  elimination, a reference backend that can take exponential time.

usage: python3 projective_charts.py < network.json
"""

from __future__ import annotations

import json
import sys
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction as Q

from equilibrium_sensitivity import Field, Num
from max_coupled_networks import INF, ZERO, Surd, compare
from mobius_fixed_levels import adjugate, multiply
from strongly_polynomial_networks import Network, apply_matrix, roots, show

IDENTITY = (Q(1), Q(0), Q(0), Q(1))


def project(matrix, point):
    a, b, c, d = matrix
    if point is INF:
        return INF if c == 0 else Surd(a / c)
    if c and compare(point, Surd(-d / c)) == 0:
        return INF
    return apply_matrix(a, b, c, d, point)


def admissible(point):
    return point is INF or compare(point, ZERO) <= 0


def flat_poles(frames):
    """Sweep the open positive preimage of each tree chart on the projective circle."""
    events = defaultdict(list)
    for v, (a, b, c, d) in frames.items():
        if a:
            events[-b / a].append(v)
        if c:
            events[-d / c].append(v)
    cuts = sorted(events)
    poles = []
    if all(admissible(project(f, INF)) for f in frames.values()):
        poles.append(INF)
    first = cuts[0] - 1
    bad = {v for v, f in frames.items() if not admissible(project(f, Surd(first)))}
    if not bad:
        poles.append(Surd(first))
    for i, t in enumerate(cuts):
        if len(poles) >= 2:
            break
        affected = events[t]
        if len(bad) == sum(v in bad for v in affected):
            poles.append(Surd(t))
        bad.symmetric_difference_update(affected)
        if not bad:
            right = (t + cuts[i+1]) / 2 if i+1 < len(cuts) else t + 1
            poles.append(Surd(right))
    return poles[:2]


@dataclass
class Component:
    vertices: list
    edges: list
    poles: list  # Admissible choices for the pole.
    second: dict | None  # A distinct real section; it can pass through the operating interval.


def recognize(net):
    if any(e.floor or e.cap is not None for e in net.edges):
        raise ValueError("chart recognition takes unclamped maps")
    floors = net.floors.copy()
    neighbors = [[] for _ in net.vertices]
    matrices = {}
    for i, e in enumerate(net.edges):
        m = e.mapping
        if m.a*m.d == m.b*m.c:
            floors[e.target] = max(floors[e.target], m.b / m.d)
            continue
        mat = (m.a, m.b, m.c, m.d)
        matrices[i] = mat
        neighbors[e.source].append((e.target, i, mat))
        neighbors[e.target].append((e.source, i, adjugate(mat)))
    seen = set()
    components = []
    for base in range(len(net.vertices)):
        if base in seen:
            continue
        frames = {base: IDENTITY}
        edge_ids = set()
        stack = [base]
        while stack:
            u = stack.pop()
            for v, i, mat in neighbors[u]:
                edge_ids.add(i)
                if v not in frames:
                    frames[v] = multiply(mat, frames[u])
                    stack.append(v)
        seen.update(frames)
        candidates = None
        for i in edge_ids:
            e = net.edges[i]
            loop = multiply(adjugate(frames[e.target]), multiply(matrices[i], frames[e.source]))
            a, b, c, d = loop
            if c == b == 0 and a == d:
                continue
            if candidates is None:
                candidates = roots(c, d-a, -b)
                if c == 0:
                    candidates.append(INF)
            else:
                candidates = [r for r in candidates if compare(project(loop, r), r) == 0]
        flat = candidates is None
        if flat:
            candidates = flat_poles(frames)
        sections = [{v: project(f, r) for v, f in frames.items()} for r in candidates]
        poles = [s for s in sections if all(admissible(p) for p in s.values())]
        second = None
        if poles:
            second = next((s for s in sections if compare(s[base], poles[0][base]) != 0), None)
            if flat and second is None:
                root = ZERO if poles[0][base] is INF else INF
                second = {v: project(f, root) for v, f in frames.items()}
        components.append(Component(list(frames), list(edge_ids), poles, second))
    return floors, components


def chart_data(net, floors, component):
    """Return field, poles, transformed floors (None = -infinity), upper ends and affine edges."""
    if not component.poles:
        raise ValueError("no admissible projective pole section")
    poles = component.poles[0]
    field = Field()
    matrices, lower, upper = {}, {}, {}
    for v, pole in poles.items():
        if pole is INF:
            matrices[v] = IDENTITY
            lower[v], upper[v] = field(floors[v]), None
        else:
            p = field.surd(pole)
            matrices[v] = (0, -1, 1, -p)
            lower[v] = None if p == floors[v] else -1 / (field(floors[v]) - p)
            upper[v] = field(0)
    affine = []
    for i in component.edges:
        e = net.edges[i]
        m = e.mapping
        a, b, c, d = multiply(matrices[e.target],
                              multiply((m.a, m.b, m.c, m.d), adjugate(matrices[e.source])))
        assert c == 0
        g, h = a / d, b / d
        assert g > 0
        affine.append((e.source, e.target, g, h))
    return field, poles, lower, upper, affine


def scalar_key(value):
    return tuple(sorted(value.terms.items())) if isinstance(value, Num) else ((0, value),)


def simplify(rows):
    """Retain the strongest right-hand side for each normalized left-hand side."""
    table = {}
    for co, rhs in rows:
        co = {i: a for i, a in co.items() if a != 0}
        if not co:
            if rhs < 0:
                return None
            continue
        scale = co[min(co)]
        if scale < 0:
            scale = -scale
        co = {i: a / scale for i, a in co.items()}
        rhs = rhs / scale
        key = tuple(sorted((i, scalar_key(a)) for i, a in co.items()))
        if key not in table or rhs < table[key][1]:
            table[key] = (co, rhs)
    return list(table.values())


def eliminate(rows, v):
    """Project a simplified weak linear system onto the coordinates other than v."""
    plus, minus, kept = [], [], []
    for co, rhs in rows:
        a = co.get(v, 0)
        if a == 0:
            kept.append((co, rhs))
        else:
            part = ({j: c / a for j, c in co.items() if j != v}, rhs / a)
            (plus if a > 0 else minus).append(part)
    for p, b in plus:
        for q, d in minus:
            kept.append(({j: p.get(j, 0) - q.get(j, 0) for j in p.keys() | q.keys()}, b - d))
    return simplify(kept)


def project_min(rows, target, vertices):
    """Reference Fourier-Motzkin backend. None means finite infeasibility."""
    rows = simplify(rows)
    for v in vertices:
        if v == target or rows is None:
            continue
        rows = eliminate(rows, v)
    if rows is None:
        return None
    lo = max(b / co[target] for co, b in rows if co[target] < 0)
    if any(co[target] > 0 and co[target]*lo > b for co, b in rows):
        return None
    return lo


def closure(seeds, adjacency):
    found = set(seeds)
    stack = list(found)
    while stack:
        for v in adjacency[stack.pop()]:
            if v not in found:
                found.add(v)
                stack.append(v)
    return found


def as_surd(x):
    if not isinstance(x, Num):
        if not isinstance(x, (int, Q)):
            raise TypeError(f"inexact value {x!r}")
        return Surd(Q(x))
    assert len(x.field.radicands) <= 1
    rad = x.field.radicands[0] if x.field.radicands else Q(0)
    return Surd.make(x.terms.get(0, Q(0)), x.terms.get(1, Q(0)), rad)


def in_chart(field, pole, point):
    if pole is INF:
        return field.surd(point)
    if point is INF:
        return field(0)
    return -1 / (field.surd(point) - field.surd(pole))


def max_times(floors, edges):
    """Signed maximum-times recursion. None denotes negative infinity, INF positive infinity."""
    def less(a, b):
        if a is None or b is INF:
            return a is not b
        if a is INF or b is None:
            return False
        return a < b

    def step(values):
        nxt = values.copy()
        for u, v, gain, _ in edges:
            x = values[u]
            if x is not None:
                y = INF if x is INF else gain*x
                if less(nxt[v], y):
                    nxt[v] = y
        return nxt

    labels = floors.copy()
    for _ in range(1, len(labels)):
        labels = step(labels)
    extra = step(labels)
    for v, y in extra.items():
        if less(labels[v], y):
            labels[v] = INF if y is INF or y > 0 else 0
    for _ in range(1, len(labels)):
        labels = step(labels)
    return labels


def from_chart(field, pole, y):
    if y is None:
        return ZERO
    if pole is INF:
        return INF if y is INF else as_surd(y)
    assert y is not INF
    return INF if y == 0 else as_surd(field.surd(pole) - 1 / y)


def solve(net, *, use_second=True):
    floors, components = recognize(net)
    values = [ZERO] * len(net.vertices)
    for component in components:
        field, poles, lower, upper, edges = chart_data(net, floors, component)
        if use_second and component.second is not None:
            centers = {v: in_chart(field, poles[v], component.second[v]) for v in poles}
            seeds = {v: x - centers[v] if x is not None else None for v, x in lower.items()}
            for u, v, g, h in edges:
                assert g*centers[u] + h == centers[v]
            for v, z in max_times(seeds, edges).items():
                y = z if z is None or z is INF else z + centers[v]
                values[v] = from_chart(field, poles[v], y)
            continue
        incoming, outgoing = defaultdict(list), defaultdict(list)
        for u, v, _, _ in edges:
            incoming[v].append(u)
            outgoing[u].append(v)
        active = closure((v for v, x in lower.items() if x is not None), outgoing)
        for target in active:
            ancestors = closure([target], incoming) & active
            rows = []
            for v in ancestors:
                if lower[v] is not None:
                    rows.append(({v: Q(-1)}, -lower[v]))
                if upper[v] is not None:
                    rows.append(({v: Q(1)}, upper[v]))
            for u, v, g, h in edges:
                if u in ancestors and v in ancestors:
                    co = {u: g}
                    co[v] = co.get(v, Q(0)) - 1
                    rows.append((co, -h))
            y = project_min(rows, target, ancestors)
            if y is None:
                assert poles[target] is INF
                values[target] = INF
            else:
                values[target] = from_chart(field, poles[target], y)
    return values


if __name__ == "__main__":
    print(json.dumps([show(x) for x in solve(Network.from_json(json.load(sys.stdin)))]))
