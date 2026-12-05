#!/usr/bin/env python3
"""Find a rational lax section for continuous nondecreasing piecewise-affine maps on R.

Run with a JSON graph on stdin. The accompanying note gives the format, the breakpoint
algorithm and its bound on calls to an ordinary two-variable linear feasibility solver.
"""

from bisect import bisect_right
from dataclasses import dataclass
from fractions import Fraction as Q
import json
import sys

from projective_charts import eliminate, simplify


@dataclass(frozen=True)
class Edge:
    source: int
    target: int
    knots: tuple[Q, ...]
    lines: tuple[tuple[Q, Q], ...]

    def __post_init__(self):
        if len(self.lines) != len(self.knots) + 1:
            raise ValueError("expected one affine line per interval")
        if any(a >= b for a, b in zip(self.knots, self.knots[1:])):
            raise ValueError("knots must be strictly increasing")
        if any(a < 0 for a, _ in self.lines):
            raise ValueError("slopes must be nonnegative")
        for t, (a, b), (c, d) in zip(self.knots, self.lines, self.lines[1:]):
            if a*t + b != c*t + d:
                raise ValueError(f"pieces disagree at {t}")

    def value(self, x):
        a, b = self.lines[bisect_right(self.knots, x)]
        return a*x + b


def affine_row(edge, line):
    """a*x_source + b <= x_target, collecting both coefficients at a loop."""
    a, b = line
    co = {edge.source: Q(a)}
    co[edge.target] = co.get(edge.target, 0) - Q(1)
    return co, -Q(b)


def affine_witness(n, rows):
    """Exact reference oracle. Back-substitution permits unbounded intervals on either side."""
    stages = []
    rows = simplify(rows)
    for v in range(n):
        if rows is None:
            return None
        stages.append([(co, b) for co, b in rows if v in co])
        rows = eliminate(rows, v)
    if rows is None:
        return None
    point = [Q(0)] * n
    for v in reversed(range(n)):
        lower, upper = [], []
        for co, b in stages[v]:
            residual = b - sum(a * point[j] for j, a in co.items() if j != v)
            (lower if co[v] < 0 else upper).append(residual / co[v])
        if lower:
            point[v] = max(lower)
        elif upper:
            point[v] = min(upper)
    return point


def capped_feasible(box, incoming, upper, mandatory, query):
    """A target outside mandatory may violate an incoming row only at its finite cap."""
    required = set(mandatory)
    while True:
        rows = box + [row for v in required for row in incoming[v]]
        if query(rows) is None:
            return False
        for v, cap in enumerate(upper):
            if v in required:
                continue
            # The box already imposes x_v <= cap.
            if query(rows + [({v: Q(-1)}, -cap)]) is None:
                required.add(v)
                break
        else:
            # Each optional target can attain its cap. The maximum of the witnesses
            # attains them simultaneously and still satisfies the mandatory rows.
            return True


def solve(n, edges, oracle=affine_witness):
    """Return a rational section or None. The oracle solves weak monotone TVPI on all of Q."""
    if n < 0:
        raise ValueError("negative vertex count")
    edges = tuple(edges)
    knots = [set() for _ in range(n)]
    for e in edges:
        if not (0 <= e.source < n and 0 <= e.target < n):
            raise ValueError("vertex index out of range")
        knots[e.source].update(e.knots)
    knots = [sorted(ts) for ts in knots]
    cell = [0] * n

    def query(rows):
        return oracle(n, rows)

    while True:
        lower = [ts[i-1] if i else None for ts, i in zip(knots, cell)]
        upper = [ts[i] if i < len(ts) else None for ts, i in zip(knots, cell)]
        box = [({v: Q(-1)}, -lo) for v, lo in enumerate(lower) if lo is not None]
        box.extend(({v: Q(1)}, hi) for v, hi in enumerate(upper) if hi is not None)
        incoming = [[] for _ in range(n)]
        for e in edges:
            lo = lower[e.source]
            i = 0 if lo is None else bisect_right(e.knots, lo)
            incoming[e.target].append(affine_row(e, e.lines[i]))
        point = query(box + [row for rows in incoming for row in rows])
        if point is not None:
            return point
        mandatory = {v for v, hi in enumerate(upper) if hi is None}
        if len(mandatory) == n:
            return None
        for v in range(n):
            if v in mandatory:
                continue
            if not capped_feasible(box, incoming, upper, mandatory | {v}, query):
                cell[v] += 1
                break
        else:
            raise AssertionError("the minimum of the cap witnesses must solve the box")


def main():
    data = json.load(sys.stdin, parse_float=Q)
    edges = [Edge(e["source"], e["target"], tuple(map(Q, e["knots"])),
                  tuple((Q(a), Q(b)) for a, b in e["lines"])) for e in data["edges"]]
    point = solve(data["vertices"], edges)
    print(json.dumps(None if point is None else [str(x) for x in point]))


if __name__ == "__main__":
    main()
