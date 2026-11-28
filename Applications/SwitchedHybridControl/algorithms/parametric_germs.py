"""One-sided Taylor germs of a parametric max-closure in one pass over jets.

A network has vertices 0..n-1, optional seeds sigma_v(theta) and edges u -> v
carrying maps f_e(x, theta) = P_e(x, theta) / Q_e(x, theta) with exact rational
coefficients. The closure value is

    z_v(theta) = sup over walks P from a seeded vertex to v of f_P(sigma(theta), theta).

A jet of order k on the right of theta0 is the tuple (c_0, ..., c_k) with
z(theta0 + h) = sum c_j h^j + o(h^k) as h decreases to 0. Jets are pushed through
edges by truncated power-series composition (the chain rule / Faa di Bruno) and
compared lexicographically, largest first. The left germ is the right germ of
theta -> z(theta0 - theta): coefficient j is negated for odd j, which amounts to
the alternating order (c_0, -c_1, c_2, -c_3, ...).

The pass returns the lexicographic supremum over walks of the composed jets. It
equals the one-sided germ of z only under the hypotheses of parametric-germs.md:
monotone edge maps and a finite family of walks attaining z on a one-sided
neighbourhood (for instance an acyclic network, or cycles that are
non-improving on that neighbourhood). Neither termination of the pass nor
non-improvement of the jets certifies those hypotheses.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
from heapq import heappop, heappush
from math import comb, factorial
from typing import Mapping, Sequence

Jet = tuple[Fraction, ...]
Series = list[Fraction]


class NotSuperiorError(ValueError):
    """An edge strictly improved a jet during a Dijkstra scan."""


class NonTerminationError(RuntimeError):
    """Label correction still improved a jet after the permitted rounds."""


def _fractions(poly: Mapping) -> dict:
    return {key: Fraction(value) for key, value in poly.items() if value}


class RationalMap:
    """f(x, theta) = num / den, polynomials given as {(x_power, theta_power): coeff}."""

    def __init__(self, num: Mapping[tuple[int, int], object],
                 den: Mapping[tuple[int, int], object] | None = None):
        self.num = _fractions(num)
        self.den = {(0, 0): Fraction(1)} if den is None else _fractions(den)
        if not self.den:
            raise ValueError("zero denominator")


@dataclass(frozen=True)
class Edge:
    tail: int
    head: int
    map: RationalMap


@dataclass
class Network:
    size: int
    edges: Sequence[Edge]
    seeds: Mapping[int, Mapping[int, object]]  # vertex -> {theta_power: coeff}


@dataclass
class Germs:
    """Labels of a pass.

    ``coefficients[v]`` holds c_j with z_v(theta) = sum c_j (theta - theta0)^j
    + o(|theta - theta0|^k) on the requested side, or None if v is unreached.
    ``edge[v]`` is the last edge of a walk attaining the label (None at a seed).
    """

    side: str
    order: int
    coefficients: list[Jet | None]
    edge: list[int | None]
    scans: int = 0
    rounds: int = 0
    notes: list[str] = field(default_factory=list)

    def derivatives(self, vertex: int) -> tuple[Fraction, ...] | None:
        """One-sided derivatives z^(j)(theta0 +/-) for j = 0..order."""
        jet = self.coefficients[vertex]
        if jet is None:
            return None
        return tuple(factorial(j) * c for j, c in enumerate(jet))


# ---------------------------------------------------------------- series


def _mul(a: Series, b: Series) -> Series:
    size = len(a)
    out = [Fraction(0)] * size
    for i, ai in enumerate(a):
        if ai:
            for j in range(size - i):
                out[i + j] += ai * b[j]
    return out


def _div(a: Series, b: Series) -> Series:
    if b[0] == 0:
        raise ValueError("edge-map denominator vanishes at the base point")
    out: Series = []
    for n in range(len(a)):
        acc = a[n] - sum(b[i] * out[n - i] for i in range(1, n + 1))
        out.append(acc / b[0])
    return out


def _local(poly_theta: Mapping[int, Fraction], theta0: Fraction, sign: int,
           size: int) -> Series:
    """Coefficients in h of p(theta0 + sign*h), truncated to `size` terms."""
    out = [Fraction(0)] * size
    for power, coeff in poly_theta.items():
        for r in range(min(power, size - 1) + 1):
            out[r] += coeff * comb(power, r) * theta0 ** (power - r) * sign ** r
    return out


class _LocalMap:
    def __init__(self, fmap: RationalMap, theta0: Fraction, sign: int, size: int):
        self.num = self._by_x(fmap.num, theta0, sign, size)
        self.den = self._by_x(fmap.den, theta0, sign, size)
        self.size = size

    @staticmethod
    def _by_x(poly, theta0, sign, size) -> list[Series]:
        degree = max(i for i, _ in poly)
        rows: list[dict[int, Fraction]] = [{} for _ in range(degree + 1)]
        for (i, j), coeff in poly.items():
            rows[i][j] = rows[i].get(j, Fraction(0)) + coeff
        return [_local(row, theta0, sign, size) for row in rows]

    def _horner(self, rows: list[Series], x: Series) -> Series:
        acc = list(rows[-1])
        for row in reversed(rows[:-1]):
            acc = [s + t for s, t in zip(_mul(acc, x), row)]
        return acc

    def __call__(self, x: Series) -> Series:
        return _div(self._horner(self.num, x), self._horner(self.den, x))


# ---------------------------------------------------------------- passes


def germs(network: Network, order: int, theta0: object = 0, side: str = "right",
          method: str = "label-correcting", max_rounds: int | None = None) -> Germs:
    """Run one pass on jets of the given order.

    method = "topological" (acyclic networks), "dijkstra" (every edge map
    non-improving on the one-sided neighbourhood; a strictly improving jet raises
    NotSuperiorError), or "label-correcting" (Bellman-Ford rounds; raises
    NonTerminationError if round `max_rounds`, default n, still improves).
    """
    if side not in ("right", "left"):
        raise ValueError("side must be 'right' or 'left'")
    sign = 1 if side == "right" else -1
    theta0 = Fraction(theta0)
    size = order + 1
    maps = [_LocalMap(e.map, theta0, sign, size) for e in network.edges]
    label: list[Series | None] = [None] * network.size
    for v, poly in network.seeds.items():
        label[v] = _local(_fractions(poly), theta0, sign, size)
    pred: list[int | None] = [None] * network.size
    result = Germs(side, order, [], pred)

    def relax(index: int) -> bool:
        edge = network.edges[index]
        source = label[edge.tail]
        if source is None:
            return False
        result.scans += 1
        image = maps[index](source)
        current = label[edge.head]
        if current is None or image > current:
            label[edge.head] = image
            pred[edge.head] = index
            return True
        return False

    if method == "topological":
        for index in _topological_edges(network):
            relax(index)
    elif method == "dijkstra":
        _dijkstra(network, maps, label, pred, result)
    elif method == "label-correcting":
        limit = network.size if max_rounds is None else max_rounds
        for round_number in range(1, limit + 1):
            result.rounds = round_number
            changed = False
            for index in range(len(network.edges)):
                changed |= relax(index)
            if not changed:
                break
        else:
            raise NonTerminationError(
                f"jets still improving after {limit} rounds: a cycle improves a jet")
    else:
        raise ValueError(f"unknown method {method!r}")

    result.coefficients = [
        None if jet is None else tuple(c * sign ** j for j, c in enumerate(jet))
        for jet in label]
    return result


def _topological_edges(network: Network) -> list[int]:
    indegree = [0] * network.size
    out: list[list[int]] = [[] for _ in range(network.size)]
    for index, edge in enumerate(network.edges):
        indegree[edge.head] += 1
        out[edge.tail].append(index)
    stack = [v for v in range(network.size) if indegree[v] == 0]
    order: list[int] = []
    while stack:
        v = stack.pop()
        for index in out[v]:
            order.append(index)
            head = network.edges[index].head
            indegree[head] -= 1
            if indegree[head] == 0:
                stack.append(head)
    if len(order) != len(network.edges):
        raise ValueError("network has a cycle; use dijkstra or label-correcting")
    return order


def _dijkstra(network, maps, label, pred, result) -> None:
    out: list[list[int]] = [[] for _ in range(network.size)]
    for index, edge in enumerate(network.edges):
        out[edge.tail].append(index)
    heap: list = []
    tick = 0
    for v, jet in enumerate(label):
        if jet is not None:
            heappush(heap, (tuple(-c for c in jet), tick, v))
            tick += 1
    done = [False] * network.size
    while heap:
        key, _, u = heappop(heap)
        if done[u] or tuple(-c for c in key) != tuple(label[u]):
            continue
        done[u] = True
        for index in out[u]:
            result.scans += 1
            image = maps[index](label[u])
            if image > label[u]:
                raise NotSuperiorError(f"edge {index} strictly improves the jet at {u}")
            head = network.edges[index].head
            if done[head]:
                continue
            if label[head] is None or image > label[head]:
                label[head] = image
                pred[head] = index
                heappush(heap, (tuple(-c for c in image), tick, head))
                tick += 1


def witness(network: Network, result: Germs, vertex: int) -> list[int] | None:
    """Edges of a walk whose composed jet is the label at `vertex`."""
    if result.coefficients[vertex] is None:
        return None
    path: list[int] = []
    seen = set()
    while result.edge[vertex] is not None:
        if vertex in seen:  # a tight cycle of equal jets cannot be stored strictly
            raise AssertionError("predecessor cycle")
        seen.add(vertex)
        index = result.edge[vertex]
        path.append(index)
        vertex = network.edges[index].tail
    return list(reversed(path))


# ---------------------------------------------------------------- examples


def affine(gain: Mapping[int, object], bias: Mapping[int, object]) -> RationalMap:
    """x -> gain(theta) x + bias(theta)."""
    num = {(1, j): c for j, c in gain.items()}
    num.update({(0, j): c for j, c in bias.items()})
    return RationalMap(num)


def example() -> None:
    """Three tied branches into one vertex, resolved at second order."""
    # Seed theta at vertex 0. Branches 0->1 by x + theta^2, 0->2 by x/(1 - theta)
    # and 0->3 by 2x - theta + theta^2 give theta + theta^2 + O(theta^3) each; the
    # identity edges 1,2,3 -> 4 merge them. Only the cubic term separates them.
    ident = affine({0: 1}, {})
    net = Network(5, [
        Edge(0, 1, affine({0: 1}, {2: 1})),
        Edge(0, 2, RationalMap({(1, 0): 1}, {(0, 0): 1, (0, 1): -1})),
        Edge(0, 3, affine({0: 2}, {1: -1, 2: 1})),
        Edge(1, 4, ident), Edge(2, 4, ident), Edge(3, 4, ident),
    ], {0: {1: 1}})
    for side in ("right", "left"):
        result = germs(net, 3, 0, side, "topological")
        branch = witness(net, result, 4)
        print(f"{side:5} germ at vertex 4: derivatives "
              f"{[str(d) for d in result.derivatives(4)]} via edges {branch}")
    # A tight loop whose improvement is invisible below order 3 (see the note).
    loop = Network(1, [Edge(0, 0, RationalMap(
        {(1, 0): 1, (0, 3): 1, (1, 2): -3, (2, 1): 3, (3, 0): -1}))], {0: {}})
    print("loop x + (theta - x)^3, order 1: pass returns",
          [str(c) for c in germs(loop, 1).coefficients[0]],
          "but z(theta) = max(theta, 0) has right slope 1")
    try:
        germs(loop, 3)
    except NonTerminationError as err:
        print("order 3:", err)


if __name__ == "__main__":
    example()
