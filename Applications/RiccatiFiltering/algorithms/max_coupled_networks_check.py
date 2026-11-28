#!/usr/bin/env python3
"""Check exact max-coupled fixed points against value iteration and exact substitution.

The checker re-implements quadratic-surd arithmetic: ordering comes from 80-digit decimals
and equality from an exact squaring identity, independently of the solver's comparisons.
"""

from collections import Counter
from decimal import Decimal, getcontext
from fractions import Fraction as F
from math import isqrt
from random import Random

from max_coupled_networks import (INF, Edge, Mobius, Network, decide_uniqueness, edge_map,
                                  solve)


getcontext().prec = 80
TOLERANCE = Decimal(10) ** -50


def dec(value):
    return Decimal(value.numerator) / Decimal(value.denominator)


def approx(value):
    if value is INF:
        return Decimal("Infinity")
    return dec(value.p) + dec(value.q) * dec(value.r).sqrt()


def square_root(value):
    top, bottom = value.numerator, value.denominator
    a, b = isqrt(top), isqrt(bottom)
    return F(a, b) if a * a == top and b * b == bottom else None


def exactly_equal(first, second):
    """Exact test of p1 + q1 sqrt(r1) == p2 + q2 sqrt(r2), given close decimals."""
    if first is INF or second is INF:
        return first is second
    if abs(approx(first) - approx(second)) > TOLERANCE:
        return False
    u = first.p - second.p
    constant = u * u + first.q ** 2 * first.r - second.q ** 2 * second.r
    linear = 2 * u * first.q
    root = square_root(first.r)
    return constant + linear * root == 0 if root is not None else constant == linear == 0


class Value:
    """p + q sqrt(r), as a plain triple for the checker's own arithmetic."""

    __slots__ = ("p", "q", "r")

    def __init__(self, p, q=F(0), r=F(0)):
        self.p, self.q, self.r = F(p), F(q), F(r)


def apply(coefficients, value):
    a, b, c, d = coefficients
    if value is INF:
        if c > 0:
            return Value(a / c)
        return INF if a > 0 else Value(b / d)
    # (a x + b)/(c x + d) with x = p + q sqrt(r): multiply by the conjugate denominator.
    n0, n1 = a * value.p + b, a * value.q
    d0, d1 = c * value.p + d, c * value.q
    norm = d0 * d0 - d1 * d1 * value.r
    if norm == 0:  # Only when sqrt(r) is rational.
        root = square_root(value.r)
        x = value.p + value.q * root
        return Value((a * x + b) / (c * x + d))
    return Value((n0 * d0 - n1 * d1 * value.r) / norm, (n1 * d0 - n0 * d1) / norm, value.r)


def coefficients(edge):
    m = edge.mapping
    return (m.a, m.b, m.c, m.d)


def check_fixed_point(network, values):
    """Exact substitution: values == max(floor, max_e T_e(values)) at every vertex."""
    for vertex, incoming in enumerate(network.incoming):
        candidates = [Value(network.floors[vertex])]
        candidates += [apply(coefficients(network.edges[i]), values[network.edges[i].source])
                       for i in incoming]
        target = values[vertex]
        if target is INF:
            assert any(c is INF for c in candidates), (vertex, "infinite without source")
            continue
        assert all(c is not INF and approx(c) <= approx(target) + TOLERANCE
                   for c in candidates), (vertex, "a candidate exceeds the value")
        assert any(exactly_equal(c, target) for c in candidates), (vertex, "no tight option")


def decimal_bellman(network, values):
    out = []
    for vertex, incoming in enumerate(network.incoming):
        best = dec(network.floors[vertex])
        for index in incoming:
            a, b, c, d = (dec(x) for x in coefficients(network.edges[index]))
            x = values[network.edges[index].source]
            if x.is_infinite():
                image = a / c if c > 0 else x if a > 0 else b / d
            else:
                image = (a * x + b) / (c * x + d)
            best = max(best, image)
        out.append(best)
    return out


def iterate(network, start, rounds):
    """Return the iterate after convergence or `rounds` steps, and the one halfway.

    On convergence both returned vectors are the final iterate.
    """
    current, halfway = start, start
    for step in range(rounds):
        nxt = decimal_bellman(network, current)
        change = max((abs(x - y) / max(Decimal(1), abs(x)) for x, y in zip(nxt, current)
                      if x.is_finite()), default=Decimal(0))
        current = nxt
        if step == rounds // 2:
            halfway = current
        if change < Decimal(10) ** -60:
            return current, current
    return current, halfway


def check_against_iteration(network, values):
    """Iterates from the floors stay below the claim; divergent claims keep growing.

    Finite values downstream of a divergent vertex converge only sublinearly, so they are
    compared with the iteration that starts with the divergent vertices at infinity.
    """
    floors = [dec(f) for f in network.floors]
    low, halfway = iterate(network, floors, 4000)
    for vertex, value in enumerate(values):
        if value is INF:
            assert low[vertex] - halfway[vertex] > Decimal("0.001"), (vertex, "not diverging")
        else:
            assert low[vertex] <= approx(value) + TOLERANCE, (vertex, "iterate above the claim")
    if any(value is INF for value in values):
        start = [Decimal("Infinity") if v is INF else f for v, f in zip(values, floors)]
        low, _ = iterate(network, start, 4000)
    for vertex, value in enumerate(values):
        if value is not INF:
            target = approx(value)
            assert target - low[vertex] < Decimal(10) ** -30 * max(1, target), (
                vertex, "iteration from the floors does not reach the claim", low, values)


def check_from_above(network, values):
    """When B maps a large box into itself, the iteration from its top reaches x*.

    A closed walk whose holonomy is tangent to the identity at 0, such as x/(x + 1),
    converges from above only sublinearly; such runs are skipped, not passed.
    """
    top = [Decimal(10) ** 8] * len(values)
    if any(x > t for x, t in zip(decimal_bellman(network, top), top)):
        return False
    if any(approx(v) > top[0] for v in values):
        return False
    high, halfway = iterate(network, top, 4000)
    if high is not halfway:
        return False
    for vertex, value in enumerate(values):
        assert abs(high[vertex] - approx(value)) < Decimal(10) ** -25 * max(1, approx(value)), (
            vertex, "iteration from above stops at another fixed point")
    return True


def check_instance(network, counts):
    solution = solve(network)
    values = solution.values
    check_fixed_point(network, values)
    for floor, value in zip(network.floors, values):
        assert value is INF or approx(value) >= dec(floor) - TOLERANCE
    check_against_iteration(network, values)
    verdict = decide_uniqueness(network, solution)
    counts[verdict.status] += 1
    counts["iterations " + str(min(solution.iterations, 5))] += 1
    if verdict.status == "no finite fixed point":
        assert any(v is INF for v in values)
    elif verdict.status == "not unique":
        witness = verdict.witness
        assert all(w is not INF for w in witness)
        check_fixed_point(network, witness)
        assert all(approx(w) >= approx(v) - TOLERANCE for w, v in zip(witness, values))
        assert any(not exactly_equal(w, v) for w, v in zip(witness, values))
    else:
        counts["unique, checked from above"] += check_from_above(network, values)
    return solution, verdict


def mobius(a, b, c, d):
    return Mobius.make(a, b, c, d)


def network_of(n, arcs, floors=None):
    edges = [Edge(s, t, m if isinstance(m, Mobius) else mobius(*m), f"e{i}")
             for i, (s, t, m) in enumerate(arcs)]
    return Network([f"v{i}" for i in range(n)], edges,
                   [F(x) for x in (floors or [0] * n)])


def test_examples():
    counts = Counter()
    # Beverton-Holt patch with no stocking: extinction is least, establishment is another.
    bh = edge_map({"beverton_holt": [3, 2, 0]})
    solution, verdict = check_instance(network_of(1, [(0, 0, bh)]), counts)
    assert approx(solution.values[0]) == 0 and verdict.status == "not unique"
    assert approx(verdict.witness[0]) == 4  # M (R - 1)
    # The same patch with a floor: the fixed point is unique.
    solution, verdict = check_instance(network_of(1, [(0, 0, bh)], [F(1, 2)]), counts)
    assert approx(solution.values[0]) == 4 and verdict.status == "unique"
    # Identity holonomy 2x then x/2: a continuum of fixed points above the floors.
    solution, verdict = check_instance(network_of(2, [(0, 1, (2, 0, 0, 1)),
                                                      (1, 0, (1, 0, 0, 2))], [1, 0]), counts)
    assert [approx(v) for v in solution.values] == [1, 2] and verdict.status == "not unique"
    # Divergent outage loop; an observation edge downstream saturates at its noise level.
    net = network_of(3, [(0, 0, edge_map({"riccati": [1, F(1, 4), None]})),
                         (0, 1, edge_map({"riccati": [2, 1, 3]})),
                         (1, 2, (2, 0, 0, 1))])
    solution, verdict = check_instance(net, counts)
    assert solution.values[0] is INF and approx(solution.values[1]) == 3
    assert approx(solution.values[2]) == 6
    assert verdict.status == "no finite fixed point"
    # h(0) = 0 with a positive fixed point, but any positive seed diverges downstream.
    net = network_of(2, [(0, 0, (2, 0, 1, 1)), (0, 1, (1, 0, 0, 1)), (1, 1, (2, 0, 0, 1))])
    solution, verdict = check_instance(net, counts)
    assert verdict.status == "unique" and all(approx(v) == 0 for v in solution.values)
    # Irrational cycle value: x -> (x + 1)/(x + 2) followed by x -> 2x + 1.
    net = network_of(2, [(0, 1, (1, 1, 1, 2)), (1, 0, (2, 1, 0, 1))])
    solution, verdict = check_instance(net, counts)
    assert solution.values[0].q != 0 and verdict.status == "unique"
    # A two-step improvement: the second policy forms a new closed walk.
    net = network_of(3, [(0, 1, (1, 1, 0, 1)), (1, 2, (1, 0, 1, 1)), (2, 0, (3, 0, 0, 1)),
                         (2, 2, (1, 0, 0, 2))], [1, 0, 0])
    check_instance(net, counts)


GRID = (F(0), F(1, 2), F(1), F(2), F(3))


def random_map(random):
    kind = random.choice(["general", "general", "zero-preserving", "zero-preserving",
                          "linear", "affine", "riccati", "beverton-holt", "constant", "zero"])
    if kind == "general":
        while True:
            a, b, c = (random.choice(GRID) for _ in range(3))
            d = random.choice(GRID[1:])
            if a * d >= b * c:
                return mobius(a, b, c, d)
    if kind == "zero-preserving":
        return mobius(random.choice(GRID[1:]), 0, random.choice(GRID[:3]),
                      random.choice(GRID[1:4]))
    if kind == "linear":
        return mobius(random.choice([F(1, 2), F(2, 3), F(1), F(3, 2), F(2)]), 0, 0, 1)
    if kind == "affine":
        return mobius(random.choice([F(1, 2), F(1), F(3, 2)]), random.choice([F(1, 4), 1]),
                      0, 1)
    if kind == "riccati":
        return edge_map({"riccati": [random.choice([F(1, 2), 1, 2]),
                                     random.choice([0, F(1, 2), 1]),
                                     random.choice([None, F(1, 2), 1, 2])]})
    if kind == "beverton-holt":
        return edge_map({"beverton_holt": [random.choice([F(1, 2), F(3, 2), 2, 3]),
                                           random.choice([1, 2, 5]),
                                           random.choice([0, 0, F(1, 2)])]})
    if kind == "constant":
        return random.choice([mobius(0, random.choice(GRID[1:]), 0, 1), mobius(2, 1, 4, 2)])
    return mobius(0, 0, 0, 1)


def random_network(random, largest):
    n = random.randint(1, largest)
    arcs = []
    for target in range(n):
        for _ in range(random.choice([0, 1, 1, 2, 2, 3])):
            arcs.append((random.randrange(n), target, random_map(random)))
    floors = [random.choice([0, 0, F(1, 3), 1, 2]) if random.random() < 0.5 else 0
              for _ in range(n)]
    return network_of(n, arcs, floors)


def main():
    test_examples()
    counts = Counter()
    random = Random(70451)
    instances = 0
    for largest, count in ((6, 600), (12, 150)):
        for _ in range(count):
            check_instance(random_network(random, largest), counts)
            instances += 1
    summary = ", ".join(f"{key}: {counts[key]}" for key in
                        ("unique", "unique, checked from above", "not unique",
                         "no finite fixed point"))
    iterations = ", ".join(f"{k}: {counts['iterations ' + str(k)]}" for k in range(6))
    print(f"Verified {instances} random networks ({summary}).")
    print(f"Policy improvements per network (5 means 5 or more): {iterations}.")


if __name__ == "__main__":
    main()
