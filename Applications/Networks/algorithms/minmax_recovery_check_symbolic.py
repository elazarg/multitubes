#!/usr/bin/env python3
"""Exact witnesses that joint one-sided affine constraints leave every option possible."""

from dataclasses import replace
from fractions import Fraction as F

from minmax_recovery_check_propagation import (
    bellman, check_strong_connectivity, propagation_network,
)

SIDES = (("X", "Y"), ("Y", "X"))


def node(side, vertex):
    """Use the propagation network's original labels on side X."""
    return vertex if side == "X" else f"Y.{vertex}"


def doubled_network(gain, length):
    base, base_maximizing = propagation_network(gain, length)
    options, maximizing = {}, set()
    for own, other in SIDES:
        for vertex, row in base.items():
            options[node(own, vertex)] = [
                edge if edge.source is None else replace(edge, source=node(own, edge.source))
                for edge in row
            ]
        maximizing.update(node(own, vertex) for vertex in base_maximizing)
        for i in range(1, length + 1):
            z, p, r = (options[node(own, f"{prefix}{i}")] for prefix in ("z", "p", "r"))
            z[1] = replace(z[1], gain=F(1, 2))
            p[1] = replace(p[1], source=node(other, f"z{i}"))
            r[1] = replace(r[1], gain=F(16))
        last_r = options[node(own, f"r{length}")]
        last_r[0] = replace(last_r[0], source=node(other, f"z{length}"))
        last_r[2] = replace(last_r[2], gain=F(8))
        last_r[3] = replace(last_r[3], gain=F(8))
        b, c = (options[node(own, name)] for name in ("b", "c"))
        b[1] = replace(b[1], source=node(other, f"z{length - 1}"))
        c[0] = replace(c[0], source=node(other, f"z{length - 1}"))
    units = {node(own, v): F(gain)**(length if v in ("b", "c") else int(v[1:]))
             for own, _ in SIDES for v in base}
    return options, maximizing, units


def profile(length, *, z, r, p, terminal):
    """Give one normalized value per family of coordinates on both sides."""
    point = {}
    for side, _ in SIDES:
        point.update({node(side, f"z{i}"): F(z) for i in range(length + 1)})
        point.update({node(side, f"p{i}"): F(p) for i in range(length + 1)})
        point.update({node(side, f"r{i}"): F(r) for i in range(1, length + 1)})
        point[node(side, "b")] = point[node(side, "c")] = F(terminal)
    return point


def set_tail(point, side, prefix, first, length, value):
    for i in range(first, length + 1):
        point[node(side, f"{prefix}{i}")] = value


def witness_profiles(length):
    """Yield normalized witnesses for all options past the first in their row."""
    small = profile(length, z=F(1, 4), r=F(1, 4), p=F(1, 8), terminal=F(1, 8))
    large = profile(length, z=3, r=3, p=F(1, 4), terminal=F(1, 2))
    for side, _ in SIDES:
        large[node(side, "z0")] = F(1)
        large[node(side, "p0")] = F(1, 8)

    for own, other in SIDES:
        yield node(own, "z0"), 1, small
        yield node(own, "z0"), 2, large
        yield node(own, "p0"), 1, small

        for i in range(1, length + 1):
            point = small.copy()
            set_tail(point, own, "z", i - 1, length, F(1))
            if i == 1:
                set_tail(point, own, "r", 1, length, F(1))
                point[node(other, f"z{length}")] = F(1)
            yield node(own, f"p{i}"), 1, point

            point = small.copy()
            set_tail(point, own, "z", i, length, F(3, 4))
            set_tail(point, own, "r", i, length, F(3, 4))
            point[node(other, f"z{length}")] = F(3, 4)
            yield node(own, f"z{i}"), 1, point

            point = large.copy()
            set_tail(point, own, "r", 1, i, F(1))
            point[node(own, f"p{i}")] = F(1, 8)
            yield node(own, f"r{i}"), 1, point

        for i, terminal in enumerate(("b", "c"), start=2):
            point = large.copy()
            set_tail(point, own, "r", 1, length, F(1))
            point[node(own, terminal)] = F(1, 8)
            yield node(own, f"r{length}"), i, point

        point = small.copy()
        point[node(own, f"z{length}")] = F(1)
        yield node(own, "b"), 1, point

        point = small.copy()
        set_tail(point, other, "z", length - 1, length, F(1))
        yield node(own, "c"), 1, point


def physical_point(normalized, units):
    return {vertex: normalized[vertex] * unit for vertex, unit in units.items()}


def check_one_sided(options, maximizing, units, solution, point, label):
    for v, row in options.items():
        assert units[v] / 8 <= point[v] <= solution[v], (label, v, point[v])
        values = [edge.value(point) for edge in row]
        if v in maximizing:
            assert max(values) <= point[v], (label, v, values, point[v])
        else:
            assert point[v] <= min(values), (label, v, values, point[v])


def check_winner(row, point, vertex, choice, maximizing):
    values = [edge.value(point) for edge in row]
    best, other = values[choice], values[:choice] + values[choice + 1:]
    assert (best > max(other) if vertex in maximizing else best < min(other)), (vertex, values)
    return best


def check_witness(options, maximizing, units, solution, point, vertex, choice):
    label = vertex, choice
    check_one_sided(options, maximizing, units, solution, point, label)
    best = check_winner(options[vertex], point, vertex, choice, maximizing)
    tight = point | {vertex: best}
    check_one_sided(options, maximizing, units, solution, tight, label)
    assert check_winner(options[vertex], tight, vertex, choice, maximizing) == tight[vertex]


def check_centered_residual(options, maximizing, units, solution, gain, length):
    bits = (gain.bit_length() - 1) * length - 1
    epsilon = F(1, 2**bits)
    q = bits + 3
    eta = F(1, 2**q)
    unchanged = {node("Y", f"z{i}") for i in range(1, length + 1)}
    point = {v: x if v in unchanged else x / (1 + epsilon / 4) for v, x in solution.items()}
    check_one_sided(options, maximizing, units, solution, point, "centered residual")
    c = node("X", "c")
    check_winner(options[c], solution, c, 0, maximizing)
    check_winner(options[c], point, c, 1, maximizing)
    for v, image in bellman(options, maximizing, point).items():
        scale = solution[v]
        lower, upper = scale * eta, scale / eta
        assert lower <= point[v] <= upper
        clipped = min(upper, max(lower, (1 - eta) * image))
        ratio = max(clipped / point[v], point[v] / clipped)
        # The scaled cube residual is log2(ratio)/q <= 2*(ratio - 1)/q.
        assert ratio <= 1 + epsilon / 2


def check_family(gain, length):
    options, maximizing, units = doubled_network(gain, length)
    check_strong_connectivity(options)
    normalized = profile(length, z=4, r=4 + F(1, gain**length), p=2, terminal=4)
    for side, _ in SIDES:
        normalized[node(side, "p0")] = F(1)
    solution = physical_point(normalized, units)
    assert bellman(options, maximizing, solution) == solution

    witnessed = set()
    for vertex in options:
        check_witness(options, maximizing, units, solution, solution, vertex, 0)
        witnessed.add((vertex, 0))
    for vertex, choice, normalized in witness_profiles(length):
        point = physical_point(normalized, units)
        check_witness(options, maximizing, units, solution, point, vertex, choice)
        assert (vertex, choice) not in witnessed
        witnessed.add((vertex, choice))
    assert witnessed == {(v, i) for v, row in options.items() for i in range(len(row))}
    check_centered_residual(options, maximizing, units, solution, gain, length)
    print(f"For A={gain}, d={length}, all {len(witnessed)} options have strict, tight witnesses.")


if __name__ == "__main__":
    for gain, length in ((8, 2), (8, 3), (8, 4), (16, 3), (16, 8), (64, 12)):
        check_family(gain, length)
