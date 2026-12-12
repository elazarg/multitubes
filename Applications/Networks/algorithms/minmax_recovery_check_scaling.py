#!/usr/bin/env python3
"""Exact checks of the precision obstruction under diagonal scaling of Algorithm A."""

from collections import Counter
from fractions import Fraction as F
from random import Random

from minmax_recovery_check_perturbation import IDENTITY, choose_min, number, rational
from minmax_recovery_core import compare, lfp_max_only, make_net, option_value, same


def affine(gain, offset=0):
    return gain, offset, 0, 1


def guard_network(gain, length):
    """Build the chain, Min guards, and a return through a Min hub."""
    first_guard = length + 1
    upper_guard = 2 * length + 2
    lower_guard = upper_guard + 1
    hub = lower_guard + 1
    edges = [(i - 1, i, affine(gain)) for i in range(1, length + 1)]
    edges += [(0, first_guard, IDENTITY)]
    for i in range(1, length + 1):
        edges += [(i - 1, first_guard + i, affine(gain // 2)), (i, first_guard + i, IDENTITY)]
    edges += [(length, upper_guard, IDENTITY), (length - 1, upper_guard, affine(gain, 1)),
              (length - 1, lower_guard, affine(gain)), (length, lower_guard, affine(1, 1))]
    edges += [(terminal, hub, affine(2)) for terminal in range(first_guard, hub)]
    edges += [(hub, 0, affine(3))]
    constants = [2] + [0] * length + [1] + [None] * (length + 2) + [1]
    return make_net(hub + 1, edges, [False] * first_guard + [True] * (hub + 1 - first_guard),
                    constants)


def check_strong_connectivity(net):
    for reverse in (False, True):
        outgoing = [[] for _ in net.vertices]
        for edge in net.edges:
            u, v = (edge.target, edge.source) if reverse else (edge.source, edge.target)
            outgoing[u].append(v)
        reached, stack = {0}, [0]
        while stack:
            for vertex in outgoing[stack.pop()]:
                if vertex not in reached:
                    reached.add(vertex)
                    stack.append(vertex)
        assert len(reached) == len(net.vertices)


def in_box(value, scale, eta):
    return scale * eta <= value <= scale / eta


def clipped_update(value, scale, eta):
    return min(scale / eta, max(scale * eta, (1 - eta) * value))


def physical_fixed_point(net, gain, length, scales=None, eta=None):
    """Evaluate the chain and Min options in order until the hub stabilizes exactly."""
    def update(value, vertex):
        return value if scales is None else clipped_update(value, scales[vertex], eta)

    hub = len(net.vertices) - 1
    values = [F(0)] * len(net.vertices)
    # The upper endpoint starts a decreasing sequence. Check exact stationarity on exit.
    values[hub] = update(F(1), hub)
    for _ in range(100):
        values[0] = update(max(F(2), 3 * values[hub]), 0)
        for i in range(1, length + 1):
            values[i] = update(gain * values[i - 1], i)
        result = net.bellman([number(x) for x in values])
        for vertex in range(length + 1, hub):
            values[vertex] = update(rational(result[vertex]), vertex)
        next_hub = update(min(1, 2 * min(values[length + 1:hub])), hub)
        if next_hub == values[hub]:
            break
        assert next_hub < values[hub]
        values[hub] = next_hub
    else:
        raise AssertionError("hub did not stabilize")
    result = net.bellman([number(x) for x in values])
    assert values == [update(rational(x), v) for v, x in enumerate(result)]
    return values


def check_guard_obstruction(net, gain, length, xstar, correct, scales, q, bits):
    assert q >= 1 and bits >= 0
    eta = F(1, 2**q)
    eps = F(1, 2**bits)
    fixed = physical_fixed_point(net, gain, length, scales, eta)
    assert all(in_box(w, s, eta) for w, s in zip(fixed, scales, strict=True))
    ranked = choose_min(net, fixed)
    y = [number(x) for x in fixed]
    if any(is_min and compare(option_value(net, v, ranked[v], y),
                              option_value(net, v, correct[v], y)) < 0
           for v, is_min in enumerate(net.is_min)):
        return "fixed point", fixed

    assert fixed[0] >= 1
    assert all(fixed[i] >= (gain // 2) * fixed[i - 1] for i in range(1, length + 1))
    z = fixed[length]
    target = gain * fixed[length - 1]
    assert abs(z - target) <= 1 and z >= (gain // 2)**length

    # log2(1 + eps/2) < eps. The point and its image lie between it and the fixed point.
    factor = 1 + eps / 2
    up = in_box(z * factor, scales[length], eta)
    w = fixed.copy()
    w[length] = z * factor if up else z / factor
    assert in_box(w[length], scales[length], eta)
    assert abs(w[length] - z) > 2
    assert abs(w[length] - target) > 1

    original = net.bellman([number(x) for x in w])
    image = [clipped_update(rational(y), s, eta) for y, s in zip(original, scales, strict=True)]
    # Dividing both values by the same scale leaves their ratio unchanged.
    assert all(x <= factor * y and y <= factor * x for x, y in zip(w, image, strict=True))
    strategy = choose_min(net, w)
    guard = 2 * length + (2 if up else 3)
    assert strategy[guard] != correct[guard]
    assert compare(option_value(net, guard, strategy[guard], xstar), xstar[guard]) > 0
    return "up" if up else "down", w


def check():
    rng = Random(649)
    counts = Counter()
    for coefficient_bits, length in ((3, 3), (5, 4), (8, 7), (12, 10)):
        gain = 2**coefficient_bits
        budget = (coefficient_bits - 1) * length - 3
        net = guard_network(gain, length)
        check_strong_connectivity(net)
        natural = physical_fixed_point(net, gain, length)
        assert natural[:length + 1] == [3 * gain**i for i in range(length + 1)]
        xstar = [number(x) for x in natural]
        correct = choose_min(net, natural)
        for v, is_min in enumerate(net.is_min):
            if is_min:
                tight = [o for o in [None, *net.incoming[v]]
                         if compare(option_value(net, v, o, xstar), xstar[v]) == 0]
                assert tight == [correct[v]]
        assert same(lfp_max_only(net, correct, "t5b"), xstar)

        baseline = 2 * coefficient_bits * length + 4
        for q in (1, 2, coefficient_bits, baseline):
            eta = F(1, 2**q)
            normal = physical_fixed_point(net, gain, length, natural, eta)
            target = gain * normal[length - 1]
            floor_touch = natural.copy()
            floor_touch[length] = target / eta
            cap_touch = natural.copy()
            cap_touch[length] = (1 - eta) * target * eta
            boxed_bad = natural.copy()
            boxed_bad[0] = eta / 4
            families = [natural, [F(1)] * len(natural), floor_touch, cap_touch, boxed_bad]
            families += [[x * F(2)**rng.randrange(-2 * q, 2 * q + 1)
                          for x in natural] for _ in range(10)]
            for scales in families:
                direction, point = check_guard_obstruction(net, gain, length, xstar, correct,
                                                           scales, q, budget)
                counts[direction] += 1
                strategy = choose_min(net, point)
                assert any(is_min and compare(option_value(net, v, strategy[v], xstar),
                                              xstar[v]) > 0 for v, is_min in enumerate(net.is_min))
                if q == baseline and scales is floor_touch:
                    assert direction == "up"
                if q == baseline and scales is cap_touch:
                    assert direction == "down"
                if q == baseline and any(scales is a for a in (floor_touch, cap_touch, boxed_bad)):
                    assert not same(lfp_max_only(net, strategy, "t5b"), xstar)
    print(f"Scaling obstruction checked exactly on {counts.total()} scales:", dict(counts))


if __name__ == "__main__":
    check()
