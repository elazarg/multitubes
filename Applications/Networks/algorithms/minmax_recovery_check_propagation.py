#!/usr/bin/env python3
"""Check slow interval propagation on strongly connected affine min-max networks."""

from dataclasses import dataclass
from fractions import Fraction as F

from min_max_networks import solve
from minmax_recovery_check_perturbation import rational
from minmax_recovery_core import make_net


@dataclass(frozen=True)
class AffineOption:
    source: str | None
    gain: F = F(1)
    offset: F = F(0)

    def value(self, point):
        return self.offset if self.source is None else self.gain * point[self.source] + self.offset


def propagation_network(gain, length):
    assert gain >= 8 and gain.bit_count() == 1 and length >= 2
    option = AffineOption
    options = {
        "z0": (option(None, offset=F(4)), option("r1", F(1, gain)), option("p0", F(4), F(2))),
        "p0": (option(None, offset=F(1)), option("z0")),
    }
    maximizing = {f"z{i}" for i in range(1, length + 1)}
    for i in range(1, length + 1):
        predecessor = f"z{i - 1}"
        options[f"z{i}"] = (option(predecessor, F(gain)), option(f"r{i}", F(1, 8)))
        options[f"p{i}"] = (option(predecessor, F(gain, 2)), option(f"z{i}"))
    for i in range(1, length):
        options[f"r{i}"] = (option(f"r{i + 1}", F(1, gain)), option(f"p{i}", F(4), F(2)))
    last, before = f"z{length}", f"z{length - 1}"
    options["b"] = (option(last), option(before, F(gain), F(1)))
    options["c"] = (option(before, F(gain)), option(last, F(1), F(1)))
    options[f"r{length}"] = (option(last, F(1), F(1)), option(f"p{length}", F(4), F(2)),
                             option("b", F(2), F(2)), option("c", F(2), F(2)))
    return options, maximizing


def bellman(options, maximizing, point):
    return {vertex: (max if vertex in maximizing else min)(option.value(point) for option in row)
            for vertex, row in options.items()}


def check_strong_connectivity(options):
    for reverse in (False, True):
        arcs = {vertex: [] for vertex in options}
        for target, row in options.items():
            for option in row:
                if option.source is not None:
                    u, v = (target, option.source) if reverse else (option.source, target)
                    arcs[u].append(v)
        stack, reached = ["z0"], {"z0"}
        while stack:
            for v in arcs[stack.pop()]:
                if v not in reached:
                    reached.add(v)
                    stack.append(v)
        assert len(reached) == len(options)


def check_exact_solution(options, maximizing, proposed):
    assert bellman(options, maximizing, proposed) == proposed
    for vertex, row in options.items():
        assert sum(option.value(proposed) == proposed[vertex] for option in row) == 1

    # The solver's implicit bounds are neutral. Only the listed options enter interval tests.
    indices = {vertex: i for i, vertex in enumerate(options)}
    edges, constants = [], []
    for vertex, row in options.items():
        constants.append(next((o.offset for o in row if o.source is None),
                              0 if vertex in maximizing else None))
        edges.extend((indices[o.source], indices[vertex], (o.gain, o.offset, 0, 1))
                     for o in row if o.source is not None)
    net = make_net(len(options), edges, [v not in maximizing for v in options], constants)
    exact = solve(net)
    assert exact.status == "finite", exact.status
    assert dict(zip(options, map(rational, exact.values), strict=True)) == proposed


def check_interval_options(options, maximizing, lower, upper):
    for vertex, row in options.items():
        # Distinct sources let one option use one endpoint and its competitors the other.
        sources = [option.source for option in row if option.source is not None]
        assert len(set(sources)) == len(sources)
        lows = [option.value(lower) for option in row]
        highs = [option.value(upper) for option in row]
        for i in range(len(row)):
            if vertex in maximizing:
                assert highs[i] > max(lows[:i] + lows[i + 1:]), (vertex, i)
            else:
                assert lows[i] < min(highs[:i] + highs[i + 1:]), (vertex, i)


def check_interval_reversal(options, maximizing, lower, solution, gain, length):
    """A residual answer inside the propagated intervals can reverse the choice at c."""
    last = f"z{length}"
    first, second = options["c"]
    assert first.value(solution) < second.value(solution)
    for bits in range((gain.bit_length() - 1) * length):
        epsilon = F(1, 2**bits)
        eta = epsilon / 8
        point = solution.copy()
        point[last] /= 1 + epsilon / 4
        assert second.value(point) < first.value(point)
        image = bellman(options, maximizing, point)
        for v, scale in solution.items():
            assert lower[v] <= point[v] <= scale
            assert scale * eta <= point[v] <= scale / eta
            clipped = min(scale / eta, max(scale * eta, (1 - eta) * image[v]))
            assert max(clipped / point[v], point[v] / clipped) < 1 + epsilon / 2


def check_family(gain, length):
    options, maximizing = propagation_network(gain, length)
    assert {v for v, row in options.items() if any(o.source is None for o in row)} == {"z0", "p0"}
    check_strong_connectivity(options)
    unit = {v: F(gain)**((length if v in ("b", "c") else int(v[1:])) - length)
            for v in options}
    upper = {"z0": F(4), "p0": F(1), "b": F(4 * gain**length), "c": F(4 * gain**length)}
    for i in range(1, length + 1):
        upper[f"z{i}"] = F(4 * gain**i)
        upper[f"p{i}"] = F(2 * gain**i)
        upper[f"r{i}"] = F(4 * gain**i) + unit[f"r{i}"]
    check_exact_solution(options, maximizing, upper)

    lower = dict.fromkeys(options, F(0))
    rounds = gain**length // 8
    for t in range(1, rounds + 1):
        updated = bellman(options, maximizing, lower)
        assert all(lower[v] <= updated[v] <= t * unit[v] for v in options), t
        lower = updated
    assert all(lower[v] <= upper[v] for v in options)
    check_interval_options(options, maximizing, lower, upper)
    check_interval_reversal(options, maximizing, lower, upper, gain, length)
    count = sum(map(len, options.values()))
    print(f"For A={gain} and d={length}, all {count} options can win after {rounds} rounds.")


if __name__ == "__main__":
    for gain, length in ((8, 2), (8, 3), (8, 4), (16, 3)):
        check_family(gain, length)
