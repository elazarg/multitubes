#!/usr/bin/env python3
"""Exact supremum reflectance of finite stacks allowed by a directed multigraph."""

from __future__ import annotations

import argparse
import json
import sys
from collections import deque
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "Networks" / "algorithms"))
from lasso_selection import solve as solve_lassos
from max_coupled_networks import INF, Mobius, Surd, compare, nonnegative
from strongly_polynomial_networks import Edge, Network


@dataclass(frozen=True)
class Layer:
    """A transition laying a symmetric optical sheet on top of the current stack."""

    source: str
    target: str
    r: Fraction
    t: Fraction

    def add_to(self, backing: Fraction) -> Fraction:
        if self.t == 0:
            return self.r
        return self.r + self.t**2 * backing / (1 - self.r * backing)

    def odds_map(self) -> Mobius:
        r, t = self.r, self.t
        return Mobius.make(r * (1 - r) + t*t, r, (1 - r)**2 - t*t, 1 - r)


@dataclass(frozen=True)
class Bound:
    reflectance: Surd
    prefix: tuple[int, ...]
    cycle: tuple[int, ...] = ()
    tail: tuple[int, ...] = ()


def outgoing_edges(states, start, backing, layers):
    outgoing = {state: [] for state in states}
    if len(outgoing) != len(states) or start not in outgoing:
        raise ValueError("provide distinct states and a start among them")
    if backing > 1:
        raise ValueError("backing reflectance must be at most one")
    for i, layer in enumerate(layers):
        if layer.source not in outgoing or layer.target not in outgoing:
            raise ValueError("unknown transition endpoint")
        if layer.r + layer.t > 1:
            raise ValueError("sheets must be passive: r+t <= 1")
        outgoing[layer.source].append(i)
    return outgoing


def brightest_stacks(states, start, backing, layers):
    """Return a Bound for each reachable state, and None for an unreachable state.

    Layer indices count from zero. A certificate applies prefix, repeats cycle any number of
    times, and applies tail, starting on the specified bare backing.
    """
    states = list(states)
    layers = [Layer(e.source, e.target, nonnegative(e.r), nonnegative(e.t)) for e in layers]
    backing = nonnegative(backing)
    outgoing = outgoing_edges(states, start, backing, layers)

    # Endpoint class (zero, interior, one) determines the next class exactly.
    # Keep the actual sample and its rooted walk to seed the subsequent optimization.
    queue = deque([(start, backing, ())])
    seen = set()
    seeds = {}
    while queue:
        state, value, path = queue.popleft()
        key = (state, value == 0, value == 1)
        if key in seen:
            continue
        seen.add(key)
        if state not in seeds or value > seeds[state][0]:
            seeds[state] = value, path
        for i in outgoing[state]:
            layer = layers[i]
            queue.append((layer.target, layer.add_to(value), path + (i,)))

    interior = [v for v in states if v in seeds and 0 < seeds[v][0] < 1]
    index = {v: i for i, v in enumerate(interior)}
    # An edge leaving an eliminated state contributes its attained maximum as a floor.
    for i, layer in enumerate(layers):
        if layer.source in seeds and layer.source not in index and layer.target in index:
            value, path = seeds[layer.source]
            candidate = layer.add_to(value)
            if candidate > seeds[layer.target][0]:
                seeds[layer.target] = candidate, path + (i,)

    bounds = dict.fromkeys(states)
    for v, (value, path) in seeds.items():
        if v not in index:
            bounds[v] = Bound(Surd(value), path)
    if interior:
        edges = [
            Edge(index[layer.source], index[layer.target], layer.odds_map(), str(i))
            for i, layer in enumerate(layers) if layer.source in index and layer.target in index
        ]
        floors = [seeds[v][0] / (1 - seeds[v][0]) for v in interior]
        odds, (network, _, certificates) = solve_lassos(Network(interior, edges, floors),
                                                         witnesses=True)
        from_odds = Mobius.make(1, 0, 1, 1)
        for v, z, (base, cycle, tail) in zip(interior, odds, certificates, strict=True):
            reflectance = from_odds(z)
            assert reflectance is not INF
            bounds[v] = Bound(reflectance, seeds[network.vertices[base]][1],
                              tuple(int(network.edges[i].name) for i in cycle),
                              tuple(int(network.edges[i].name) for i in tail))
    return bounds


DEMO = {
    "states": ["bare", "A", "B"], "start": "bare", "backing": "0",
    "layers": [
        ["bare", "A", "1/4", "1/2"], ["bare", "B", "1/2", "1/2"],
        ["A", "A", "1/4", "1/2"], ["A", "B", "1/2", "1/2"], ["B", "A", "1/4", "1/2"],
    ],
}


def from_json(data):
    states = data["states"]
    if not isinstance(states, list) or not all(isinstance(state, str) for state in states):
        raise ValueError("JSON states must be a list of names")
    if not isinstance(data["layers"], list):
        raise ValueError("JSON layers must be a list")
    layers = []
    for row in data["layers"]:
        if not isinstance(row, list) or len(row) != 4:
            raise ValueError("expected a four-entry layer row")
        u, v, r, t = row
        layers.append(Layer(u, v, json_fraction(r), json_fraction(t)))
    return states, data["start"], json_fraction(data["backing"]), layers


def json_fraction(raw):
    if type(raw) not in (str, int):
        raise ValueError("expected an integer or rational string")
    return nonnegative(raw)


def decimal_display(value):
    """Round reflectance in [0, 1] to twelve decimal places using exact comparisons."""
    scale = 10**12
    lo, hi = 0, scale
    while lo < hi:
        mid = (lo + hi) // 2
        if compare(value, Surd(Fraction(2*mid + 1, 2*scale))) < 0:
            hi = mid
        else:
            lo = mid + 1
    return f"{lo // scale}.{lo % scale:012d}"


def encode_bounds(bounds):
    return {v: None if b is None else {
        "exact": [str(x) for x in (b.reflectance.p, b.reflectance.q, b.reflectance.r)],
        "decimal": decimal_display(b.reflectance),
        "prefix": list(b.prefix), "cycle": list(b.cycle), "tail": list(b.tail),
    } for v, b in bounds.items()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", nargs="?", type=Path, help="JSON stack model (default: demo)")
    args = parser.parse_args()
    try:
        data = json.loads(args.input.read_text()) if args.input else DEMO
        bounds = brightest_stacks(*from_json(data))
    except (KeyError, ValueError, TypeError, OSError, ArithmeticError) as error:
        parser.exit(1, f"invalid model: {error}\n")
    print(json.dumps(encode_bounds(bounds), indent=2))


if __name__ == "__main__":
    main()
