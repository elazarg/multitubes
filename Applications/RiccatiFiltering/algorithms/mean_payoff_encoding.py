#!/usr/bin/env python3
"""A polynomial-size encoding of mean-payoff games into min-max networks of affine maps.

A move v -> u of weight w becomes the network edge u -> v with the map y -> g*y + 1, where
g = 1 + eps*((n + 1)*w + 1) and eps = 1/(2 n W'^2).  The least fixed point of the min-max
network is finite at v exactly when Min wins the mean-payoff game from v (value < 0).  Gates
reduce the winner at one vertex to "Min wins from every vertex", which is what the min-max
solver decides.  Everything is exact; strategies are enumerated only by the brute-force solvers.
"""

from __future__ import annotations

import itertools
import json
import sys
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field
from decimal import Decimal, localcontext
from fractions import Fraction
from pathlib import Path
from typing import Any

MAX, MIN = 0, 1


class Infinite:
    """+infinity among exact rationals."""

    def __repr__(self) -> str:
        return "inf"

    def __lt__(self, other: Any) -> bool:
        return False

    def __gt__(self, other: Any) -> bool:
        return other is not self

    def __le__(self, other: Any) -> bool:
        return other is self

    def __ge__(self, other: Any) -> bool:
        return True


INF = Infinite()


@dataclass
class Game:
    """Vertices 0..n-1 with owners; edges (v, u, w) are moves v -> u of integer weight w."""

    n: int
    owner: list[int]
    edges: list[tuple[int, int, int]]
    out: list[list[int]] = field(default_factory=list)

    def __post_init__(self) -> None:
        self.out = [[] for _ in range(self.n)]
        for index, (v, _, _) in enumerate(self.edges):
            self.out[v].append(index)
        if not all(self.out):
            raise ValueError("every vertex needs a move")

    @property
    def largest_weight(self) -> int:
        return max(1, max(abs(w) for _, _, w in self.edges))

    def strategies(self, player: int):
        """Positional strategies of `player`: one move per vertex (None at the other's)."""
        return itertools.product(*[self.out[v] if self.owner[v] == player else [None]
                                   for v in range(self.n)])

    def strategy_count(self, player: int) -> int:
        count = 1
        for v in range(self.n):
            if self.owner[v] == player:
                count *= len(self.out[v])
        return count


def combine(game: Game, sigma, tau) -> list[int]:
    return [sigma[v] if game.owner[v] == MAX else tau[v] for v in range(game.n)]


def lasso(game: Game, choice: Sequence[int], start: int) -> tuple[list[int], int]:
    """The moves of the play from `start` under a profile, and where its cycle begins."""
    seen: dict[int, int] = {}
    moves: list[int] = []
    vertex = start
    while vertex not in seen:
        seen[vertex] = len(moves)
        moves.append(choice[vertex])
        vertex = game.edges[choice[vertex]][1]
    return moves, seen[vertex]


def values(game: Game) -> list[Fraction]:
    """val(v) = max over sigma of min over tau of the mean of the cycle reached (exact)."""
    taus = list(game.strategies(MIN))
    result: list[Fraction | None] = [None] * game.n
    for sigma in game.strategies(MAX):
        worst: list[Fraction | None] = [None] * game.n
        for tau in taus:
            choice = combine(game, sigma, tau)
            for v in range(game.n):
                moves, k = lasso(game, choice, v)
                mean = Fraction(sum(game.edges[e][2] for e in moves[k:]), len(moves) - k)
                if worst[v] is None or mean < worst[v]:
                    worst[v] = mean
        for v in range(game.n):
            if result[v] is None or worst[v] > result[v]:
                result[v] = worst[v]
    return result  # type: ignore[return-value]


# --- Affine min-max networks on the game graph ---------------------------------------------


def pair_value(game: Game, slopes, offsets, choice, start: int):
    """Least fixed point at `start` of the network restricted to one strategy pair.

    Along the play, y = b_1 + g_1 b_2 + g_1 g_2 b_3 + ..., finite iff the cycle's slopes
    multiply to less than 1."""
    moves, k = lasso(game, choice, start)
    product = Fraction(1)
    for e in moves[k:]:
        product *= slopes[e]
    if product >= 1:
        return INF
    cycle_sum, scale = Fraction(0), Fraction(1)
    for e in moves[k:]:
        cycle_sum += scale * offsets[e]
        scale *= slopes[e]
    value, scale = Fraction(0), Fraction(1)
    for e in moves[:k]:
        value += scale * offsets[e]
        scale *= slopes[e]
    return value + scale * cycle_sum / (1 - product)


def network_lfp(game: Game, slopes, offsets) -> list:
    """lfp(B)_v = min over tau of max over sigma of the pair value (exact, by enumeration).

    B(x)_v is the maximum over moves at Max vertices, the minimum at Min vertices, of
    slope*x_target + offset: the min-max Bellman operator with floor 0 and no ceiling."""
    sigmas = list(game.strategies(MAX))
    result = []
    for v in range(game.n):
        best = INF
        for tau in game.strategies(MIN):
            worst = Fraction(-1)
            for sigma in sigmas:
                y = pair_value(game, slopes, offsets, combine(game, sigma, tau), v)
                if y > worst:
                    worst = y
                if worst >= best:
                    break
            if worst < best:
                best = worst
        result.append(best)
    return result


def is_fixed_point(game: Game, slopes, offsets, y) -> bool:
    for v in range(game.n):
        images = [INF if y[game.edges[e][1]] is INF else
                  slopes[e] * y[game.edges[e][1]] + offsets[e] for e in game.out[v]]
        finite = [x for x in images if x is not INF]
        if game.owner[v] == MAX:
            image = INF if len(finite) < len(images) else max(finite)
        else:
            image = min(finite) if finite else INF
        if (image is INF) != (y[v] is INF) or (image is not INF and image != y[v]):
            return False
    return True


# --- The encodings -------------------------------------------------------------------------


def shifted_weights(game: Game) -> list[int]:
    """w' = (n + 1) w + 1: a simple cycle has w'-sum >= 1 if its w-sum is >= 0, else <= -1."""
    return [(game.n + 1) * w + 1 for _, _, w in game.edges]


def polynomial_slopes(game: Game) -> tuple[list[Fraction], Fraction]:
    """Encoding A: g = 1 + eps*w' with eps = 1/(2 n W'^2), O(log n + log W) bits each."""
    shifted = shifted_weights(game)
    largest = max(abs(x) for x in shifted)
    eps = Fraction(1, 2 * game.n * largest * largest)
    return [1 + eps * x for x in shifted], eps


def exponential_slopes(game: Game, base: Fraction = Fraction(2)) -> list[Fraction]:
    """g = base^w, exponentially many bits in the bit length of w."""
    return [Fraction(base) ** w for _, _, w in game.edges]


def unshifted_slopes(game: Game, eps: Fraction) -> list[Fraction]:
    """Broken variant: g = 1 + eps*w, which misreads zero-sum cycles."""
    return [1 + eps * w for _, _, w in game.edges]


def coarse_slopes(game: Game) -> list[Fraction]:
    """Broken variant: shifted weights but eps = 1/(2 W'), too large."""
    shifted = shifted_weights(game)
    largest = max(abs(x) for x in shifted)
    return [1 + Fraction(x, 2 * largest) for x in shifted]


def bits(value: Fraction) -> int:
    return max(abs(value.numerator).bit_length(), value.denominator.bit_length())


def converse_weights(game: Game, slopes: Sequence[Fraction]) -> list[int]:
    """The converse: integer weights w = round(K ln g) + n with K = (n^2 + 1) 2^(beta n + 2),
    where beta bounds the bit length of every slope.  A simple cycle then has positive weight
    exactly when its slopes multiply to at least 1, and never weight zero."""
    n = game.n
    beta = max(bits(g) for g in slopes)
    scale = (n * n + 1) * 2 ** (beta * n + 2)
    weights = []
    with localcontext() as context:
        context.prec = len(str(scale)) + 40
        for g in slopes:
            log = (Decimal(g.numerator) / Decimal(g.denominator)).ln()
            weights.append(int((Decimal(scale) * log).to_integral_value()) + n)
    return weights


def gated(game: Game, target: int, reset: int | None = None) -> Game:
    """Min wins at `target` in `game` iff Min wins from every vertex of the result.

    Every vertex x gets a Min gate g_x, which every move into x now enters.  The gate moves on
    to x with weight 0, or resets to `target` with weight n W + 1, more than any n moves can
    cancel.  Vertex x keeps index x and its gate is n + x.  `reset` overrides the reset weight,
    only so that the checker can show that a small one fails."""
    n = game.n
    reset = n * game.largest_weight + 1 if reset is None else reset
    edges = [(v, n + u, w) for v, u, w in game.edges]
    for x in range(n):
        edges += [(n + x, x, 0), (n + x, target, reset)]
    return Game(2 * n, list(game.owner) + [MIN] * n, edges)


def network_request(game: Game, slopes: Sequence[Fraction]) -> dict[str, Any]:
    """The min-max network for min_max_networks.py: move v -> u becomes edge u -> v."""
    names = [f"v{i}" for i in range(game.n)]
    return {
        "vertices": names,
        "min_vertices": [names[v] for v in range(game.n) if game.owner[v] == MIN],
        "edges": [{"id": f"{names[v]}->{names[u]}", "source": names[u], "target": names[v],
                   "map": [str(slopes[i]), 1, 0, 1]}
                  for i, (v, u, _) in enumerate(game.edges)],
    }


def min_wins_by_solver(game: Game) -> list[bool]:
    """Winners through the library's min-max solver: one global finiteness test per vertex,
    on the polynomial encoding of the gated game."""
    import min_max_networks as solver
    wins = []
    for v in range(game.n):
        h = gated(game, v)
        request = network_request(h, polynomial_slopes(h)[0])
        wins.append(solver.solve(solver.Network.from_json(request)).status == "finite")
    return wins


# --- Input and output ----------------------------------------------------------------------


def game_from_json(request: Mapping[str, Any]) -> tuple[Game, list[str]]:
    names = list(request.get("vertices", []))
    for move in request["edges"]:
        for end in (move["source"], move["target"]):
            if end not in names:
                names.append(end)
    position = {name: i for i, name in enumerate(names)}
    minimizers = set(request.get("min_vertices", []))
    owner = [MIN if name in minimizers else MAX for name in names]
    edges = [(position[m["source"]], position[m["target"]], int(m["weight"]))
             for m in request["edges"]]
    return Game(len(names), owner, edges), names


EXAMPLE = {
    "vertices": ["a", "b", "c", "d"],
    "min_vertices": ["b", "d"],
    "edges": [
        {"source": "a", "target": "b", "weight": 2},
        {"source": "a", "target": "c", "weight": -1},
        {"source": "b", "target": "a", "weight": -3},
        {"source": "b", "target": "d", "weight": 1},
        {"source": "c", "target": "c", "weight": 1},
        {"source": "d", "target": "a", "weight": 0},
        {"source": "d", "target": "d", "weight": -1},
    ],
}


def report(request: Mapping[str, Any]) -> dict[str, Any]:
    game, names = game_from_json(request)
    slopes, eps = polynomial_slopes(game)
    result: dict[str, Any] = {
        "epsilon": str(eps),
        "slopes": [str(g) for g in slopes],
        "largest slope bits": max(bits(g) for g in slopes),
        "network": network_request(game, slopes),
        "min wins (min-max solver on gated encodings)":
            {name: flag for name, flag in zip(names, min_wins_by_solver(game))},
    }
    if game.strategy_count(MAX) * game.strategy_count(MIN) <= 4096:
        result["values (enumeration)"] = {name: str(x) for name, x in zip(names, values(game))}
    return result


def main() -> None:
    if len(sys.argv) > 2 or sys.argv[1:] == ["--help"]:
        print("usage: python3 mean_payoff_encoding.py [game.json | -]")
        return
    if len(sys.argv) == 1:
        request: Mapping[str, Any] = EXAMPLE
    else:
        request = (json.load(sys.stdin) if sys.argv[1] == "-" else
                   json.loads(Path(sys.argv[1]).read_text()))
    print(json.dumps(report(request), indent=2))


if __name__ == "__main__":
    main()
