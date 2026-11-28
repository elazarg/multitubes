#!/usr/bin/env python3
"""Check the mean-payoff encoding by enumerating positional strategies with exact rationals.

  A1  lfp(B)_v < oo  <=>  val(v) < 0, for slopes 1 + eps*((n + 1) w + 1), eps = 1/(2 n W'^2),
      and for slopes 2^w on small weights; the finite part of the lfp is a fixed point.
  A2  the converse: rational slopes g > 0 and offsets b > 0 give lfp finite at v iff Min wins
      the game with weights round(K ln g) + n.
  Broken variants: slopes 1 + eps*w without the shift, and eps = 1/(2 W'), each misclassify a
      two-move cycle and random games.
  Gates: Min wins at v iff Min wins from every vertex of the gated game, by enumeration, and
      the library's min-max solver, run on gated encodings, returns every winner.
  B   slopes lam^w: the finite set does not depend on lam > 1; (lam - 1) y_v -> -1/val(v) as
      lam -> 1+; log_lam y_v -> the min-max of the largest prefix sum as lam -> oo; the
      Laurent germ at lam = 1+ is the lexicographic min-max of the pair germs, with leading
      coefficient -1/val(v).
Any failure exits with status 1.

usage: python3 mean_payoff_encoding_check.py [--quick]
"""

from __future__ import annotations

import math
import random
import sys
import time
from fractions import Fraction

import min_max_networks as solver
from mean_payoff_encoding import (INF, MAX, MIN, Game, bits, coarse_slopes, combine,
                                  converse_weights, exponential_slopes, gated, is_fixed_point,
                                  lasso, min_wins_by_solver, network_lfp, network_request,
                                  polynomial_slopes, unshifted_slopes, values)


def fail(message: str) -> None:
    print(f"FAILED: {message}")
    sys.exit(1)


def random_game(rng: random.Random, n: int, most: int, weight: int) -> Game:
    owner = [MIN if rng.random() < 0.5 else MAX for _ in range(n)]
    edges = []
    for v in range(n):
        k = rng.randint(1, most)
        targets = (rng.sample(range(n), min(k, n)) if rng.random() < 0.8 else
                   [rng.randrange(n) for _ in range(k)])
        edges += [(v, u, rng.randint(-weight, weight)) for u in targets]
    return Game(n, owner, edges)


def small(game: Game, limit: int) -> bool:
    return game.strategy_count(MAX) * game.strategy_count(MIN) <= limit


def part_a1(rng: random.Random, count: int) -> None:
    stats = dict(games=0, vertices=0, min_wins=0, max_wins=0, exponential_checked=0,
                 solver_checked=0, largest_slope_bits=0, largest_weight=0, most_outer=0,
                 most_evaluations=0)
    start = time.time()
    while stats["games"] < count:
        n = rng.randint(1, 7)
        game = random_game(rng, n, rng.randint(1, 3), rng.choice([1, 2, 3, 5, 10, 1000, 10**9]))
        if not small(game, 2000):
            continue
        val = values(game)
        slopes, _ = polynomial_slopes(game)
        ones = [Fraction(1)] * len(game.edges)
        y = network_lfp(game, slopes, ones)
        if any((y[v] is not INF) != (val[v] < 0) for v in range(n)):
            fail(f"A1: polynomial encoding misreads {game}")
        if not is_fixed_point(game, slopes, ones, y):
            fail(f"A1: enumerated lfp is not a fixed point {game}")
        if game.largest_weight <= 6:
            ye = network_lfp(game, exponential_slopes(game), ones)
            if any((ye[v] is not INF) != (val[v] < 0) for v in range(n)):
                fail(f"A1: 2^w encoding misreads {game}")
            stats["exponential_checked"] += 1
        if stats["games"] % 4 == 0:
            solution = solver.solve(solver.Network.from_json(network_request(game, slopes)))
            if (solution.status == "finite") != all(x < 0 for x in val):
                fail(f"A1: the min-max solver's verdict {solution.status} on {game}")
            stats["solver_checked"] += 1
            stats["most_outer"] = max(stats["most_outer"], solution.outer)
            stats["most_evaluations"] = max(stats["most_evaluations"], solution.inner)
        stats["games"] += 1
        stats["vertices"] += n
        stats["min_wins"] += sum(x < 0 for x in val)
        stats["max_wins"] += sum(x >= 0 for x in val)
        stats["largest_slope_bits"] = max(stats["largest_slope_bits"], max(map(bits, slopes)))
        stats["largest_weight"] = max(stats["largest_weight"], game.largest_weight)
    print(f"A1, polynomial encoding ({time.time() - start:.1f} s): {stats}")


def part_broken(rng: random.Random, count: int) -> None:
    ones = [Fraction(1)] * 2
    # The two-move cycle (+1, -1) has mean 0, so Max wins and the lfp must be infinite.
    zero_cycle = Game(2, [MAX, MIN], [(0, 1, 1), (1, 0, -1)])
    if network_lfp(zero_cycle, unshifted_slopes(zero_cycle, Fraction(1, 10**6)), ones)[0] is INF:
        fail("the unshifted slopes should misread the cycle (+1, -1)")
    wide_cycle = Game(2, [MIN, MAX], [(0, 1, 2), (1, 0, -2)])
    if network_lfp(wide_cycle, coarse_slopes(wide_cycle), ones)[0] is INF:
        fail("eps = 1/(2 W') should misread the cycle (+2, -2)")
    for game in (zero_cycle, wide_cycle):
        if network_lfp(game, polynomial_slopes(game)[0], ones)[0] is not INF:
            fail("the polynomial encoding misreads a zero-mean cycle")
    unshifted = coarse = tried = 0
    while tried < count:
        game = random_game(rng, rng.randint(1, 4), rng.randint(1, 2), rng.choice([1, 2, 3]))
        if not small(game, 300):
            continue
        val = values(game)
        ones = [Fraction(1)] * len(game.edges)
        y1 = network_lfp(game, unshifted_slopes(game, Fraction(1, 10**6)), ones)
        unshifted += any((y1[v] is not INF) != (val[v] < 0) for v in range(game.n))
        y2 = network_lfp(game, coarse_slopes(game), ones)
        coarse += any((y2[v] is not INF) != (val[v] < 0) for v in range(game.n))
        tried += 1
    if not unshifted or not coarse:
        fail("a broken variant went undetected on random games")
    print(f"Broken variants: both two-move cycles misread; on {tried} random games the "
          f"unshifted slopes err on {unshifted} and eps = 1/(2 W') on {coarse}.")


def part_converse(rng: random.Random, count: int) -> None:
    networks = finite = largest = 0
    start = time.time()
    while networks < count:
        n = rng.randint(1, 5)
        shape = random_game(rng, n, rng.randint(1, 3), 1)
        if not small(shape, 400):
            continue
        m = len(shape.edges)
        slopes = [Fraction(rng.randint(1, 12), rng.randint(1, 12)) for _ in range(m)]
        if rng.random() < 0.3:  # Force cycles whose slopes multiply to exactly 1.
            slopes = [Fraction(1) if rng.random() < 0.5 else g for g in slopes]
        offsets = [Fraction(rng.randint(1, 9), rng.randint(1, 9)) for _ in range(m)]
        y = network_lfp(shape, slopes, offsets)
        weights = converse_weights(shape, slopes)
        game = Game(n, list(shape.owner),
                    [(v, u, weights[i]) for i, (v, u, _) in enumerate(shape.edges)])
        val = values(game)
        if any((y[v] is not INF) != (val[v] < 0) for v in range(n)):
            fail(f"A2: converse misreads slopes {slopes} on {shape}")
        networks += 1
        finite += sum(x is not INF for x in y)
        largest = max(largest, max(abs(w).bit_length() for w in weights))
    print(f"A2, converse ({time.time() - start:.1f} s): {networks} networks, {finite} finite "
          f"values, weights of at most {largest} bits.")


def part_gates(rng: random.Random, count_enumerated: int, count_solver: int) -> None:
    start = time.time()
    enumerated = light = 0
    while enumerated < count_enumerated:
        game = random_game(rng, rng.randint(1, 3), rng.randint(1, 2), rng.choice([1, 2, 5]))
        val = values(game)
        for v in range(game.n):
            h = gated(game, v)
            if not small(h, 20000):
                break
            if all(x < 0 for x in values(h)) != (val[v] < 0):
                fail(f"gates: Min wins everywhere in the gated game differs at {v}: {game}")
            # A reset of weight 0 lets cycles through it decide the gated game.
            light += all(x < 0 for x in values(gated(game, v, 0))) != (val[v] < 0)
        else:
            enumerated += 1
    if not light:
        fail("gates with a reset of weight 0 were never wrong")
    solved = 0
    while solved < count_solver:
        game = random_game(rng, rng.randint(1, 6), rng.randint(1, 3), rng.choice([1, 3, 10, 1000]))
        if not small(game, 3000):
            continue
        val = values(game)
        if min_wins_by_solver(game) != [x < 0 for x in val]:
            fail(f"gates: the min-max solver's winners differ from enumeration on {game}")
        solved += 1
    print(f"Gates ({time.time() - start:.1f} s): Min wins at v iff Min wins everywhere in the "
          f"gated game on {enumerated} games by enumeration (a reset of weight 0 errs at "
          f"{light} vertices); the min-max solver returns every winner on {solved} games.")


# --- Result B: the family lam^w ------------------------------------------------------------

ORDER = 4  # Germ coefficients of eps^-1 .. eps^(ORDER - 1).


def binomial_series(s: int, length: int) -> list[Fraction]:
    out, c = [], Fraction(1)
    for r in range(length):
        out.append(c)
        c = c * (s - r) / (r + 1)
    return out


def series_product(a, b):
    out = [Fraction(0)] * len(a)
    for i, x in enumerate(a):
        if x:
            for j in range(len(a) - i):
                out[i + j] += x * b[j]
    return out


def series_inverse(a):
    out = [Fraction(0)] * len(a)
    out[0] = 1 / a[0]
    for k in range(1, len(a)):
        out[k] = -sum(a[j] * out[k - j] for j in range(1, k + 1)) / a[0]
    return out


def pair_germ(game: Game, choice, v):
    """Coefficients of eps^-1 .. eps^(ORDER-1) of the pair value at lam = 1 + eps, or None
    when the pair value is infinite (cycle weight >= 0)."""
    length = ORDER + 1
    moves, k = lasso(game, choice, v)
    weights = [game.edges[e][2] for e in moves]
    total = sum(weights[k:])
    if total >= 0:
        return None
    numerator, t = [Fraction(0)] * length, 0
    for w in weights[k:]:
        numerator = [x + y for x, y in zip(numerator, binomial_series(t, length))]
        t += w
    tail = binomial_series(total, length + 1)
    cycle = series_product(numerator, series_inverse([-tail[r + 1] for r in range(length)]))
    prefix, s = [Fraction(0)] * length, 0
    for w in weights[:k]:
        prefix = [x + y for x, y in zip(prefix, binomial_series(s, length))]
        s += w
    scaled = series_product(binomial_series(s, length), cycle)
    return tuple([scaled[0]] + [scaled[j + 1] + prefix[j] for j in range(ORDER)])


def germ_min_max(game: Game, v):
    best = None
    for tau in game.strategies(MIN):
        worst: tuple | None = ()
        for sigma in game.strategies(MAX):
            germ = pair_germ(game, combine(game, sigma, tau), v)
            if germ is None:
                worst = None
                break
            worst = max(worst, germ)
        if worst is not None and (best is None or worst < best):
            best = worst
    return best


def largest_prefix_values(game: Game) -> list:
    """min over tau of max over sigma of the largest prefix sum of the play, infinite when its
    cycle is not negative."""
    result = []
    for v in range(game.n):
        best = INF
        for tau in game.strategies(MIN):
            worst = -1
            for sigma in game.strategies(MAX):
                moves, k = lasso(game, combine(game, sigma, tau), v)
                weights = [game.edges[e][2] for e in moves]
                if sum(weights[k:]) >= 0:
                    worst = INF
                    break
                peak, s = 0, 0
                for w in weights + weights[k:]:
                    s += w
                    peak = max(peak, s)
                worst = max(worst, peak)
            if worst is not INF and (best is INF or worst < best):
                best = worst
        result.append(best)
    return result


def part_b(rng: random.Random, count: int) -> None:
    epsilons = [Fraction(1, 10**j) for j in (2, 3, 4, 5, 6)]
    large = [Fraction(2), Fraction(10), Fraction(100), Fraction(1000)]
    games = finite = 0
    worst_gap = 0.0
    start = time.time()
    while games < count:
        n = rng.randint(1, 6)
        game = random_game(rng, n, rng.randint(1, 3), rng.choice([1, 2, 3, 4]))
        if not small(game, 400):
            continue
        val = values(game)
        peaks = largest_prefix_values(game)
        ones = [Fraction(1)] * len(game.edges)
        y = {}
        for lam in [1 + e for e in epsilons] + large:
            y[lam] = network_lfp(game, [lam ** w for _, _, w in game.edges], ones)
            if any((y[lam][v] is not INF) != (val[v] < 0) for v in range(n)):
                fail(f"B: finiteness depends on lam = {lam} for {game}")
        for v in range(n):
            if val[v] >= 0:
                if peaks[v] is not INF:
                    fail(f"B: finite peak at a Max-winning vertex of {game}")
                continue
            finite += 1
            target = -1 / val[v]
            errors = [abs(e * y[1 + e][v] - target) for e in epsilons]
            if not (errors[-1] < Fraction(1, 1000) and
                    all(errors[i + 1] <= errors[i] for i in range(len(errors) - 1))):
                fail(f"B: (lam - 1) y does not approach -1/val at {v} of {game}")
            gaps = []
            for lam in large:
                if y[lam][v] < lam ** peaks[v]:
                    fail(f"B: y below lam^peak at {v} of {game}")
                yv = y[lam][v]
                gaps.append((math.log(yv.numerator) - math.log(yv.denominator)) / math.log(lam)
                            - peaks[v])
            if not (gaps[-1] < 0.25 and all(gaps[i + 1] <= gaps[i] + 1e-12
                                            for i in range(len(gaps) - 1))):
                fail(f"B: log_lam y does not approach the peak at {v} of {game}")
            worst_gap = max(worst_gap, gaps[-1])
            germ = germ_min_max(game, v)
            if germ is None or germ[0] != target:
                fail(f"B: germ leading coefficient {germ} against {target} at {v} of {game}")
            for e in (Fraction(1, 10**4), Fraction(1, 10**5)):
                predicted = sum(c * e ** (j - 1) for j, c in enumerate(germ))
                if abs(y[1 + e][v] - predicted) > 10**6 * e ** ORDER:
                    fail(f"B: the germ does not predict y at {v} of {game}")
        games += 1
    print(f"B, slopes lam^w ({time.time() - start:.1f} s): {games} games, {finite} finite "
          f"vertices, 9 values of lam each; largest gap of log_lam y above the peak at "
          f"lam = 1000: {worst_gap:.3f}.")


def main() -> None:
    quick = "--quick" in sys.argv
    rng = random.Random(20261128)
    start = time.time()
    part_a1(rng, 500 if quick else 6000)
    part_broken(rng, 300 if quick else 2000)
    part_converse(rng, 200 if quick else 1500)
    part_gates(rng, 20 if quick else 200, 40 if quick else 600)
    part_b(rng, 60 if quick else 1000)
    print(f"All checks passed in {time.time() - start:.1f} s.")


if __name__ == "__main__":
    main()
