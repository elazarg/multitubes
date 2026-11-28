#!/usr/bin/env python3
"""Reproduce the iteration counts of Howard's algorithm on the lower-bound families.

  - Asadi, Chatterjee and de Raaij: (n^2 + 7n - 8)/2 improvements, n = 2..15.
  - Zhong and Ye, average reward, d = 1..6: Lemma 5.2 (the policy after 3k - 1 improvements
    contains the encoded closed walk C_k), the iteration counts, no vertex at its optimal mean
    before iteration 6*2^d - 6, and no tie along the run.  The CCGMQ rule on the same family.
  - The gated family, d = 1..5: every admissible CCGMQ run is forced (one admissible choice at
    every step, distinct closed-walk means in every policy) and takes 6*2^d + 3 improvements
    for d >= 2; rule lex and the max-plus matrix collapse give the same counts.
  - Random small graphs: Theorems B, C, D and Proposition N of the note.
  - With --discounted: the discounted Zhong-Ye family for d = 3 (Lemma 3.1) and bridge B2,
    Howard's run reproduced by the least-fixed-point evaluation of max_coupled_networks.py.
  - With --large: the Zhong-Ye family for d = 7, 8 and the gated family for d = 6..8.
Any failure exits with status 1.

usage: python3 howard_iterations_check.py [--quick] [--large] [--discounted]
"""

from __future__ import annotations

import sys
import time
from fractions import Fraction
from itertools import product
from pathlib import Path
from random import Random

from howard_iterations import (acdr, collapse, counting_policy, discounted_howard,
                               discounted_values, encoded_cycle, gated, optimal_means, run,
                               strongly_connected, zhong_ye, zhong_ye_discounted)


def fail(message: str) -> None:
    print(f"FAILED: {message}")
    sys.exit(1)


def expected_count(d: int) -> int:
    """Improvements of the gated family."""
    return 14 if d == 1 else 6 * 2 ** d + 3


def zhong_ye_count(d: int) -> int:
    """Improvements of rule lex on the Zhong-Ye family, as computed (Lemma 5.2 needs fewer)."""
    return {1: 13, 8: 1542}.get(d, 6 * 2 ** d + 3)


def check_structure(moves, result, rule: str, label: str) -> None:
    """Theorems B, C and D on one run."""
    n = len(moves)
    limit = n - 1 if rule == "lex" else 2 * n - 2
    if result.longest_without_creation > limit:
        fail(f"{label}: {result.longest_without_creation} steps without creating a closed walk")
    if rule == "ccgmq" and (result.creations_in_gain_steps or result.longest_gain_run > n - 1
                            or result.longest_bias_run_without_creation > n - 1):
        fail(f"{label}: Theorem B's phases fail")
    if result.longest_without_mean_increase > n - 1:
        fail(f"{label}: {result.longest_without_mean_increase} steps without a mean increase")
    if strongly_connected(moves) and result.longest_without_top_increase > 2 * n - 2:
        fail(f"{label}: {result.longest_without_top_increase} steps without a larger top mean")
    if result.final_mean != optimal_means(moves):
        fail(f"{label}: Howard did not end at the optimal means")


def part_acdr() -> None:
    start = time.time()
    counts = []
    for n in range(2, 16):
        moves, policy = acdr(n)
        if len(moves) != 2 * n or sum(map(len, moves)) != (5 * n * n + n) // 2:
            fail(f"ACDR n = {n}: wrong size")
        result = run(moves, policy, rule="lex")
        if result.iterations != (n * n + 7 * n - 8) // 2:
            fail(f"ACDR n = {n}: {result.iterations} improvements")
        check_structure(moves, result, "lex", f"ACDR n = {n}")
        counts.append(result.iterations)
    print(f"Asadi-Chatterjee-de Raaij, n = 2..15 ({time.time() - start:.1f} s): improvements "
          f"{counts} = (n^2 + 7n - 8)/2, so (n^2 + 7n - 6)/2 policies including the first.")


def part_zhong_ye(sizes) -> None:
    start = time.time()
    lex, best, first = [], [], []
    for d in sizes:
        moves, policy, _, at = zhong_ye(d)
        if (len(moves), sum(map(len, moves)), max(map(len, moves))) != (44 * d, 143 * d, 4) \
                or not strongly_connected(moves):
            fail(f"Zhong-Ye d = {d}: wrong shape")
        result = run(moves, policy, rule="lex", keep_trace=True)
        for k in range(1, 2 ** (d + 1) - 1):
            step = 3 * k - 1
            if step >= len(result.trace) or encoded_cycle(d, k, at) not in result.trace[step][2]:
                fail(f"Zhong-Ye d = {d}: Lemma 5.2 fails at C_{k}")
        optimum = optimal_means(moves)
        first_optimal = next(t for t, (_, mean, _) in enumerate(result.trace)
                             if any(m == o for m, o in zip(mean, optimum)))
        if first_optimal < 6 * 2 ** d - 6:
            fail(f"Zhong-Ye d = {d}: a vertex is optimal at iteration {first_optimal}")
        if result.iterations != zhong_ye_count(d) or result.ambiguous_steps:
            fail(f"Zhong-Ye d = {d}: {result.iterations} improvements, "
                 f"{result.ambiguous_steps} ambiguous steps")
        check_structure(moves, result, "lex", f"Zhong-Ye d = {d}")
        lex.append(result.iterations)
        if d > 6:
            continue
        for sub, store in (("lexbest", best), ("first", first)):
            other = run(moves, policy, rule="ccgmq", sub=sub, norm="ccgmqwalk")
            check_structure(moves, other, "ccgmq", f"Zhong-Ye d = {d}, CCGMQ {sub}")
            store.append(other.iterations)
    known = {1: 14, 2: 27, 3: 51, 4: 99, 5: 195, 6: 388}
    if best != [known[d] for d in sizes if d <= 6] or max(first, default=0) > 12:
        fail(f"Zhong-Ye under CCGMQ: best-bias {best}, first-index {first}")
    ccgmq = (f"; CCGMQ takes {best} with the best-bias choice and {first} with the first index"
             if best else "")
    print(f"Zhong-Ye, d = {list(sizes)} ({time.time() - start:.1f} s): Lemma 5.2 holds; rule lex "
          f"takes {lex} improvements, with no tie and no vertex optimal before 6*2^d - 6{ccgmq}.")


def forced(moves, policy, sub: str, tiebreak: str):
    return run(moves, policy, rule="ccgmq", sub=sub, norm="ccgmqwalk", tiebreak=tiebreak)


def part_gated(sizes) -> None:
    start = time.time()
    counts = []
    for d in sizes:
        moves, policy = gated(d)
        shape = (len(moves), sum(map(len, moves)), max(map(len, moves)),
                 sum(map(len, collapse(moves))))
        if shape != (55 * d, 154 * d, 3, 146 * d) or not strongly_connected(moves):
            fail(f"gated d = {d}: shape {shape}")
        for sub, tiebreak in product(("lexbest", "first"), ("least", "greatest")):
            result = forced(moves, policy, sub, tiebreak)
            if (result.iterations != expected_count(d) or result.ambiguous_steps
                    or not result.distinct_cycle_means):
                fail(f"gated d = {d}, CCGMQ {sub}/{tiebreak}: {result.iterations} improvements,"
                     f" {result.ambiguous_steps} ambiguous steps")
            check_structure(moves, result, "ccgmq", f"gated d = {d}")
        lex = run(moves, policy, rule="lex")
        squashed = collapse(moves)
        squashed_policy = [[t for t, _ in squashed[v]].index(moves[v][policy[v]][0])
                           for v in range(len(moves))]
        matrix = run(squashed, squashed_policy, rule="ccgmq", sub="first", norm="ccgmqwalk")
        if lex.iterations != expected_count(d) or matrix.iterations != expected_count(d):
            fail(f"gated d = {d}: lex {lex.iterations}, matrix {matrix.iterations}")
        counts.append(expected_count(d))
    print(f"Gated family, d = {list(sizes)} ({time.time() - start:.1f} s): every admissible CCGMQ "
          f"run is forced and takes {counts} improvements; rule lex and the max-plus matrix "
          f"agree.")


def random_moves(rng: Random, n: int, degree: int, weights) -> list:
    return [[(t, Fraction(rng.choice(weights))) for t in sorted(rng.sample(range(n), degree))]
            for _ in range(n)]


def part_random(rng: Random, trials: int) -> None:
    start = time.time()
    runs = differing = degenerate = 0
    for trial in range(trials):
        n = rng.randint(3, 8)
        degree = rng.randint(2, min(3, n))
        weights = rng.choice([[0, 1], [0, 1, 2], list(range(-3, 4)), list(range(-30, 31))])
        moves = random_moves(rng, n, degree, weights)
        policy = [rng.randrange(degree) for _ in range(n)]
        for rule, norms in (("lex", ("first0", "inherit", "ccgmqwalk")),
                            ("ccgmq", ("inherit", "first0", "ccgmqwalk"))):
            results = [run(moves, policy, rule=rule, sub="first", norm=norm, keep_trace=True)
                       for norm in norms]
            check_structure(moves, results[0], rule, f"random graph {trial}, {rule}")
            if results[0].monotonicity_violations:
                fail(f"random graph {trial}, {rule}: mean and bias not monotone")
            paths = [[p for p, _, _ in r.trace] for r in results]
            same = all(p == paths[0] for p in paths)
            if results[0].distinct_cycle_means and not same:
                fail(f"random graph {trial}, {rule}: Proposition N fails")
            degenerate += not results[0].distinct_cycle_means
            differing += not same
            runs += 1
    exhaustive = 0
    for entries in product((0, 1), repeat=9):
        moves = [[(t, Fraction(entries[3 * v + t])) for t in range(3)] for v in range(3)]
        for policy in product(range(3), repeat=3):
            for rule in ("lex", "ccgmq"):
                result = run(moves, policy, rule=rule, sub="first",
                             norm="first0" if rule == "lex" else "inherit")
                check_structure(moves, result, rule, f"3 x 3 matrix {entries}")
                exhaustive += 1
    print(f"Random graphs ({time.time() - start:.1f} s): Theorems B, C and D and monotonicity "
          f"hold on {runs} runs and on all {exhaustive} runs over 3 x 3 matrices with entries "
          f"0, 1; Proposition N holds, and normalizations changed the run in {differing} of the "
          f"{degenerate} runs with equal closed-walk means in some policy.")


def part_discounted() -> None:
    sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "RiccatiFiltering"
                           / "algorithms"))
    import max_coupled_networks as library
    start = time.time()
    d = 3
    moves, policy, _, at, gamma = zhong_ye_discounted(d)
    visited = discounted_howard(moves, policy, gamma)
    if len(visited) - 1 < 5 * (2 ** d - 2) or any(
            5 * b >= len(visited) or visited[5 * b] != counting_policy(d, b, policy, at)
            for b in range(2 ** d - 1)):
        fail("discounted Zhong-Ye: Lemma 3.1 fails")
    # Bridge B2: reverse every move into an edge with the affine map gamma*x + r, evaluate
    # each policy by its least fixed point above the previous iterate, improve strictly.
    edges, index = [], {}
    for v, choices in enumerate(moves):
        for a, (t, r) in enumerate(choices):
            index[(v, a)] = len(edges)
            edges.append(library.Edge(t, v, library.Mobius.make(gamma, r, 0, 1), f"{v}.{a}"))
    network = library.Network([str(v) for v in range(len(moves))], edges,
                              [Fraction(0)] * len(moves))
    choice = [index[(v, policy[v])] for v in range(len(moves))]
    values = library.evaluate(network, choice, [library.ZERO] * len(moves))
    sequence = [list(choice)]
    while True:
        improved, changed = list(choice), False
        for v, incoming in enumerate(network.incoming):
            best = values[v]
            for e in incoming:
                candidate = edges[e].mapping(values[edges[e].source])
                if library.compare(candidate, best) > 0:
                    best, improved[v], changed = candidate, e, True
        if not changed:
            break
        choice = improved
        values = library.evaluate(network, choice, values)
        sequence.append(list(choice))
    howard = [[index[(v, p[v])] for v in range(len(moves))] for p in visited]
    final = discounted_values(moves, visited[-1], gamma)
    if sequence != howard or any(library.compare(x, library.Surd(y)) != 0
                                 for x, y in zip(values, final)):
        fail("bridge B2: the library's strategy iteration departs from Howard's run")
    print(f"Discounted Zhong-Ye, d = {d}, {len(moves)} vertices ({time.time() - start:.1f} s): "
          f"Lemma 3.1 holds, {len(visited) - 1} iterations >= 5(2^d - 2); the least-fixed-point "
          f"evaluation of max_coupled_networks.py reproduces every policy and the final values.")


def main() -> None:
    quick = "--quick" in sys.argv
    rng = Random(20261128)
    start = time.time()
    part_acdr()
    part_zhong_ye(range(1, 5 if quick else 7))
    part_gated(range(1, 4 if quick else 6))
    part_random(rng, 100 if quick else 600)
    if "--large" in sys.argv:
        part_zhong_ye(range(7, 9))
        part_gated(range(6, 9))
    if "--discounted" in sys.argv:
        part_discounted()
    print(f"All checks passed in {time.time() - start:.1f} s.")


if __name__ == "__main__":
    main()
