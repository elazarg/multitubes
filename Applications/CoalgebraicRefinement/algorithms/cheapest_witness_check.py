#!/usr/bin/env python3
"""Independent checks of cheapest_witness against walk enumeration and fixed-point iteration."""

import argparse
from fractions import Fraction as Q
from random import Random
from time import perf_counter

from cheapest_witness import (
    barcode, cheapest_through_edges, cheapest_witness, cost_filtration, demo, distinguishing_word,
    solve_graph, transport,
)


def apply(matrix, vector):
    return tuple(sum((a * b for a, b in zip(row, vector)), Q(0)) for row in matrix)


def pair(left, right):
    return sum((a * b for a, b in zip(left, right)), Q(0))


def rank(vectors):
    """Rank by Gaussian elimination on a fresh copy, without pivot bookkeeping."""
    rows = [list(v) for v in vectors if any(v)]
    result = 0
    width = len(rows[0]) if rows else 0
    for column in range(width):
        pivot = next((r for r in range(result, len(rows)) if rows[r][column]), None)
        if pivot is None:
            continue
        rows[result], rows[pivot] = rows[pivot], rows[result]
        lead = rows[result]
        for r in range(len(rows)):
            if r != result and rows[r][column]:
                factor = rows[r][column] / lead[column]
                rows[r] = [x - factor * y for x, y in zip(rows[r], lead)]
        result += 1
    return result


def basis(vectors):
    """A maximal independent subfamily, chosen greedily."""
    chosen = []
    for v in vectors:
        if rank(chosen + [v]) > len(chosen):
            chosen.append(v)
    return chosen


def low_rank(rng, rows, columns):
    """A random integer matrix, often singular: zero, rank one, or full random."""
    kind = rng.random()
    if kind < 0.1:
        return [[0] * columns for _ in range(rows)]
    if kind < 0.45:
        left = [rng.randint(-2, 2) for _ in range(rows)]
        right = [rng.randint(-2, 2) for _ in range(columns)]
        return [[a * b for b in right] for a in left]
    return [[rng.randint(-2, 2) for _ in range(columns)] for _ in range(rows)]


def random_transport(rng, cost_choices):
    n = rng.randint(1, 4)
    dims = [rng.randint(1, 3) for _ in range(n)]
    edges = []
    for _ in range(rng.randint(1, 6)):
        u, v = rng.randrange(n), rng.randrange(n)
        edges.append((u, v, low_rank(rng, dims[v], dims[u]), rng.choice(cost_choices)))
    seeds = []
    for v in rng.sample(range(n), rng.randint(1, n)):
        for _ in range(rng.randint(1, 2)):
            seeds.append((v, [rng.randint(-1, 1) for _ in range(dims[v])], rng.choice([0, 0, 1])))
    targets = {v: tuple(Q(rng.randint(-1, 1)) for _ in range(dims[v]))
               for v in rng.sample(range(n), rng.randint(1, n))}
    return dims, edges, seeds, targets


def enumerate_walks(dims, edges, seeds, bound):
    """Every (vertex, vector, cost, seed, edge list) with cost at most bound; positive costs."""
    assert all(Q(c) > 0 for *_, c in edges)
    found = []
    stack = [(v, tuple(Q(x) for x in vec), Q(c), i, ()) for i, (v, vec, c) in enumerate(seeds)]
    while stack:
        v, vector, cost, seed, walk = stack.pop()
        if cost > bound:
            continue
        found.append((v, vector, cost, seed, walk))
        for index, (u, w, matrix, c) in enumerate(edges):
            if u == v:
                stack.append((w, apply(matrix, vector), cost + Q(c), seed, walk + (index,)))
    return found


def fixed_point_levels(dims, edges, seeds, scale, top):
    """Spans V_v(k / scale) for k = 0..top by iterating each level to a fixed point.

    Level k collects seeds of scaled cost at most k and images from level k - c of edges with
    scaled cost c >= 1, then closes under the zero-cost edges. Costs must be multiples of
    1 / scale.
    """
    levels = []
    for k in range(top + 1):
        spans = [[] for _ in dims]
        for v, vec, c in seeds:
            if Q(c) * scale <= k:
                spans[v].append(tuple(Q(x) for x in vec))
        for u, w, matrix, c in edges:
            step = Q(c) * scale
            assert step.denominator == 1
            if 1 <= step <= k:
                spans[w].extend(apply(matrix, x) for x in levels[k - int(step)][u])
        spans = [basis(s) for s in spans]
        changed = True
        while changed:
            changed = False
            for u, w, matrix, c in edges:
                if Q(c) == 0:
                    for x in spans[u]:
                        image = apply(matrix, x)
                        if rank(spans[w] + [image]) > len(spans[w]):
                            spans[w].append(image)
                            changed = True
        levels.append(spans)
    return levels


def reachable_span(dims, edges, seeds):
    """The span of all walk vectors, ignoring costs."""
    return fixed_point_levels(dims, [(u, w, m, 0) for u, w, m, _ in edges],
                              [(v, x, 0) for v, x, _ in seeds], 1, 0)[0]


def replay(dims, edges, seeds, seed, walk):
    """Recompute a walk's finish, vector and cost directly from the input data."""
    v, vector, cost = seeds[seed]
    vector = tuple(Q(x) for x in vector)
    cost = Q(cost)
    for index in walk:
        u, w, matrix, c = edges[index]
        assert u == v, "walk is not composable"
        v, vector, cost = w, apply(matrix, vector), cost + Q(c)
    return v, vector, cost


def check_witness(dims, edges, seeds, targets, witness):
    v, vector, cost = replay(dims, edges, seeds, witness.seed, witness.edges)
    assert v == witness.vertex and vector == witness.vector and cost == witness.cost
    assert pair(targets[v], vector) == witness.value != 0
    assert len(witness.edges) <= sum(dims) - 1


def solve(dims, edges, seeds, targets):
    checked_edges, checked_seeds = transport(dims, edges, seeds)
    accepted = cost_filtration(dims, checked_edges, checked_seeds)
    pushes = len(seeds) + sum(sum(1 for e in edges if e[0] == a.vertex) for a in accepted)
    assert pushes <= len(seeds) + sum(dims[u] for u, *_ in edges)
    for vertex_costs in barcode(dims, accepted):
        assert vertex_costs == sorted(vertex_costs)
    return accepted, cheapest_witness(accepted, targets)


def enumerated_cases(count, rng):
    """Positive costs, including halves: compare with exhaustive walk enumeration."""
    stats = {"instances": 0, "thresholds": 0, "witnesses": 0, "beyond_bound": 0}
    for _ in range(count):
        halves = rng.random() < 0.3
        choices = [Q(1, 2), Q(1), Q(3, 2)] if halves else [1, 2, 3]
        bound = Q(3) if halves else Q(6)
        dims, edges, seeds, targets = random_transport(rng, choices)
        accepted, witness = solve(dims, edges, seeds, targets)
        walks = enumerate_walks(dims, edges, seeds, bound)
        grid = [Q(k, 2) for k in range(int(2 * bound) + 1)]
        for v in range(len(dims)):
            for c in grid:
                mine = [a.vector for a in accepted if a.vertex == v and a.cost <= c]
                assert len(mine) == rank(mine)
                assert len(mine) == rank([x for (w, x, cc, *_) in walks if w == v and cc <= c])
                stats["thresholds"] += 1
        hits = [cc for (w, x, cc, *_) in walks if w in targets and pair(targets[w], x)]
        if hits:
            assert witness is not None and witness.cost == min(hits)
            stats["witnesses"] += 1
        else:
            assert witness is None or witness.cost > bound
            stats["beyond_bound"] += witness is not None
        if witness is not None:
            check_witness(dims, edges, seeds, targets, witness)
        stats["instances"] += 1
    return stats


def zero_cost_cases(count, rng):
    """Zero costs allowed: compare with level-by-level fixed-point iteration."""
    stats = {"instances": 0, "thresholds": 0, "witnesses": 0, "none": 0}
    for _ in range(count):
        dims, edges, seeds, targets = random_transport(rng, [0, 0, 1, 2])
        accepted, witness = solve(dims, edges, seeds, targets)
        top = 8
        levels = fixed_point_levels(dims, edges, seeds, 1, top)
        for v in range(len(dims)):
            for c in range(top + 1):
                mine = [a.vector for a in accepted if a.vertex == v and a.cost <= c]
                assert len(mine) == rank(mine) == len(levels[c][v])
                assert rank(mine + levels[c][v]) == len(mine)
                stats["thresholds"] += 1
        whole = reachable_span(dims, edges, seeds)
        if all(pair(f, x) == 0 for v, f in targets.items() for x in whole[v]):
            assert witness is None
            stats["none"] += 1
        else:
            first = next(c for c in range(top + 1)
                         if any(pair(f, x) for v, f in targets.items() for x in levels[c][v]))
            assert witness is not None and witness.cost == first
            check_witness(dims, edges, seeds, targets, witness)
            stats["witnesses"] += 1
        stats["instances"] += 1
    return stats


def random_automaton(rng, size, alphabet):
    return {
        "initial": [rng.randint(-1, 2) for _ in range(size)],
        "letters": {a: low_rank(rng, size, size) for a in alphabet},
        "final": [rng.randint(-1, 2) for _ in range(size)],
    }


def inverse(matrix):
    n = len(matrix)
    rows = [[Q(x) for x in row] + [Q(i == j) for j in range(n)] for i, row in enumerate(matrix)]
    for column in range(n):
        pivot = next(r for r in range(column, n) if rows[r][column])
        rows[column], rows[pivot] = rows[pivot], rows[column]
        lead = rows[column][column]
        rows[column] = [x / lead for x in rows[column]]
        for r in range(n):
            if r != column and rows[r][column]:
                factor = rows[r][column]
                rows[r] = [x - factor * y for x, y in zip(rows[r], rows[column])]
    return [row[n:] for row in rows]


def multiply(left, right):
    return [[sum((a * b for a, b in zip(row, col)), Q(0)) for col in zip(*right)] for row in left]


def equivalent_copy(rng, aut, alphabet):
    """A random change of basis, then one redundant state with zero final weight."""
    n = len(aut["initial"])
    while True:
        change = [[Q(rng.randint(-2, 2)) for _ in range(n)] for _ in range(n)]
        if rank(change) == n:
            break
    back = inverse(change)
    initial = multiply([[Q(x) for x in aut["initial"]]], change)[0]
    final = [row[0] for row in multiply(back, [[Q(x)] for x in aut["final"]])]
    letters = {}
    for a in alphabet:
        core = multiply(multiply(back, [[Q(x) for x in r] for r in aut["letters"][a]]), change)
        letters[a] = [row + [Q(rng.randint(-2, 2))] for row in core]
        letters[a].append([Q(0)] * n + [Q(rng.randint(-2, 2))])
    copy = {"initial": initial + [Q(0)], "letters": letters, "final": final + [Q(0)]}
    order = list(range(n + 1))
    rng.shuffle(order)
    return {
        "initial": [str(copy["initial"][i]) for i in order],
        "letters": {a: [[str(m[i][j]) for j in order] for i in order]
                    for a, m in copy["letters"].items()},
        "final": [str(copy["final"][i]) for i in order],
    }


def perturbed(rng, aut, alphabet):
    copy = {"initial": list(aut["initial"]), "final": list(aut["final"]),
            "letters": {a: [list(r) for r in m] for a, m in aut["letters"].items()}}
    n = len(copy["initial"])
    if rng.random() < 0.3:
        copy["final"][rng.randrange(n)] += rng.choice([-1, 1])
    else:
        matrix = copy["letters"][rng.choice(alphabet)]
        matrix[rng.randrange(n)][rng.randrange(n)] += rng.choice([-1, 1])
    return copy


def weight(aut, word):
    row = [Q(x) for x in aut["initial"]]
    for letter in word:
        matrix = [[Q(x) for x in r] for r in aut["letters"][letter]]
        row = [sum((row[i] * matrix[i][j] for i in range(len(row))), Q(0))
               for j in range(len(row))]
    return pair(row, [Q(x) for x in aut["final"]])


def words_upto(alphabet, costs, bound):
    stack = [((), Q(0))]
    while stack:
        word, cost = stack.pop()
        yield word, cost
        for a in alphabet:
            if cost + costs[a] <= bound:
                stack.append((word + (a,), cost + costs[a]))


def difference_as_graph(left, right, alphabet, costs):
    """The difference transport, built independently: one vertex, loops act on columns."""
    n1, n2 = len(left["initial"]), len(right["initial"])
    edges = []
    for a in alphabet:
        matrix = [[Q(0)] * (n1 + n2) for _ in range(n1 + n2)]
        for i in range(n1):
            for j in range(n1):
                matrix[j][i] = Q(left["letters"][a][i][j])
        for i in range(n2):
            for j in range(n2):
                matrix[n1 + j][n1 + i] = Q(right["letters"][a][i][j])
        edges.append((0, 0, matrix, costs[a]))
    seed = [Q(x) for x in left["initial"]] + [Q(x) for x in right["initial"]]
    functional = [Q(x) for x in left["final"]] + [-Q(x) for x in right["final"]]
    return [n1 + n2], edges, [(0, seed, 0)], functional


def automaton_cases(count, rng):
    stats = {"pairs": 0, "equivalent": 0, "distinguished": 0, "zero_cost_letters": 0}
    for index in range(count):
        alphabet = ["a", "b", "c"][: rng.randint(1, 3)]
        zero = index % 3 == 2
        costs = {a: Q(rng.choice([0, 1, 2] if zero else [1, 2, 3])) for a in alphabet}
        left = random_automaton(rng, rng.randint(1, 3), alphabet)
        right = (equivalent_copy if index % 3 == 0 else perturbed)(rng, left, alphabet)
        result = distinguishing_word({"alphabet": alphabet, "costs": costs,
                                      "left": left, "right": right})
        dims, edges, seeds, functional = difference_as_graph(left, right, alphabet, costs)
        whole = reachable_span(dims, edges, seeds)[0]
        truly_equivalent = all(pair(functional, x) == 0 for x in whole)
        if index % 3 == 0:
            assert truly_equivalent
        assert result["equivalent"] == truly_equivalent
        if truly_equivalent:
            for word, _ in words_upto(alphabet, {a: 1 for a in alphabet}, 4):
                assert weight(left, word) == weight(right, word)
            stats["equivalent"] += 1
        else:
            word = result["word"]
            assert result["left"] == weight(left, word) != weight(right, word) == result["right"]
            assert result["cost"] == sum((costs[a] for a in word), Q(0))
            assert len(word) <= len(left["initial"]) + len(right["initial"]) - 1
            if zero:
                levels = fixed_point_levels(dims, edges, seeds, 1, 12)
                first = next(c for c in range(13)
                             if any(pair(functional, x) for x in levels[c][0]))
                assert result["cost"] == first
            else:
                best = min(c for w, c in words_upto(alphabet, costs, result["cost"])
                           if weight(left, w) != weight(right, w))
                assert best == result["cost"]
            stats["distinguished"] += 1
        stats["zero_cost_letters"] += zero
        stats["pairs"] += 1
    return stats


def through_edge_cases(count, rng):
    """Track whether the marked edge was used, then compute reachable spans on the doubled graph."""
    possible = impossible = 0
    for _ in range(count):
        dims, edges, seeds, targets = random_transport(rng, [0, Q(1, 2), 1, 2])
        checked, initial = transport(dims, edges, seeds)
        forward = cost_filtration(dims, checked, initial)
        answers = cheapest_through_edges(dims, checked, forward, targets)
        assert len(answers) == len(edges)
        n = len(dims)
        for mark, answer in enumerate(answers):
            doubled = []
            for i, (u, v, matrix, cost) in enumerate(edges):
                doubled.append((u, v + n if i == mark else v, matrix, cost))
                doubled.append((u + n, v + n, matrix, cost))

            def detected(spans):
                return any(pair(f, x) for v, f in targets.items() for x in spans[v + n])

            if answer is None:
                assert not detected(reachable_span(dims * 2, doubled, seeds))
                impossible += 1
                continue
            walk = answer["edges"]
            assert walk[answer["marked_position"]] == mark and len(walk) <= 2 * sum(dims) - 1
            v, x, cost = replay(dims, edges, seeds, answer["seed"], walk)
            assert answer["vertex"] == v and answer["cost"] == cost
            assert answer["value"] == pair(targets[v], x) != 0
            levels = fixed_point_levels(dims * 2, doubled, seeds, 2, int(2 * cost))
            assert detected(levels[-1]) and not any(map(detected, levels[:-1]))
            possible += 1
    return {"graphs": count, "witnesses": possible, "impossible": impossible}


def through_edge_fixture():
    # The only detected walk uses the marked loop twice. Its parallel zero map kills every walk.
    graph = {"dims": [3], "through_edges": True,
             "edges": [{"source": 0, "target": 0, "cost": "1/2",
                        "matrix": [[0, 0, 0], [1, 0, 0], [0, 1, 0]]},
                       {"source": 0, "target": 0, "cost": 0, "matrix": [[0] * 3] * 3}],
             "seeds": [{"vertex": 0, "vector": [1, 0, 0], "cost": "1/2"}],
             "targets": [{"vertex": 0, "functional": [0, 0, 1]}]}
    live, dead = solve_graph(graph)["through_edges"]
    assert live["edges"] == [0, 0] and live["cost"] == Q(3, 2) and live["value"] == 1
    assert dead is None
    assert solve_graph(dict(graph, targets=[]))["through_edges"] == [None, None]
    assert solve_graph(dict(graph, seeds=[]))["through_edges"] == [None, None]
    assert solve_graph(dict(graph, edges=[]))["through_edges"] == []


def fixtures():
    data = demo()
    result = distinguishing_word(data)
    assert result["word"] == ["a", "a"] and result["cost"] == 2
    assert (result["left"], result["right"]) == (1, Q(1, 2))
    data["costs"] = {"a": 1, "b": 1}
    result = distinguishing_word(data)
    assert result["word"] == ["b"] and (result["left"], result["right"]) == (1, 2)
    same = distinguishing_word({"alphabet": ["a"], "costs": {"a": 0},
                                "left": data["left"], "right": data["left"]})
    assert same["equivalent"]


def benchmark():
    """Distinguish a 2^k-word counter from its copy differing only on the word a^(2^k - 1)."""
    for k in (3, 4, 5):
        size = 2 ** k
        shift = [[int(j == i + 1) for j in range(size)] for i in range(size)]
        left = {"initial": [1] + [0] * (size - 1), "letters": {"a": shift, "b": shift},
                "final": [0] * (size - 1) + [1]}
        right = {"initial": left["initial"], "letters": {"a": shift, "b": shift},
                 "final": [0] * size}
        start = perf_counter()
        result = distinguishing_word({"alphabet": ["a", "b"], "costs": {"a": 1, "b": "1/2"},
                                      "left": left, "right": right})
        assert result["word"] == ["b"] * (size - 1)
        print(f"{2 * size:4} states, word length {size - 1:3}, "
              f"{perf_counter() - start:.3f}s")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bench", action="store_true")
    args = parser.parse_args()
    fixtures()
    rng = Random(20261127)
    print("enumerated walks:", enumerated_cases(400, rng))
    print("zero costs:", zero_cost_cases(200, rng))
    print("automaton pairs:", automaton_cases(300, rng))
    through_edge_fixture()
    print("through each edge:", through_edge_cases(200, Random(4123)))
    if args.bench:
        benchmark()


if __name__ == "__main__":
    main()
