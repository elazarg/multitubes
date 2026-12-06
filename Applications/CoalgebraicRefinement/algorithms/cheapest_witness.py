#!/usr/bin/env python3
"""Cost filtrations and cheapest witnesses for linear transports, exactly over the rationals.

A linear transport on a finite directed multigraph carries the fiber Q^d_v at vertex v. Edge e
from u to v carries a d_v x d_u matrix and a nonnegative rational cost. Seeds are vectors at
vertices with nonnegative costs. The solver accepts candidate vectors in cost order when they
enlarge the span at their vertex, and pushes images of accepted vectors only. The accepted
vectors of cost at most c span every walk vector of cost at most c, at every vertex.

The same solver finds a cheapest word distinguishing two weighted automata over Q.
"""

import argparse
from dataclasses import dataclass
from fractions import Fraction
from heapq import heappop, heappush
from itertools import count
import json


@dataclass(frozen=True, slots=True)
class Edge:
    source: int
    target: int
    matrix: tuple
    cost: Fraction


@dataclass(frozen=True, slots=True)
class Entry:
    """An accepted vector: the walk map of its walk applied to its seed."""
    cost: Fraction
    vertex: int
    vector: tuple
    seed: int
    parent: int | None = None
    edge: int | None = None


@dataclass(frozen=True, slots=True)
class Witness:
    cost: Fraction
    vertex: int
    seed: int
    edges: tuple
    vector: tuple
    value: Fraction


def rational(value):
    if type(value) not in (int, str, Fraction):
        raise ValueError("exact rational inputs must be integers, strings, or Fractions")
    return Fraction(value)


def vector_of(values, size, what):
    if not isinstance(values, (list, tuple)) or len(values) != size:
        raise ValueError(f"{what} must have length {size}")
    return tuple(rational(x) for x in values)


def cost_of(value, what):
    cost = rational(value)
    if cost < 0:
        raise ValueError(f"{what} must be nonnegative")
    return cost


def dot(left, right):
    return sum((x * y for x, y in zip(left, right)), Fraction(0))


def matvec(matrix, vector):
    return tuple(dot(row, vector) for row in matrix)


class Echelon:
    """Fully reduced row echelon basis of a subspace, keyed by pivot column."""

    def __init__(self):
        self.rows = {}

    def reduce(self, vector):
        vector = list(vector)
        for pivot, row in self.rows.items():
            factor = vector[pivot]
            if factor:
                vector = [x - factor * y for x, y in zip(vector, row)]
        return vector

    def insert(self, vector):
        """Add the vector to the span, returning False when it is already there."""
        vector = self.reduce(vector)
        pivot = next((i for i, x in enumerate(vector) if x), None)
        if pivot is None:
            return False
        lead = vector[pivot]
        vector = [x / lead for x in vector]
        for other, row in self.rows.items():
            factor = row[pivot]
            if factor:
                self.rows[other] = [x - factor * y for x, y in zip(row, vector)]
        self.rows[pivot] = vector
        return True


def transport(dims, edges, seeds):
    """Validate a linear transport given as plain Python data."""
    if not dims or any(type(d) is not int or d < 1 for d in dims):
        raise ValueError("dims must be a nonempty list of positive integers")
    n = len(dims)

    def vertex(value, what):
        if type(value) is not int or not 0 <= value < n:
            raise ValueError(f"{what} must be a vertex index below {n}")
        return value

    checked = []
    for index, (source, target, matrix, cost) in enumerate(edges):
        source, target = vertex(source, "edge source"), vertex(target, "edge target")
        if not isinstance(matrix, (list, tuple)) or len(matrix) != dims[target]:
            raise ValueError(f"edge {index} needs {dims[target]} matrix rows")
        rows = tuple(vector_of(row, dims[source], f"edge {index} rows") for row in matrix)
        checked.append(Edge(source, target, rows, cost_of(cost, f"edge {index} cost")))
    seeded = []
    for v, vector, cost in seeds:
        v = vertex(v, "seed vertex")
        seeded.append((v, vector_of(vector, dims[v], "seed vector"), cost_of(cost, "seed cost")))
    return tuple(checked), tuple(seeded)


def cost_filtration(dims, edges, seeds):
    """Accepted vectors in nondecreasing cost order, from validated edges and seeds.

    For every vertex v and threshold c, the accepted vectors at v of cost at most c form a
    basis of the span of all walk vectors at v of cost at most c.
    """
    outgoing = [[] for _ in dims]
    for index, edge in enumerate(edges):
        outgoing[edge.source].append(index)
    spans = [Echelon() for _ in dims]
    accepted = []
    heap = []
    tick = count()
    for index, (v, vector, cost) in enumerate(seeds):
        heappush(heap, (cost, next(tick), v, vector, index, None, None))
    while heap:
        cost, _, v, vector, seed, parent, via = heappop(heap)
        if not spans[v].insert(vector):
            continue
        accepted.append(Entry(cost, v, vector, seed, parent, via))
        here = len(accepted) - 1
        for index in outgoing[v]:
            edge = edges[index]
            heappush(heap, (cost + edge.cost, next(tick), edge.target,
                            matvec(edge.matrix, vector), seed, here, index))
    return accepted


def walk_of(accepted, index):
    """Seed index and chronological edge indices of an accepted vector's walk."""
    edges = []
    while accepted[index].parent is not None:
        edges.append(accepted[index].edge)
        index = accepted[index].parent
    return accepted[index].seed, tuple(reversed(edges))


def cheapest_witness(accepted, functionals):
    """Cheapest walk whose vector has nonzero value under the functional at its finish.

    `functionals` maps vertices to covectors. Returns None when every walk value vanishes.
    """
    for index, entry in enumerate(accepted):
        covector = functionals.get(entry.vertex)
        if covector is None:
            continue
        value = dot(covector, entry.vector)
        if value:
            seed, edges = walk_of(accepted, index)
            return Witness(entry.cost, entry.vertex, seed, edges, entry.vector, value)
    return None


def cheapest_through_edges(dims, edges, forward, functionals):
    """One minimum-cost detected walk through each edge, or None if none exists.

    forward is the cost filtration from the original seeds. Reverse paths start at an output
    functional and transport it by transposed matrices, retaining the original edge numbers.
    """
    outputs = list(functionals.items())
    reverse_edges = [Edge(e.target, e.source, tuple(zip(*e.matrix)), e.cost) for e in edges]
    backward = cost_filtration(dims, reverse_edges, [(v, f, 0) for v, f in outputs])

    prefixes = [[] for _ in dims]
    suffixes = [[] for _ in dims]
    for i, entry in enumerate(forward):
        prefixes[entry.vertex].append(i)
    for j, entry in enumerate(backward):
        suffixes[entry.vertex].append(j)

    result = []
    for mark, edge in enumerate(edges):
        best = None
        for i in prefixes[edge.source]:
            prefix = forward[i]
            image = matvec(edge.matrix, prefix.vector)
            for j in suffixes[edge.target]:
                suffix = backward[j]
                cost = prefix.cost + edge.cost + suffix.cost
                if best is not None and cost >= best[0]:
                    break
                value = dot(suffix.vector, image)
                if value:
                    best = cost, i, j, value
                    break  # Suffixes at this vertex are in nondecreasing cost order.
        if best is None:
            result.append(None)
            continue
        cost, i, j, value = best
        seed, before = walk_of(forward, i)
        output, reversed_after = walk_of(backward, j)
        result.append({"cost": cost, "seed": seed, "vertex": outputs[output][0],
                       "edges": [*before, mark, *reversed(reversed_after)],
                       "marked_position": len(before), "value": value})
    return result


def barcode(dims, accepted):
    """Acceptance costs at each vertex: the rank of V_v(c) jumps by one at each."""
    result = [[] for _ in dims]
    for entry in accepted:
        result[entry.vertex].append(entry.cost)
    return result


def automaton(data, alphabet, what):
    """Validate one automaton: initial row vector, final column vector, letter matrices."""
    initial = tuple(rational(x) for x in data["initial"])
    size = len(initial)
    if size < 1:
        raise ValueError(f"{what} needs at least one state")
    final = vector_of(data["final"], size, f"{what} final vector")
    letters = {}
    for letter in alphabet:
        matrix = data["letters"][letter]
        if len(matrix) != size:
            raise ValueError(f"{what} letter {letter} needs {size} rows")
        letters[letter] = tuple(vector_of(row, size, f"{what} letter {letter}") for row in matrix)
    return initial, letters, final


def difference_transport(left, right, alphabet, costs):
    """One-vertex transport whose walk values are weight differences of the two automata.

    The fiber is Q^(n1+n2). The loop for a letter applies the transpose of the block-diagonal
    letter matrix, so the walk vector of a word w is the column form of
    (alpha1 M1(w), alpha2 M2(w)), and the functional (eta1, -eta2) evaluates it to
    alpha1 M1(w) eta1 - alpha2 M2(w) eta2.
    """
    (a1, m1, f1), (a2, m2, f2) = left, right
    n1, n2 = len(a1), len(a2)
    zero = Fraction(0)
    edges = []
    for letter in alphabet:
        block = [list(row) + [zero] * n2 for row in m1[letter]]
        block += [[zero] * n1 + list(row) for row in m2[letter]]
        transpose = tuple(tuple(block[j][i] for j in range(n1 + n2)) for i in range(n1 + n2))
        edges.append(Edge(0, 0, transpose, costs[letter]))
    seeds = ((0, a1 + a2, Fraction(0)),)
    functional = f1 + tuple(-x for x in f2)
    return [n1 + n2], tuple(edges), seeds, {0: functional}


def word_weight(initial, letters, final, word):
    row = initial
    for letter in word:
        matrix = letters[letter]
        row = tuple(dot(row, column) for column in zip(*matrix))
    return dot(row, final)


def distinguishing_word(data):
    """Decide equivalence of two weighted automata and return a cheapest distinguishing word."""
    alphabet = list(data["alphabet"])
    if len(set(alphabet)) != len(alphabet):
        raise ValueError("alphabet letters must be distinct")
    costs = {letter: cost_of(data["costs"][letter], f"cost of {letter}") for letter in alphabet}
    left = automaton(data["left"], alphabet, "left")
    right = automaton(data["right"], alphabet, "right")
    dims, edges, seeds, functionals = difference_transport(left, right, alphabet, costs)
    accepted = cost_filtration(dims, edges, seeds)
    witness = cheapest_witness(accepted, functionals)
    result = {"equivalent": witness is None, "filtration": barcode(dims, accepted)[0]}
    if witness is not None:
        word = [alphabet[e] for e in witness.edges]
        result.update(cost=witness.cost, word=word,
                      left=word_weight(*left, word), right=word_weight(*right, word))
    return result


def solve_graph(data):
    dims = data["dims"]
    edges, seeds = transport(
        dims,
        [(e["source"], e["target"], e["matrix"], e["cost"]) for e in data["edges"]],
        [(s["vertex"], s["vector"], s.get("cost", 0)) for s in data["seeds"]],
    )
    accepted = cost_filtration(dims, edges, seeds)
    result = {"filtration": barcode(dims, accepted)}
    if "targets" in data or data.get("through_edges"):
        functionals = {}
        for target in data.get("targets", []):
            v = target["vertex"]
            if type(v) is not int or not 0 <= v < len(dims) or v in functionals:
                raise ValueError("targets need distinct valid vertices")
            functionals[v] = vector_of(target["functional"], dims[v], "functional")
        witness = cheapest_witness(accepted, functionals)
        result["witness"] = None if witness is None else {
            "cost": witness.cost, "vertex": witness.vertex, "seed": witness.seed,
            "edges": list(witness.edges), "vector": list(witness.vector),
            "value": witness.value,
        }
        if data.get("through_edges"):
            result["through_edges"] = cheapest_through_edges(dims, edges, accepted, functionals)
    if data.get("bases"):
        result["bases"] = [
            {"cost": entry.cost, "vertex": entry.vertex, "vector": list(entry.vector),
             "seed": walk_of(accepted, i)[0], "edges": list(walk_of(accepted, i)[1])}
            for i, entry in enumerate(accepted)
        ]
    return result


def demo():
    """Two three-state automata whose shortest and cheapest distinguishing words differ."""
    return {
        "alphabet": ["a", "b"],
        "costs": {"a": 1, "b": 3},
        "left": {
            "initial": [1, 0, 0],
            "letters": {"a": [[0, 1, 0], [0, 0, 1], [0, 0, 0]],
                        "b": [[0, 0, 1], [0, 0, 0], [0, 0, 0]]},
            "final": [0, 0, 1],
        },
        "right": {
            "initial": [1, 0, 0],
            "letters": {"a": [["1/2", "1/2", 0], [0, 0, 1], [0, 0, 0]],
                        "b": [[0, 0, 2], [0, 0, 0], [0, 0, 0]]},
            "final": [0, 0, 1],
        },
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", help="JSON automaton pair, or a graph transport with dims")
    args = parser.parse_args()
    if args.input:
        with open(args.input, encoding="utf-8") as source:
            data = json.load(source)
    else:
        data = demo()
    result = solve_graph(data) if "dims" in data else distinguishing_word(data)
    print(json.dumps(result, default=str))


if __name__ == "__main__":
    main()
