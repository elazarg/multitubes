#!/usr/bin/env python3
"""Check binary privacy certificates independently of propagation, or run the regression suite."""

import argparse
import json
from fractions import Fraction
from itertools import product
from pathlib import Path
from random import Random

from binary_privacy import parse, rational, solve


def other_endpoint(instance, vertex, edge):
    if type(edge) is not int or not 0 <= edge < len(instance.edges):
        raise ValueError("invalid edge index")
    source, target, factor = instance.edges[edge]
    if vertex == source:
        return target, factor
    if vertex == target:
        return source, factor
    raise ValueError("edge does not meet dataset")


def verify(instance, cert):
    """Check either certificate using only the input bounds and binary privacy inequalities."""
    try:
        if cert["feasible"] is False:
            vertex = cert["end"]
            required = rational(cert["forced"])
            if not instance.caps[vertex] < required <= 1 or not isinstance(cert["edges"], list):
                return False
            seen = {vertex}
            for edge in reversed(cert["edges"]):
                vertex, factor = other_endpoint(instance, vertex, edge)
                if vertex in seen:
                    return False
                seen.add(vertex)
                # Minimum source probability that forces this target probability.
                required = min(factor * required, 1 - (1 - required) / factor)
            return vertex == cert["start"] and required == instance.floors[vertex]

        if cert["feasible"] is not True or not isinstance(cert["probabilities"], dict):
            return False
        p = {v: rational(value) for v, value in cert["probabilities"].items()}
        if p.keys() != instance.floors.keys() or not isinstance(cert["parents"], list):
            return False
        if any(not instance.floors[v] <= p[v] <= instance.caps[v] for v in p):
            return False
        for source, target, factor in instance.edges:
            for left, right in ((p[source], p[target]), (1 - p[source], 1 - p[target])):
                if left > factor * right or right > factor * left:
                    return False

        # Check leastness inductively. Each claimed value must follow from a floor or an
        # already justified value via one of the two privacy inequalities.
        proved = {v for v in p if p[v] == instance.floors[v]}
        for target, edge in cert["parents"]:
            source, factor = other_endpoint(instance, target, edge)
            if target in proved or source not in proved:
                return False
            if factor * p[target] > p[source] and 1 - p[target] < factor * (1 - p[source]):
                return False
            proved.add(target)
        return len(proved) == len(p)
    except (KeyError, TypeError, ValueError):
        return False


def regression_checks():
    request = {"bounds": {"A": ["9/10", 1], "B": [0, 1], "C": [0, "3/5"]},
               "edges": [["B", "A", 2], ["B", "C", 2]]}
    chain = parse(request)
    success = solve(chain)
    assert success["probabilities"] == {"A": "9/10", "B": "4/5", "C": "3/5"}
    assert verify(chain, success)
    assert not verify(chain, dict(success, parents=[]))
    assert not verify(chain, dict(success, parents=list(reversed(success["parents"]))))
    assert not verify(chain, dict(success, probabilities={"A": "9/10", "B": "1/2", "C": "3/5"}))
    request["bounds"]["C"][1] = "59/100"
    chain = parse(request)
    conflict = solve(chain)
    assert conflict == {"feasible": False, "start": "A", "edges": [0, 1],
                        "end": "C", "forced": "3/5"}
    assert verify(chain, conflict)
    assert not verify(chain, dict(conflict, edges=[1, 0]))
    assert not verify(chain, dict(conflict, forced="2/3"))
    assert not verify(chain, dict(conflict, edges=[True, 1]))
    assert not verify(chain, dict(conflict, edges=[0, 0, 0, 1]))
    # The output-1 inequality alone would allow B=1/2 on this edge.
    assert not verify(chain, {"feasible": True, "probabilities": {"A": "9/10", "B": "1/2",
                                                                   "C": "1/2"}, "parents": []})
    empty = parse({"bounds": {}, "edges": []})
    assert verify(empty, solve(empty))
    singleton = parse({"bounds": {"X": [1, 0]}, "edges": []})
    assert solve(singleton)["edges"] == [] and verify(singleton, solve(singleton))

    # Exhaust the two-vertex boundary values, including inconsistent intervals.
    grid = [Fraction(k, 4) for k in range(5)]
    for lo, hi, lo2, hi2 in product(grid, repeat=4):
        for factor in (1, Fraction(3, 2), 2):
            pair = parse({"bounds": {"a": [lo, hi], "b": [lo2, hi2]},
                          "edges": [["a", "b", factor]]})
            assert verify(pair, solve(pair))
    # Degree, neutral edges, repeated edges, multiple floors and both branches vary here.
    rng = Random(617)
    for _ in range(250):
        names = list("abcdefg")[:rng.randrange(1, 8)]
        bounds = {v: sorted(rng.choices(grid, k=2)) for v in names}
        edges = [[rng.choice(names), rng.choice(names), rng.choice([1, "4/3", 2, "5/2"])]
                 for _ in range(rng.randrange(20))]
        graph = parse({"bounds": bounds, "edges": edges})
        assert verify(graph, solve(graph))
    for bad in (True, 0.1, "1/0", "NaN"):
        try:
            parse({"bounds": {"v": [bad, 1]}, "edges": []})
        except ValueError:
            continue
        raise AssertionError(f"accepted invalid probability {bad!r}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", nargs="*", metavar="FILE")
    args = parser.parse_args()
    if not args.files:
        regression_checks()
        print("binary privacy certificate checks passed")
    elif len(args.files) == 2:
        try:
            request, cert = [json.loads(Path(name).read_text()) for name in args.files]
            valid = verify(parse(request), cert)
        except (OSError, ValueError) as error:
            parser.exit(1, f"{error}\n")
        parser.exit(int(not valid), "valid certificate\n" if valid else "invalid certificate\n")
    else:
        parser.error("supply both an instance and a certificate, or neither")
