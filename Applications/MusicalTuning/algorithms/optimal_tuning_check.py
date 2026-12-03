#!/usr/bin/env python3
"""Check a tuning and its optimality certificate by direct rational arithmetic."""

import json
import random
import sys
from fractions import Fraction
from pathlib import Path

from optimal_tuning import parse, solve


def verifies(request, answer):
    """Assume a valid problem. Check the upper and lower bounds without running the solver."""
    try:
        k, cycle = answer["degree"], answer["cycle"]
        if not isinstance(cycle, list) or type(k) is not int or k != (len(cycle) or 1):
            return False
        if not isinstance(answer["frequency_powers"], dict):
            return False
        bound = Fraction(answer["error_factor_power"])
        powers = {n: Fraction(v) for n, v in answer["frequency_powers"].items()}
        if set(powers) != set(request["notes"]) or any(value <= 0 for value in powers.values()):
            return False
        steps = {}
        for i, row in enumerate(request["intervals"], 1):
            u, v = row["from"], row["to"]
            target = Fraction(row["ratio"]) / Fraction(2) ** row.get("octaves", 0)
            relative = powers[v] / (powers[u] * target ** k)
            if bound < 1 or relative > bound or relative * bound < 1:
                return False
            steps[i] = (u, v, target)
            steps[-i] = (v, u, 1 / target)
        if not cycle:
            return bound == 1
        product, visited = Fraction(1), []
        for step in cycle:
            if type(step) is not int:
                return False
            u, v, target = steps[step]
            if visited and endpoint != u:
                return False
            visited.append(u)
            endpoint = v
            product *= target
        return endpoint == visited[0] and len(set(visited)) == k and product == bound
    except (KeyError, ValueError, ZeroDivisionError, TypeError):
        return False


def checks():
    circle = json.loads(Path(__file__).with_name("circle_of_fifths.json").read_text())
    result = solve(circle)
    assert verifies(circle, result)
    assert Fraction(result["error_factor_power"]) == Fraction(3 ** 12, 2 ** 19)
    semitones = [0, 7, 2, 9, 4, 11, 6, 1, 8, 3, 10, 5]
    assert [Fraction(result["frequency_powers"][n]) for n in circle["notes"]] == [
        2 ** s for s in semitones]
    assert not verifies(circle, result | {"cycle": [-i for i in result["cycle"]]})
    assert not verifies(circle, result | {"frequency_powers": dict.fromkeys(circle["notes"], 1)})
    assert not verifies(circle, result | {"error_factor_power": "1"})

    triad = {"notes": ["C", "E", "G"], "intervals": [
        {"from": "C", "to": "E", "ratio": "5/4"},
        {"from": "E", "to": "G", "ratio": "6/5"},
        {"from": "C", "to": "G", "ratio": "3/2"},
    ]}
    result = solve(triad)
    assert verifies(triad, result) and result["error_factor_power"] == "1"
    assert verifies({"notes": [], "intervals": []}, solve({"notes": [], "intervals": []}))

    rng = random.Random(108)
    for _ in range(180):
        notes = [str(i) for i in range(rng.randint(1, 6))]
        intervals = [
            {"from": rng.choice(notes), "to": rng.choice(notes),
             "ratio": str(Fraction(rng.randint(1, 6), rng.randint(1, 6))),
             "octaves": rng.randint(-1, 1)}
            for _ in range(rng.randint(0, 10))
        ]
        request = {"notes": notes, "intervals": intervals}
        assert verifies(request, solve(request)), request
    print("Optimal tuning certificates passed, including 180 generated multigraphs.")


if __name__ == "__main__":
    if len(sys.argv) == 1:
        checks()
    elif len(sys.argv) == 3:
        try:
            with open(sys.argv[1]) as problem, open(sys.argv[2]) as certificate:
                request = json.load(problem)
                parse(request)
                valid = verifies(request, json.load(certificate))
        except (OSError, KeyError, ValueError, TypeError, ZeroDivisionError) as error:
            sys.exit(f"Invalid input: {error}")
        print("valid" if valid else "invalid")
        sys.exit(0 if valid else 1)
    else:
        sys.exit("usage: optimal_tuning_check.py [problem.json certificate.json]")
