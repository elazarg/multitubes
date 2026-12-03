#!/usr/bin/env python3
"""Minimize the largest interval error over a finite graph of requested frequency ratios."""

import json
import sys
from dataclasses import dataclass
from fractions import Fraction


@dataclass(frozen=True)
class Arc:
    source: str
    target: str
    ratio: Fraction
    # Signed one-based row number, preserving parallel intervals and traversal direction.
    step: int


def parse(request):
    if not isinstance(request, dict) or not isinstance(request.get("intervals"), list):
        raise ValueError("expected an object with notes and intervals")
    notes = request.get("notes")
    if not isinstance(notes, list) or not all(isinstance(note, str) for note in notes):
        raise ValueError("notes must be a list of names")
    if len(set(notes)) != len(notes):
        raise ValueError("note names must be distinct")
    names = set(notes)
    arcs = []
    for i, row in enumerate(request["intervals"], start=1):
        if not isinstance(row, dict):
            raise ValueError(f"expected an interval object in row {i}")
        source, target = row["from"], row["to"]
        if source not in names or target not in names:
            raise ValueError(f"unknown note in interval {i}")
        raw = row["ratio"]
        if type(raw) not in (str, int):
            raise ValueError("supply ratios as integers or rational strings")
        ratio = Fraction(raw)
        octaves = row.get("octaves", 0)
        if ratio <= 0 or type(octaves) is not int:
            raise ValueError("expected a positive ratio and an integer octave displacement")
        ratio /= Fraction(2) ** octaves
        arcs.extend((Arc(source, target, ratio, i), Arc(target, source, 1 / ratio, -i)))
    return notes, arcs


def worst_cycle(notes, arcs):
    """Return a product and cycle maximizing product^(1/length), or (1, []) at zero error."""
    best_product, best_degree, best_cycle = Fraction(1), 1, []
    for root in notes:
        values = {root: Fraction(1)}
        parents = []
        winning_length = 0
        for length in range(1, len(notes) + 1):
            next_values, incoming = {}, {}
            for arc in arcs:
                if arc.source in values:
                    candidate = values[arc.source] * arc.ratio
                    if candidate > next_values.get(arc.target, 0):
                        next_values[arc.target] = candidate
                        incoming[arc.target] = arc
            if not next_values:
                break
            parents.append(incoming)
            values = next_values
            product = values.get(root, 0)
            if product <= 1:
                continue
            candidate, incumbent = product ** best_degree, best_product ** length
            if candidate > incumbent or (candidate == incumbent and length < best_degree):
                best_product, best_degree, winning_length = product, length, length
        if winning_length:
            target, reversed_cycle = root, []
            for incoming in reversed(parents[:winning_length]):
                arc = incoming[target]
                reversed_cycle.append(arc.step)
                target = arc.source
            best_cycle = reversed_cycle[::-1]
    return best_product, best_cycle


def solve(request):
    notes, arcs = parse(request)
    product, cycle = worst_cycle(notes, arcs)
    degree = len(cycle) or 1
    # In the degree-th powers of the frequencies, the optimum is rational.
    weighted = [(a.source, a.target, a.ratio ** degree / product) for a in arcs]
    powers = dict.fromkeys(notes, Fraction(1))
    for _ in range(len(notes) - 1):
        previous = powers.copy()
        for source, target, factor in weighted:
            powers[target] = max(powers[target], previous[source] * factor)
        if powers == previous:
            break
    if notes:
        reference = powers[notes[0]]
        powers = {note: value / reference for note, value in powers.items()}
    return {
        "degree": degree,
        "error_factor_power": str(product),
        "frequency_powers": {note: str(value) for note, value in powers.items()},
        "cycle": cycle,
    }


if __name__ == "__main__":
    try:
        print(json.dumps(solve(json.load(sys.stdin)), indent=2))
    except (KeyError, TypeError, ValueError, ZeroDivisionError) as error:
        sys.exit(f"Invalid tuning problem: {error}")
