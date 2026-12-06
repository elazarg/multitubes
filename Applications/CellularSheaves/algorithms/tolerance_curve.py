"""Exact least residual tolerances for fixed row normals and affine rational offsets."""

import argparse
from bisect import bisect_right
from dataclasses import dataclass
from fractions import Fraction
import json
import sys


def _rational(value):
    if type(value) not in (int, str, Fraction):
        raise ValueError("use integers or exact rational strings for all coefficients")
    try:
        return Fraction(value)
    except (ValueError, ZeroDivisionError) as error:
        raise ValueError(f"invalid rational coefficient {value!r}") from error


def _vector(values):
    if not isinstance(values, (list, tuple)):
        raise ValueError("coefficient vectors must be arrays")
    return tuple(map(_rational, values))


@dataclass(frozen=True)
class CertificateLine:
    """An affine lower bound and the positive row weights proving it."""
    slope: Fraction
    intercept: Fraction
    certificate: tuple[tuple[int, Fraction], ...]

    def value(self, parameter):
        return self.intercept + self.slope * _rational(parameter)


@dataclass(frozen=True)
class ToleranceCurve:
    """Pieces ordered from left to right. Both neighbors attain the value at a breakpoint."""
    pieces: tuple[CertificateLine, ...]
    breakpoints: tuple[Fraction, ...]

    def minimum(self, parameter):
        """Return the least real tolerance, or None when all real levels are feasible."""
        t = _rational(parameter)
        if not self.pieces:
            return None
        return self.pieces[bisect_right(self.breakpoints, t)].value(t)


class _CertificateLP:
    """Primal simplex tableau for nonnegative balanced weights of total mass one.

    Rows store B⁻¹A and B⁻¹b. Artificial identity columns are implicit: once a variable
    leaves in phase I, fixing it at zero retains every feasible normalized certificate.
    """

    def __init__(self, normals):
        self.size = len(normals)
        self.rows = [[*coordinate, Fraction(0)] for coordinate in zip(*normals) if any(coordinate)]
        self.rows.append([Fraction(1)] * (self.size + 1))
        self.basis = list(range(self.size, self.size + len(self.rows)))

    def _pivot(self, leaving, entering):
        row = self.rows[leaving]
        pivot = [x / row[entering] for x in row]
        for i, other in enumerate(self.rows):
            factor = other[entering]
            if i != leaving and factor:
                self.rows[i] = [x - factor * y for x, y in zip(other, pivot)]
        self.rows[leaving] = pivot
        self.basis[leaving] = entering

    def maximize(self, primary, secondary=None):
        """Maximize the objective pair lexicographically, keeping the optimal basis for reuse."""
        while True:
            basic = set(self.basis)
            for j in range(self.size):
                if j in basic:
                    continue
                gain = primary[j] - sum(primary[b] * row[j]
                                        for b, row in zip(self.basis, self.rows))
                if gain == 0 and secondary is not None:
                    gain = secondary[j] - sum(secondary[b] * row[j]
                                              for b, row in zip(self.basis, self.rows))
                if gain > 0:
                    break
            else:
                return
            # Bland's entering and leaving rules also handle zero-length pivots.
            leaving = min((i for i, row in enumerate(self.rows) if row[j] > 0),
                          key=lambda i: (self.rows[i][-1] / self.rows[i][j], self.basis[i]))
            self._pivot(leaving, j)

    def feasible_basis(self):
        """Remove artificials at zero and discard dependent equality rows."""
        self.maximize([0] * self.size + [-1] * len(self.rows))
        if any(row[-1] for b, row in zip(self.basis, self.rows) if b >= self.size):
            return False
        for i in reversed(range(len(self.rows))):
            if self.basis[i] < self.size:
                continue
            entering = next((j for j, a in enumerate(self.rows[i][:-1]) if a), None)
            if entering is None:
                del self.rows[i], self.basis[i]
            else:
                # The artificial has value zero, so either sign preserves feasibility.
                self._pivot(i, entering)
        return True

    def certificate(self):
        return tuple(sorted((b, row[-1]) for b, row in zip(self.basis, self.rows) if row[-1]))


def tolerance_curve(normals, offsets, rates):
    """Solve min_x max_i (offsets[i] + t*rates[i] - normals[i]·x) for every real t."""
    if not isinstance(normals, (list, tuple)):
        raise ValueError("normals must be an array of row vectors")
    normals = [_vector(row) for row in normals]
    offsets = _vector(offsets)
    rates = _vector(rates)
    if len(normals) != len(offsets) or len(normals) != len(rates):
        raise ValueError("supply one offset and one rate per row")
    if not normals:
        return ToleranceCurve((), ())
    if any(len(row) != len(normals[0]) for row in normals):
        raise ValueError("all row normals must have the same dimension")

    lp = _CertificateLP(normals)
    if not lp.feasible_basis():
        return ToleranceCurve((), ())

    def optimize(primary, secondary):
        lp.maximize(primary, secondary)
        c = lp.certificate()
        return CertificateLine(sum(w * rates[i] for i, w in c),
                               sum(w * offsets[i] for i, w in c), c)

    first = optimize([-s for s in rates], offsets)
    last = optimize(rates, offsets)
    if first.slope == last.slope:
        return ToleranceCurve((first,), ())

    pieces = [first]
    breaks = []
    intervals = [(first, last)]
    while intervals:
        left, right = intervals.pop()
        t = (left.intercept - right.intercept) / (right.slope - left.slope)
        winner = optimize([a + t * s for a, s in zip(offsets, rates)], rates)
        if winner.value(t) == left.value(t):
            pieces.append(right)
            breaks.append(t)
        else:
            # Process the left interval first so terminal crossings arrive in order.
            intervals.append((winner, right))
            intervals.append((left, winner))
    return ToleranceCurve(tuple(pieces), tuple(breaks))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", nargs="?", type=argparse.FileType("r"), default=sys.stdin,
                        help="JSON object with normals, offsets and rates (default: stdin)")
    args = parser.parse_args()
    try:
        data = json.load(args.input)
        curve = tolerance_curve(data["normals"], data["offsets"], data["rates"])
    except (ValueError, TypeError, KeyError) as error:
        parser.exit(2, f"Invalid tolerance problem: {error}\n")
    pieces = []
    for i, line in enumerate(curve.pieces):
        pieces.append({"from": curve.breakpoints[i - 1] if i else None,
                       "to": curve.breakpoints[i] if i < len(curve.breakpoints) else None,
                       "slope": line.slope, "intercept": line.intercept,
                       "certificate": line.certificate})
    print(json.dumps({"all_levels_feasible": not pieces, "pieces": pieces}, default=str, indent=2))


if __name__ == "__main__":
    main()
