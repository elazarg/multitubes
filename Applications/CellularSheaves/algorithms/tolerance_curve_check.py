"""Independent checks for the exact parametric residual solver."""

from fractions import Fraction as Q
from itertools import combinations
from random import Random
from unittest.mock import patch

from calibration_replacement import replacement_curves
from tolerance_curve import _CertificateLP, tolerance_curve


def basic_weights(normals, support):
    """Solve all balance equations plus normalization on a prescribed independent support."""
    k = len(support)
    equations = [[Q(normals[i][j]) for i in support] + [Q(0)] for j in range(len(normals[0]))]
    equations.append([Q(1)] * (k + 1))
    for j in range(k):
        pivot = next((i for i in range(j, len(equations)) if equations[i][j]), None)
        if pivot is None:
            return None
        equations[j], equations[pivot] = equations[pivot], equations[j]
        row = [v / equations[j][j] for v in equations[j]]
        equations[j] = row
        for i, other in enumerate(equations):
            if i != j:
                equations[i] = [a - other[j] * b for a, b in zip(other, row)]
    if any(row[-1] for row in equations[k:]):
        return None
    weights = tuple(row[-1] for row in equations[:k])
    return weights if all(w > 0 for w in weights) else None


def reference(normals, offsets, rates):
    lines = set()
    certificates = set()
    limit = min(len(normals), len(normals[0]) + 1) if normals else 0
    for k in range(1, limit + 1):
        for support in combinations(range(len(normals)), k):
            weights = basic_weights(normals, support)
            if weights is None:
                continue
            c = tuple(zip(support, weights))
            certificates.add(c)
            lines.add((sum(w * rates[i] for i, w in c), sum(w * offsets[i] for i, w in c)))

    # Intersect the half-lines on which one candidate dominates every competitor.
    pieces = []
    for slope, intercept in lines:
        lower = upper = None
        for s, b in lines:
            if s == slope:
                if b > intercept:
                    break
                continue
            t = (b - intercept) / (slope - s)
            if s < slope:
                lower = t if lower is None else max(lower, t)
            else:
                upper = t if upper is None else min(upper, t)
        else:
            if lower is None or upper is None or lower < upper:
                pieces.append((slope, intercept, lower, upper))
    return sorted(pieces), certificates


def check(normals, offsets, rates):
    expected, certificates = reference(normals, offsets, rates)
    curve = tolerance_curve(normals, offsets, rates)
    assert len(curve.pieces) == len(expected)
    assert list(curve.breakpoints) == [lo for _, _, lo, _ in expected[1:]]
    for line, (slope, intercept, lo, hi) in zip(curve.pieces, expected):
        assert (line.slope, line.intercept) == (slope, intercept)
        assert line.certificate in certificates
        assert line.slope == sum(w * rates[i] for i, w in line.certificate)
        assert line.intercept == sum(w * offsets[i] for i, w in line.certificate)
        samples = [t for t in (lo, hi) if t is not None]
        if lo is not None and hi is not None:
            samples.append((lo + hi) / 2)
        elif lo is not None:
            samples.append(lo + 1)
        elif hi is not None:
            samples.append(hi - 1)
        else:
            samples.append(Q(0))
        for t in samples:
            assert curve.minimum(t) == intercept + t * slope
    if not expected:
        assert curve.minimum("-99/7") is None
    return len(expected)


def fixtures():
    check([], [], [])
    check([[1], [2]], [-4, 9], [3, 0])  # No certificate even with nonempty input.
    check([[], []], [-7, -7], [0, 0])  # Equal lines, negative optimum.
    check([[1, 2], [-1, -2], [1, 2]], [-2, -2, 0], [1, 1, 1])
    check([[-1], [1], [0], [1]], [0, 0, 1, 0], [-2, 0, 0, 6])
    # Four lines tie at one point; only the two outer slopes have open active intervals.
    assert check([[]] * 4, [0] * 4, [-4, -1, 0, 7]) == 2
    # Two distinct breakpoints that round to the same binary64 number.
    gap = Q(1, 2**100)
    assert check([[0]] * 3, [0, -1, -2 - gap], [0, 1, 2]) == 3
    invalid = [([[1], [0, 1]], [0, 0], [0, 0]), ([[0]], [], [1]),
               ([], "0", []), ([[0.5]], [0], [1]), ([[0]], [True], [1]),
               ([[]], ["1/0"], [0]), (["1"], [0], [0])]
    for inputs in invalid:
        try:
            tolerance_curve(*inputs)
        except ValueError:
            continue
        raise AssertionError(f"accepted invalid data: {inputs!r}")


def many_certificates(d):
    # Two copies of each unit normal and one closing row. An extreme certificate chooses
    # one row from every pair. Each choice has mass 1/(d+1) on all its positive rows.
    normals, offsets, rates = [], [], []
    for i in range(d):
        row = [int(i == j) for j in range(d)]
        normals.extend([row, row])
        offsets.extend([0, -(i % 4)])
        rates.extend([0, 1])
    with patch.object(_CertificateLP, "maximize", autospec=True,
                      side_effect=_CertificateLP.maximize) as optimize:
        curve = tolerance_curve(normals + [[-1] * d], offsets + [0], rates + [0])
    assert optimize.call_count == 10  # One feasibility solve and nine lexicographic solves.
    assert curve.breakpoints == (0, 1, 2, 3)
    for k, line in enumerate(curve.pieces):
        t = Q(2 * k - 1, 2)
        assert curve.minimum(t) == sum(max(0, t - i % 4) for i in range(d)) / (d + 1)
        c = dict(line.certificate)
        assert len(c) == d + 1 and c[2 * d] == Q(1, d + 1)
        for i in range(d):
            active = 2 * i + int(t > i % 4)
            assert c[active] == Q(1, d + 1)


def calibration():
    comparisons = [(0, 1, 2), (1, 2, 1), (2, 0, -1), (1, 2, 4), (2, 2, 1)]
    curves = replacement_curves(3, comparisons)
    for index, specialized in enumerate(curves):
        normals, offsets, rates = [], [], []
        for i, (u, v, offset) in enumerate(comparisons):
            for sign in (1, -1):
                normals.append([sign * (int(j == v) - int(j == u)) for j in range(3)])
                offsets.append(0 if i == index else sign * offset)
                rates.append(sign if i == index else 0)
        curve = tolerance_curve(normals, offsets, rates)
        pieces = specialized.pieces()
        assert [line.slope for line in curve.pieces] == [s for _, s, _ in pieces]
        assert [line.intercept for line in curve.pieces] == [b for _, _, b in pieces]
        assert curve.breakpoints == tuple(start for start, _, _ in pieces[1:])


def main():
    fixtures()
    calibration()
    rng = Random(761)
    empty = pieces = 0
    def rational():
        return Q(rng.randrange(-3, 4), rng.choice((1, 1, 2, 3)))

    for _ in range(400):
        m, d = rng.randrange(9), rng.randrange(5)
        normals = [[rational() for _ in range(d)] for _ in range(m)]
        if m >= 2 and rng.randrange(2):
            normals[1] = [-x for x in normals[0]]
        if m >= 3 and rng.randrange(2):
            normals[-1] = normals[0]
        count = check(normals, [rational() for _ in normals], [rational() for _ in normals])
        empty += count == 0
        pieces += count
    many_certificates(24)
    print(f"400 enumeration comparisons: {pieces} pieces, {empty} empty certificate families")
    print("5 single-comparison calibration curves agree, including parallel edges and a loop")
    print("24 independent pairs: 16,777,216 basic certificates, 5 affine pieces, 9 optimization queries")


if __name__ == "__main__":
    main()
