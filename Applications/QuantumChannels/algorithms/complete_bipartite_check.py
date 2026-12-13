"""Check the exact decision and product-state sampler for complete bipartite CZ graphs."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod
from random import Random

from complete_bipartite import sample_product, separable
from graph_ppt import ppt


class Branch(Exception):
    """An as yet unspecified biased coin toss."""


def distribution(left, right):
    """Explore every positive-probability branch of the actual sampler."""
    outcomes = Counter()
    pending = [((), Fraction(1))]
    while pending:
        prefix, weight = pending.pop()
        answers = iter(prefix)

        def flip(p):
            assert isinstance(p, Fraction) and 0 <= p <= 1
            if p == 0 or p == 1:
                return bool(p)
            answer = next(answers, None)
            if answer is None:
                raise Branch(p)
            return answer

        try:
            state = sample_product(left, right, flip)
        except Branch as branch:
            p, = branch.args
            pending.append((prefix + (True,), weight * p))
            pending.append((prefix + (False,), weight * (1 - p)))
        else:
            assert next(answers, None) is None
            outcomes[state] += weight
    assert sum(outcomes.values()) == 1
    return outcomes


def check_density(left, right):
    """Compare every scaled density entry, keeping real and imaginary parts exact."""
    outcomes = distribution(left, right)
    levels = (*left, *right)
    n = len(levels)
    size = 1 << n
    real = [[0] * size for _ in range(size)]
    imag = [[0] * size for _ in range(size)]
    for (axes, signs), weight in outcomes.items():
        # Each tuple is a row, a column and a power of i for a nonzero
        # entry of twice a one-qubit eigenprojector.
        entries = []
        for axis, sign in zip(axes, signs, strict=True):
            assert sign in (-1, 1) and axis in "XYZ"
            if axis == "Z":
                bit = int(sign == -1)
                entries.append(((bit, bit, 0),))
                weight *= 2
            else:
                phase = (0 if sign == 1 else 2) - int(axis == "Y")
                entries.append(((0, 0, 0), (1, 1, 0), (0, 1, phase), (1, 0, -phase)))
        for term in product(*entries):
            row = sum(a << j for j, (a, _, _) in enumerate(term))
            col = sum(b << j for j, (_, b, _) in enumerate(term))
            phase = sum(p for _, _, p in term) % 4
            matrix = real if phase % 2 == 0 else imag
            matrix[row][col] += weight if phase < 2 else -weight

    # The computational amplitudes have one minus sign per active CZ.
    edges = [(i, j) for i in range(len(left)) for j in range(len(left), n)]
    phases = [(-1) ** sum((bits >> i) & (bits >> j) & 1 for i, j in edges)
              for bits in range(size)]
    coherence = [prod(t for i, t in enumerate(levels) if bits & (1 << i))
                 for bits in range(size)]
    for row, col in product(range(size), repeat=2):
        assert imag[row][col] == 0
        assert real[row][col] == phases[row] * phases[col] * coherence[row ^ col]


def main():
    """Check exact endpoints, nonuniform data, dense inputs and sampler probabilities."""
    half, third, fifth, tenth = (Fraction(1, d) for d in (2, 3, 5, 10))
    assert separable((half,), (third,))
    assert not separable((half,), (third + Fraction(1, 10**40),))
    assert not separable((1, 0), (0, Fraction(1, 10**40)))
    for left, right in (
        ((half,), (third,)), ((1, half), (0, 0)), ((0,), (1, 1)),
        ((third, tenth), (fifth,)), ((fifth, tenth), (fifth, fifth)),
        ((tenth,), (third, fifth, tenth)),
    ):
        check_density(left, right)
    for left, right in (((), (1,)), ((1,), (2,)), ((-1,), (1,))):
        try:
            separable(left, right)
        except ValueError:
            continue
        raise AssertionError((left, right))
    try:
        sample_product((1,), (1,))
    except ValueError:
        pass
    else:
        raise AssertionError("An entangled input must be rejected.")

    rng = Random(10491)
    for m, n in product(range(1, 6), repeat=2):
        edges = [(i, j) for i in range(m) for j in range(m, m + n)]
        for scale in (2, 10, 50):
            for _ in range(10):
                levels = tuple(Fraction(rng.randrange(min(scale, 10) + 1), scale)
                               for _ in range(m + n))
                assert separable(levels[:m], levels[m:]) == ppt(levels, edges)
    # A dense graph without materializing any of its edges.
    color = (Fraction(1, 1000),) * 256
    assert separable(color, color)
    assert not separable(color * 2, color * 2)
    axes, signs = sample_product(color, color, lambda p: rng.randrange(p.denominator) < p.numerator)
    assert len(axes) == len(signs) == 512
    print("Verified six exact density matrices, 750 PPT comparisons and dense graphs.")


if __name__ == "__main__":
    main()
