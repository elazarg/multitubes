"""Projective synthesis of the pinned counts at three Boolean ports."""

from collections.abc import Iterator
from fractions import Fraction
from itertools import combinations
from math import prod

from boundary_network import Edge, Network

_PORT_BITS = (4, 2, 1)
_TOP = 7


def _coefficients(counts: tuple[int, ...], support: tuple[int, ...]) -> dict[int, Fraction]:
    """Invert the product of coefficients over the lower interval at each supported mask."""
    minimum = support[0]
    coefficients = {}
    for mask in support[1:]:
        lower = (weight for sub, weight in coefficients.items() if sub & mask == sub)
        coefficients[mask] = Fraction(counts[mask], counts[minimum]) / prod(lower)
    return coefficients


def _rewards(
    counts: tuple[int, ...], support: tuple[int, ...]
) -> Iterator[tuple[int, bool, Fraction]]:
    """Yield masks, orientations and rational rewards at least one."""
    coefficients = _coefficients(counts, support)
    if len(support) == 8:
        triple = coefficients[_TOP]
        if triple < 1:
            # Re-express the negative cubic coefficient as an all-off reward.
            # The adjusted pair ratios are the log-supermodular minors on the upper faces.
            yield _TOP, False, 1 / triple
            del coefficients[_TOP]
            for mask in coefficients:
                coefficients[mask] *= triple if mask.bit_count() == 2 else 1 / triple

    for mask, ratio in coefficients.items():
        if ratio >= 1:
            yield mask, True, ratio
            continue
        # On proper support, a mask with two lower covers has the mixed ratio on the
        # square spanned by those covers. On full support, pair and triple ratios are
        # nonnegative in logarithms after the all-off correction. Thus a negative
        # logarithm here is a unary coefficient. The unique lower cover is the
        # largest strict supported submask, and any bit absent from it can serve.
        cover = max(sub for sub in support if sub != mask and sub & mask == sub)
        difference = mask ^ cover
        bit = difference & -difference
        yield bit, False, 1 / ratio


def realize_scaled_pinned(counts: tuple[int, ...]) -> tuple[int, Network] | None:
    """Return a positive integer multiplier and network for counts in order 000 to 111.

    The input must have nonnegative entries, a positive top entry and satisfy
    log-supermodularity. Return None for infeasible data. All vertices have identity loops,
    so raising the port floors to a request filters the same equilibria by that request.
    The number of Boolean vertices and edges is linear in the input bit length.
    """
    if len(counts) != 8 or min(counts) < 0 or counts[_TOP] == 0:
        return None
    support = tuple(mask for mask, count in enumerate(counts) if count)
    if any(counts[a & b] * counts[a | b] < counts[a] * counts[b]
           for a, b in combinations(support, 2)):
        return None

    floors = [int(bool(support[0] & bit)) for bit in _PORT_BITS]
    edges = [Edge(port, port, (0, 1)) for port in range(3)]

    def new_bit() -> int:
        vertex = len(floors)
        floors.append(0)
        edges.append(Edge(vertex, vertex, (0, 1)))
        return vertex

    def imply(source: int, target: int, reverse: bool = False) -> None:
        if reverse:
            source, target = target, source
        edges.append(Edge(source, target, (0, 1)))

    def component(count: int, reverse: bool = False) -> range:
        """Build a component with exactly count Boolean assignments."""
        start = len(floors)
        generators: list[int] = []
        # An independent bit doubles the count. A bit forcing the entire existing
        # component adds one. Reachability from the generators persists at each step.
        for digit in format(count, "b")[1:]:
            generators.append(new_bit())
            if digit == "1":
                extra = new_bit()
                for bit in generators:
                    imply(extra, bit, reverse)
                generators = [extra]
        return range(start, len(floors))

    # Each implication enforces the least supported mask containing its source bit.
    # Every assignment respecting them is a union of those masks and the least mask.
    for source, bit in enumerate(_PORT_BITS):
        closure = _TOP
        for mask in support:
            if mask & bit:
                closure &= mask
        for target, required in enumerate(_PORT_BITS):
            if source != target and closure & required:
                imply(source, target)

    top_count = 1
    for mask, on, ratio in _rewards(counts, support):
        if ratio == 1:
            continue
        a, b = ratio.numerator, ratio.denominator
        reverse = not on
        selector = new_bit()
        # With the selector off, only the b-state component can vary.
        # With the selector on, only the (a-b)-state component can vary.
        for vertex in component(b, reverse):
            imply(selector, vertex, reverse)
        for vertex in component(a - b, reverse):
            imply(vertex, selector, reverse)
        for port, bit in enumerate(_PORT_BITS):
            if mask & bit:
                imply(selector, port, reverse)
        top_count *= a if on else b

    scale = Fraction(top_count, counts[_TOP])
    if scale.denominator > 1:
        component(scale.denominator)
    return scale.numerator, Network((2,) * len(floors), tuple(floors), tuple(edges))
