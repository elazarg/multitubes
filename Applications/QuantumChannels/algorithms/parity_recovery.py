"""Learn a sparse PPT boundary from exact one-terminal coherence limits."""

from collections.abc import Callable, Iterable
from fractions import Fraction

if __package__:
    from .parity_profile import ParityProfile, _bits, _ONE, _root
    from .ppt_boundary import _levels, _terminal_graph
    from .graph_ppt import ppt
else:
    from parity_profile import ParityProfile, _bits, _ONE, _root
    from ppt_boundary import _levels, _terminal_graph
    from graph_ppt import ppt


Capacity = Callable[[int, tuple[Fraction, ...]], Fraction]


def _subsets(mask: int) -> Iterable[int]:
    full = mask
    yield mask
    while mask:
        mask = (mask - 1) & full
        yield mask


def _split(points: set[int]) -> tuple[int, set[int], set[int]]:
    """Project the highest occupied coordinate and identify doubled points."""
    bit = 1 << (max(points).bit_length() - 1)
    off = {x for x in points if not x & bit}
    on = {x ^ bit for x in points if x & bit}
    return bit, off | on, off & on


def _queries(points: set[int]) -> set[int]:
    """Construct a downward closed family of independent character queries."""
    rows = set()
    stack = [(points, 0)]
    while stack:
        support, prefix = stack.pop()
        if not support:
            continue
        if len(support) == 1:
            rows.add(prefix)
            continue
        bit, projected, both = _split(support)
        stack.extend(((projected, prefix), (both, prefix | bit)))
    return rows


def _invert(points: set[int], readings: dict[int, Fraction]) -> dict[int, Fraction]:
    """Invert the character matrix multiplicatively, clearing dyadic denominators."""
    if len(points) == 1:
        return {next(iter(points)): readings[0]}
    # Consecutive injective projections need only one recursive level.
    lifted = {x: x for x in points}
    while True:
        bit, projected, both = _split(points)
        if both:
            break
        lifted = {x & ~bit: v for x, v in lifted.items()}
        points = projected
    totals = _invert(projected, readings)
    ratios = {}
    for d in _queries(both):
        # The quotient isolates all high copies, including points whose low
        # copy is absent. Subtract those known values before recursion.
        value = readings[d] / readings[d | bit]
        for x, total in totals.items():
            if x not in points:
                value *= total ** (2 if (d & x).bit_count() % 2 else -2)
        ratios[d] = value
    on = {x: _root(value, 2) for x, value in _invert(both, ratios).items()}
    return {original: (on[x ^ bit] if x & bit and x ^ bit in both
                       else totals[x & ~bit] / on.get(x, _ONE))
            for x, original in lifted.items()}


def recover(
    terminal_count: int, terminal_edges: Iterable[tuple[int, int]], capacity: Capacity
) -> ParityProfile:
    """Recover a rational, origin-feasible profile with s factors in <= k(s+1) queries.

    capacity(i, levels) returns the greatest coherence at i that passes PPT,
    holding all other terminals fixed. The supplied entry at i is zero.
    Queries use strictly passing settings on the active previously learned
    terminals, and all other terminals are off. Assumes exact answers and
    a known simple bipartite graph on the terminals.
    """
    _levels(terminal_count, ())
    edges = tuple(terminal_edges)
    ppt((0,) * terminal_count, edges)
    edges = _terminal_graph(terminal_count, edges)
    edge_masks = [(1 << u) | (1 << v) for u, v in edges]

    def sign(mask: int) -> int:
        return (-1) ** (mask.bit_count() + sum(mask & e == e for e in edge_masks))

    forced = 0
    power = 1
    factors: dict[int, Fraction] = {}
    for i in range(terminal_count):
        bit = 1 << i
        points = set(factors) | {0}
        rows = sorted(_queries(points))
        partial = ParityProfile(terminal_count, edges, forced, power, tuple(factors.items()))
        old = {d: partial.ratio(d) for d in rows}
        new = {}
        for d in rows:
            epsilon = _ONE / (2 * sum(old[a] for a in _subsets(d)))
            levels = [Fraction(0)] * terminal_count
            for j in _bits(d):
                levels[j] = epsilon
            bound = Fraction(capacity(i, tuple(levels)))
            if not d and not bound:
                forced |= bit
                break
            if not 0 < bound <= 1:
                raise ValueError("Inconsistent coherence limit.")
            # At the limit the normalized all-minus sum is zero. Only the
            # coefficient for d union {i} remains unknown.
            known = sum(epsilon ** a.bit_count() * (
                sign(a) * old[a] + (bound * sign(a | bit) * new[a] if a != d else 0)
            ) for a in _subsets(d))
            new[d] = -known * sign(d | bit) / (bound * epsilon ** d.bit_count())
        else:
            needed = 1 << max(d.bit_count() for d in rows)
            if needed > power:
                factors = {s: v ** (needed // power) for s, v in factors.items()}
                power = needed
            readings = {d: (new[d] / old[d]) ** power for d in rows}
            split = _invert(points, readings)
            for s, value in split.items():
                if value < 1 or (s and value > factors[s]):
                    raise ValueError("Inconsistent parity factors.")
                if s:
                    factors[s] /= value
                    if factors[s] == 1:
                        del factors[s]
                if value != 1:
                    factors[s | bit] = value
    return ParityProfile(terminal_count, edges, forced, power, tuple(sorted(factors.items())))
