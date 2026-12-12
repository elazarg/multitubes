"""Observations on trajectories whose least period divides a given positive integer.

Run this file for a swapping pair of Boolean variables. The two states on a
cycle are distinct solutions when the phase of the observation is specified.
"""

from collections.abc import Sequence

from finite_observations import Conflict, Edge, Observation, Witness, solve


def solve_periodic(period: int, domain_sizes: Sequence[int], edges: Sequence[Edge],
                   floors: Sequence[int], observations: Sequence[tuple[int, Observation]] = ()
                   ) -> tuple[tuple[int, ...], ...] | Conflict:
    """Return the greatest trajectory in phase order, or a minimal observation conflict.

    Each observation is paired with a phase in range(period). The conflict indexes
    the original sequence of pairs. The expansion repeats each edge table by reference.
    """
    if type(period) is not int or period < 1:
        raise ValueError("period must be a positive integer")
    n = len(domain_sizes)
    if len(floors) != n:
        raise ValueError("provide one floor per vertex")

    def index(t: int, v: int) -> int:
        if type(t) is not int or not 0 <= t < period:
            raise ValueError("invalid phase")
        if type(v) is not int or not 0 <= v < n:
            raise ValueError("invalid vertex")
        return t * n + v

    expanded = [Edge(index(t, e.source), index((t + 1) % period, e.target), e.table)
                for t in range(period) for e in edges]
    bounds = [Observation(o.kind, index(t, o.vertex), o.level) for t, o in observations]
    result = solve(list(domain_sizes) * period, expanded, list(floors) * period, bounds)
    if isinstance(result, Witness):
        return tuple(result.values[t * n:(t + 1) * n] for t in range(period))
    return result


if __name__ == "__main__":
    swap = [Edge(0, 1, (0, 1)), Edge(1, 0, (0, 1))]
    readings = [(0, Observation("lower", 0, 1)), (0, Observation("upper", 1, 0))]
    for p in (1, 2, 3, 4):
        print(p, solve_periodic(p, [2, 2], swap, [0, 0], readings))
