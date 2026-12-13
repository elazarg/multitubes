"""Recover independence blocks from IID samples of the looped pinned display law."""

from collections.abc import Iterable, Mapping
from fractions import Fraction
from itertools import combinations
from math import ceil, comb, isqrt, log

from boundary_network import Edge, Network

PairCounts = tuple[int, int, int, int]


def sample_budget(
    ports: int, bound: int, failure_probability: float, *, known_total: bool = False
) -> int:
    """Give a sufficient IID sample count for the requested failure probability.

    The bound is on the number of equally likely looped network equilibria.
    With known_total=True, it is the exact number of equilibria.
    """
    if ports < 0 or bound < 1 or not 0 < failure_probability < 1:
        raise ValueError("Expected nonnegative ports, positive bound and probability in (0, 1).")
    if ports < 2:
        return 0
    # There are four cells per pair and two Hoeffding tails per cell.
    tail = ceil(log(8 * comb(ports, 2)) - log(failure_probability))
    inverse_radius = 2 * bound if known_total else 8 * bound * isqrt(bound)
    return (inverse_radius ** 2 // 2) * tail


def pair_counts(
    samples: Iterable[tuple[int, ...]], ports: int
) -> dict[tuple[int, int], PairCounts]:
    """Tally the joint top indicators for each pair in order 00, 01, 10, 11."""
    if ports < 0:
        raise ValueError("Expected a nonnegative number of ports.")
    counts = {pair: [0] * 4 for pair in combinations(range(ports), 2)}
    for sample in samples:
        if len(sample) != ports or any(bit not in (0, 1) for bit in sample):
            raise ValueError("Expected one Boolean top indicator per port.")
        for (i, j), cells in counts.items():
            cells[2 * sample[i] + sample[j]] += 1
    return {pair: (a, b, c, d) for pair, (a, b, c, d) in counts.items()}


def _fits_small_marginal(cells: PairCounts, samples: int, bound: int, denominator: int) -> bool:
    """Test whether the first indicator appears independent with a low-denominator marginal."""
    a, b, c, d = cells
    # Distinct rationals with denominator at most denominator are separated by
    # at least its inverse square, so the true small marginal is recovered uniquely.
    marginal = Fraction(c + d, samples).limit_denominator(denominator)
    p, q = marginal.numerator, marginal.denominator
    # A nonzero population residual is at least 1/(bound * denominator).
    # The cutoff sits midway, with at most three cell errors in either residual.
    return all(2 * bound * denominator * abs(q * joint - p * column) <= q * samples
               for joint, column in ((c, a + c), (d, b + d)))


def recover_partition(
    ports: int,
    counts: Mapping[tuple[int, int], PairCounts],
    bound: int,
    *,
    known_total: bool = False,
) -> tuple[tuple[int, ...], ...]:
    """Recover the finest independent partition of the sampled display observations.

    Counts are joint histograms of top indicators ordered 00, 01, 10, 11 for
    each increasing pair of port indices. They come from IID draws uniform over
    the looped equilibria, even when distinct equilibria have the same display.
    Give the count of equilibria in known-total mode or an upper bound otherwise.
    Use sample_budget to control the probability of incorrect recovery.
    """
    if ports < 0 or bound < 1:
        raise ValueError("Expected nonnegative ports and a positive equilibrium bound.")
    pairs = tuple(combinations(range(ports), 2))
    if counts.keys() != set(pairs):
        raise ValueError("Expected a histogram for each increasing pair of ports.")
    if not pairs:
        return tuple((port,) for port in range(ports))

    samples = sum(counts[pairs[0]])
    if samples < 1 or any(len(cells) != 4 or min(cells) < 0 or sum(cells) != samples
                          for cells in counts.values()):
        raise ValueError("Expected nonnegative pair counts from a common positive sample size.")

    parent = list(range(ports))
    size = [1] * ports

    def root(vertex: int) -> int:
        while parent[vertex] != vertex:
            parent[vertex] = parent[parent[vertex]]
            vertex = parent[vertex]
        return vertex

    denominator = isqrt(bound)
    for i, j in pairs:
        a, b, c, d = counts[i, j]
        if known_total:
            x, y, z, w = ((2 * bound * cell + samples) // (2 * samples)
                          for cell in (a, b, c, d))
            dependent = x * w > y * z
        else:
            dependent = not (
                _fits_small_marginal((a, b, c, d), samples, bound, denominator)
                or _fits_small_marginal((a, c, b, d), samples, bound, denominator)
            )
        if dependent:
            u, v = root(i), root(j)
            if u != v:
                if size[u] < size[v]:
                    u, v = v, u
                parent[v] = u
                size[u] += size[v]

    blocks: dict[int, list[int]] = {}
    for port in range(ports):
        blocks.setdefault(root(port), []).append(port)
    return tuple(tuple(block) for block in blocks.values())


def prime_context(sizes: tuple[int, ...], total: int) -> Network:
    """Build the one-draw context under the promise of a known prime total.

    Pass the port sizes in order. A private chain of size 3*total per port
    biases a uniform sample toward displaying every optional port below top.
    """
    if total < 2 or any(size < 1 for size in sizes):
        raise ValueError("Expected positive chain sizes and a prime total.")
    length = 3 * total
    edges = []
    for i, size in enumerate(sizes):
        h = len(sizes) + i
        edges.append(Edge(i, i, tuple(range(size))))
        edges.append(Edge(h, h, tuple(range(length))))
        edges.append(Edge(i, h, (0,) * (size - 1) + (length - 1,)))
    return Network(sizes + (length,) * len(sizes), (0,) * (2 * len(sizes)), tuple(edges))


def prime_partition(top: tuple[bool, ...]) -> tuple[tuple[int, ...], ...]:
    """Decode one display sampled after gluing prime_context, given the prime promise."""
    optional = tuple(i for i, at_top in enumerate(top) if not at_top)
    return tuple((i,) if at_top else optional for i, at_top in enumerate(top)
                 if at_top or i == optional[0])


def composite_hard_pair(a: int, b: int) -> tuple[PairCounts, PairCounts]:
    """Return independent and dependent count tables with the same composite total a*b."""
    if min(a, b) < 2:
        raise ValueError("Expected two factors of at least two.")
    u, v = a // 2, (a + 1) // 2
    x, y = b // 2, (b + 1) // 2
    q = (u * x, u * y, v * x, v * y)
    return q, (q[0] + 1, q[1] - 1, q[2] - 1, q[3] + 1)


def prime_passive_budget(total: int, failure_probability: float) -> int:
    """Give a sufficient passive IID sample count under a known prime-total promise."""
    if total < 2 or not 0 < failure_probability < 1:
        raise ValueError("Expected a prime total and a probability in (0, 1).")
    # The least looped equilibrium occurs with probability at least 1/total.
    return total * ceil(-log(failure_probability))


def prime_passive_partition(
    samples: Iterable[tuple[int, ...]], ports: int
) -> tuple[tuple[int, ...], ...]:
    """Group the ports ever observed below top, under a prime-total promise.

    Samples are Boolean top indicators from the unmodified looped network. The
    remaining ports are returned as singleton blocks.
    """
    if ports < 0:
        raise ValueError("Expected a nonnegative number of ports.")
    always_top = [True] * ports
    for sample in samples:
        if len(sample) != ports or any(bit not in (0, 1) for bit in sample):
            raise ValueError("Expected one Boolean top indicator per port.")
        for port, at_top in enumerate(sample):
            if not at_top:
                always_top[port] = False
    return prime_partition(tuple(always_top))
