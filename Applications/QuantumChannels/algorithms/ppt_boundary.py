"""Exact PPT profiles on the terminals of a bipartite CZ graph."""

from collections.abc import Iterable, Sequence
from dataclasses import dataclass
from fractions import Fraction
from math import prod

if __package__:
    from .graph_ppt import ppt
else:
    from graph_ppt import ppt


def _monomials(levels: Sequence[Fraction]) -> list[Fraction]:
    weights = [Fraction(1)]
    for level in levels:
        weights += [weight * level for weight in weights]
    return weights


def _signed_sums(levels: Sequence[Fraction], edges: Sequence[tuple[int, int]]) -> list[Fraction]:
    edge_masks = [(1 << u) | (1 << v) for u, v in edges]
    return [
        (-1) ** (mask.bit_count() + sum(mask & edge == edge for edge in edge_masks)) * weight
        for mask, weight in enumerate(_monomials(levels))
    ]


def _levels(terminal_count: int, interior: Sequence[Fraction | int]) -> tuple[Fraction, ...]:
    if type(terminal_count) is not int or terminal_count < 0:
        raise ValueError("The terminal count must be a nonnegative integer.")
    levels = (Fraction(0),) * terminal_count + tuple(map(Fraction, interior))
    if any(not 0 <= level <= 1 for level in levels):
        raise ValueError("Coherences must lie in [0, 1].")
    return levels


def _terminal_graph(
    terminal_count: int, edges: Iterable[tuple[int, int]]
) -> tuple[tuple[int, int], ...]:
    return tuple(sorted((min(u, v), max(u, v)) for u, v in edges if max(u, v) < terminal_count))


@dataclass(frozen=True, slots=True)
class BoundaryProfile:
    """Terminal graph, forced-zero mask, and normalized sums indexed by subsets."""

    terminal_count: int
    terminal_edges: tuple[tuple[int, int], ...]
    forced_zero: int
    ratios: tuple[Fraction, ...]

    def accepts(self, terminal_coherences: Sequence[Fraction | int]) -> bool:
        """Test PPT after choosing the terminal coherences."""
        levels = tuple(map(Fraction, terminal_coherences))
        if len(levels) != self.terminal_count or any(not 0 <= t <= 1 for t in levels):
            raise ValueError("Supply one coherence in [0, 1] per terminal.")
        if any(t and (self.forced_zero & (1 << i)) for i, t in enumerate(levels)):
            return False
        totals = [weight * ratio for weight, ratio in
                  zip(_signed_sums(levels, self.terminal_edges), self.ratios)]
        # Subset summation gives the all-minus value on each induced set of terminals.
        for bit in range(self.terminal_count):
            for mask in range(1 << self.terminal_count):
                if mask & (1 << bit):
                    totals[mask] += totals[mask ^ (1 << bit)]
        return all(total >= 0 for total in totals)

    def distinguish(self, other: "BoundaryProfile") -> tuple[Fraction, ...] | None:
        """Give terminal settings accepted by exactly one profile, or None for agreement."""
        if (self.terminal_count != other.terminal_count
                or self.terminal_edges != other.terminal_edges):
            raise ValueError("Profiles must have the same terminal graph.")
        levels = [Fraction(0)] * self.terminal_count
        forced = self.forced_zero ^ other.forced_zero
        if forced:
            i = forced.bit_length() - 1
            free = other if self.forced_zero & (1 << i) else self
            levels[i] = 1 / free.ratios[1 << i]
            return tuple(levels)

        # The first unequal mask has identical proper subset coefficients.
        target = next((a for a, ratio in enumerate(self.ratios) if ratio != other.ratios[a]), 0)
        if not target:
            return None
        i = target.bit_length() - 1
        rest = target ^ (1 << i)
        epsilon = 1 / (2 * sum(self.ratios))
        for j in range(i):
            if rest & (1 << j):
                levels[j] = epsilon

        # The all-minus sum is affine in the final coherence. The other
        # levels ensure strict positivity before that site is switched on.
        levels[i] = Fraction(1)
        signed = _signed_sums(levels, self.terminal_edges)
        base = sum(w * r for a, (w, r) in enumerate(zip(signed, self.ratios))
                   if not a & (1 << i))

        def limit(profile: "BoundaryProfile") -> Fraction:
            slope = sum(w * r for a, (w, r) in enumerate(zip(signed, profile.ratios))
                        if a & (1 << i))
            return -base / slope

        levels[i] = max(limit(self), limit(other))
        return tuple(levels)

    def __mul__(self, other: "BoundaryProfile") -> "BoundaryProfile":
        """Glue two pieces with disjoint interiors and a shared terminal graph.

        The pieces must share a bipartition on their identified terminals.
        The terminal graph occurs once in the glued graph.
        """
        if (self.terminal_count != other.terminal_count
                or self.terminal_edges != other.terminal_edges):
            raise ValueError("Profiles must have the same terminal graph.")
        forced = self.forced_zero | other.forced_zero
        ratios = tuple(Fraction(1) if mask & forced else a * b
                       for mask, (a, b) in enumerate(zip(self.ratios, other.ratios)))
        return BoundaryProfile(self.terminal_count, self.terminal_edges, forced, ratios)


def profile(
    terminal_count: int,
    interior_coherences: Sequence[Fraction | int],
    edges: Iterable[tuple[int, int]],
) -> BoundaryProfile | None:
    """Construct a profile with terminals numbered before the interior vertices.

    The input is a simple bipartite graph of CZ interactions. Return None
    if the interior fails PPT. The exact algorithm enumerates subsets of
    each positive interior component and subsets of the terminals.
    """
    levels = _levels(terminal_count, interior_coherences)
    edges = tuple(edges)
    if not ppt(levels, edges):
        return None
    terminal_edges = _terminal_graph(terminal_count, edges)

    neighbors: list[list[int]] = [[] for _ in levels]
    for u, v in edges:
        neighbors[u].append(v)
        neighbors[v].append(u)
    remaining = {vertex for vertex, level in enumerate(levels) if level}
    forced = 0
    ratios = [Fraction(1)] * (1 << terminal_count)
    while remaining:
        root = remaining.pop()
        component = [root]
        for vertex in component:
            for neighbor in neighbors[vertex]:
                if neighbor in remaining:
                    remaining.remove(neighbor)
                    component.append(neighbor)

        local = {vertex: i for i, vertex in enumerate(component)}
        inside = [(local[u], local[v]) for u in component for v in neighbors[u]
                  if v in local and u < v]
        flips = [0] * terminal_count
        for vertex in component:
            for terminal in neighbors[vertex]:
                if terminal < terminal_count:
                    flips[terminal] |= 1 << local[vertex]

        spectrum = _signed_sums(tuple(levels[v] for v in component), inside)
        for bit in range(len(component)):
            half = 1 << bit
            for start in range(0, len(spectrum), 2 * half):
                for i in range(start, start + half):
                    a, b = spectrum[i], spectrum[i + half]
                    spectrum[i], spectrum[i + half] = a + b, a - b
        baseline = spectrum[0]
        if not baseline:
            forced |= sum(1 << i for i, flip in enumerate(flips) if flip)
            continue
        combined = [0]
        for flip in flips:
            combined += [mask ^ flip for mask in combined]
        for mask, flip in enumerate(combined):
            ratios[mask] *= spectrum[flip] / baseline

    normalized = tuple(Fraction(1) if mask & forced else ratio
                       for mask, ratio in enumerate(ratios))
    return BoundaryProfile(terminal_count, terminal_edges, forced, normalized)


def profile_by_elimination(
    terminal_count: int,
    interior_coherences: Sequence[Fraction | int],
    edges: Iterable[tuple[int, int]],
    order: Sequence[int] | None = None,
) -> BoundaryProfile | None:
    """Build the exact PPT profile by eliminating interiors and leaving terminals.

    Number terminals first. The optional order permutes all original interior
    vertex indices, including zero-coherence sites. With k terminals and
    induced interior width w, tables have at most 2^(k+w) entries and the
    work is O((n + m + 1)(k + w + 1)2^(k+w)) arithmetic operations.
    """
    levels = _levels(terminal_count, interior_coherences)
    n = len(levels)
    original_order = range(terminal_count, n)
    vertices = tuple(original_order if order is None else order)
    if (len(vertices) != len(original_order) or any(type(v) is not int for v in vertices)
            or set(vertices) != set(original_order)):
        raise ValueError("The elimination order must permute the interior vertices.")
    edges = tuple(edges)
    # The zero-coherence call validates the crossing graph without building tables.
    ppt((0,) * n, edges)
    terminal_edges = _terminal_graph(terminal_count, edges)

    position = [0] * n
    for i, vertex in enumerate((*vertices, *range(terminal_count))):
        position[vertex] = i
    adjacent: list[list[int]] = [[] for _ in levels]
    for u, v in edges:
        adjacent[u].append(v)
        adjacent[v].append(u)

    buckets: list[list[tuple[tuple[int, ...], list[Fraction]]]] = [[] for _ in levels]
    forced = 0
    one = Fraction(1)
    for vertex in vertices:
        t = levels[vertex]
        if not t:
            continue
        if forced & (1 << vertex):
            return None
        incoming = buckets[vertex]
        later = {v for v in adjacent[vertex] if position[v] > position[vertex]
                 and (v < terminal_count or levels[v])}
        boundary = later.copy()
        for fields, _ in incoming:
            boundary.update(fields[1:])

        baseline = one - t * prod((table[1] for _, table in incoming), start=one)
        if baseline < 0:
            return None
        if not baseline:
            forced |= sum(1 << v for v in boundary)
        elif boundary:
            scope = tuple(sorted(boundary, key=position.__getitem__))
            bits = {v: 1 << i for i, v in enumerate(scope)}
            edge_mask = sum(bits[v] for v in later)
            children = [(tuple(bits[v] for v in fields[1:]), table)
                        for fields, table in incoming]
            ratios = [one]
            for assignment in range(1, 1 << len(scope)):
                off = one
                on = t if (assignment & edge_mask).bit_count() % 2 else -t
                for masks, table in children:
                    index = sum(1 << i for i, mask in enumerate(masks, 1) if assignment & mask)
                    off *= table[index]
                    on *= table[index + 1]
                ratios.append((off + on) / baseline)
            buckets[scope[0]].append((scope, ratios))
        incoming.clear()

    terminal_mask = (1 << terminal_count) - 1
    forced &= terminal_mask
    factors = [(tuple(1 << v for v in scope), table)
               for bucket in buckets[:terminal_count] for scope, table in bucket]
    normalized = []
    for assignment in range(terminal_mask + 1):
        ratio = one
        if not assignment & forced:
            for masks, table in factors:
                index = sum(1 << i for i, mask in enumerate(masks) if assignment & mask)
                ratio *= table[index]
        normalized.append(ratio)
    return BoundaryProfile(terminal_count, terminal_edges, forced, tuple(normalized))
