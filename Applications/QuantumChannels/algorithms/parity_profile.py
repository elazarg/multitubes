"""Exact terminal PPT profiles compressed by interior parity rank."""

from collections.abc import Iterable, Sequence
from dataclasses import dataclass
from fractions import Fraction
from math import isqrt

if __package__:
    from .graph_ppt import ppt
    from .ppt_boundary import BoundaryProfile, _levels, _terminal_graph, profile_by_elimination
else:
    from graph_ppt import ppt
    from ppt_boundary import BoundaryProfile, _levels, _terminal_graph, profile_by_elimination

Factors = tuple[tuple[int, Fraction], ...]
_ONE = Fraction(1)


def _bits(mask: int) -> Iterable[int]:
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def _xor_sums(masks: Iterable[int]) -> list[int]:
    sums = [0]
    for mask in masks:
        sums += [value ^ mask for value in sums]
    return sums


def _project(factors: Iterable[tuple[int, Fraction]], mask: int) -> dict[int, Fraction]:
    projected: dict[int, Fraction] = {}
    for support, base in factors:
        support &= mask
        if support:
            projected[support] = projected.get(support, _ONE) * base
    return {support: base for support, base in projected.items() if base != 1}


def _root(value: Fraction, power: int) -> Fraction:
    numerator, denominator = value.numerator, value.denominator
    while power > 1 and numerator != denominator:
        a, b = isqrt(numerator), isqrt(denominator)
        if a * a != numerator or b * b != denominator:
            raise ArithmeticError("Parity factors do not give a rational ratio.")
        numerator, denominator = a, b
        power //= 2
    return Fraction(numerator, denominator)


def _basis_coordinates(rows: Iterable[int]) -> tuple[list[int], list[int]]:
    """Express each binary row as coordinates in an echelon basis of their span."""
    pivots: dict[int, tuple[int, int]] = {}
    basis = []
    coordinates = []
    for row in rows:
        coordinate = 0
        while row:
            pivot = row.bit_length()
            if pivot not in pivots:
                pivots[pivot] = row, 1 << len(basis)
                basis.append(row)
            vector, bit = pivots[pivot]
            row ^= vector
            coordinate ^= bit
        coordinates.append(coordinate)
    return basis, coordinates


def _component_factors(
    basis: Sequence[int], ratios: Sequence[Fraction]
) -> tuple[int, Factors]:
    transformed = list(ratios)
    # Multiplication and division implement the Walsh transform of the logarithms.
    for bit in range(len(basis)):
        half = 1 << bit
        for start in range(0, len(transformed), 2 * half):
            for i in range(start, start + half):
                a, b = transformed[i], transformed[i + half]
                transformed[i], transformed[i + half] = a * b, a / b
    factors = tuple((mask, 1 / value)
                    for mask, value in zip(_xor_sums(basis)[1:], transformed[1:], strict=True)
                    if value != 1)
    return 1 << (len(basis) - 1), factors


@dataclass(frozen=True, slots=True)
class ParityProfile:
    """A forced-zero set and powers of the multiplicative parity factors.

    Each pair (S, base) records base = exp(power * c_S). Only nonunit bases
    occur, with masks on unforced terminals. The common power is a power of two.
    """

    terminal_count: int
    terminal_edges: tuple[tuple[int, int], ...]
    forced_zero: int
    power: int
    factors: Factors

    def _check_mask(self, mask: int) -> None:
        if type(mask) is not int or not 0 <= mask < 1 << self.terminal_count:
            raise ValueError("Mask must be a subset of the terminals.")

    def _check_graph(self, other: "ParityProfile") -> None:
        if (self.terminal_count != other.terminal_count
                or self.terminal_edges != other.terminal_edges):
            raise ValueError("Profiles must have the same terminal graph.")

    def ratio(self, mask: int) -> Fraction:
        """Evaluate the canonical ratio at one subset of terminals."""
        self._check_mask(mask)
        if mask & self.forced_zero:
            return _ONE
        value = _ONE
        for support, base in self.factors:
            if (support & mask).bit_count() % 2:
                value *= base
        return _root(value, self.power)

    def restrict(self, mask: int) -> BoundaryProfile:
        """Materialize the induced profile with omitted terminals set to zero.

        The selected terminals are renumbered in their original order.
        This operation takes exponential time in the selected terminal count.
        """
        self._check_mask(mask)
        vertices = tuple(_bits(mask))
        positions = {vertex: i for i, vertex in enumerate(vertices)}
        edges = tuple((positions[a], positions[b]) for a, b in self.terminal_edges
                      if a in positions and b in positions)
        forced = sum(1 << i for i, vertex in enumerate(vertices)
                     if self.forced_zero & (1 << vertex))
        factors = _project(self.factors, mask)
        ratios = []
        for subset in _xor_sums(1 << v for v in vertices):
            value = _ONE
            if not subset & self.forced_zero:
                for support, base in factors.items():
                    if (support & subset).bit_count() % 2:
                        value *= base
            ratios.append(_root(value, self.power))
        return BoundaryProfile(len(vertices), edges, forced, tuple(ratios))

    def accepts(self, terminal_coherences: Sequence[Fraction | int]) -> bool:
        """Test PPT by grouping subsets with identical parity and future edge effects."""
        levels = tuple(map(Fraction, terminal_coherences))
        if len(levels) != self.terminal_count or any(not 0 <= t <= 1 for t in levels):
            raise ValueError("Supply one coherence in [0, 1] per terminal.")
        mask = sum(1 << i for i, level in enumerate(levels) if level)
        if self.forced_zero & mask:
            return False
        adjacency = [0] * self.terminal_count
        for u, v in self.terminal_edges:
            if (mask >> u) & (mask >> v) & 1:
                adjacency[u] |= 1 << v
                adjacency[v] |= 1 << u
        connected = adjacency.copy()
        columns = [0] * self.terminal_count
        for j, (support, _) in enumerate(self.factors):
            active = support & mask
            for i in _bits(active):
                connected[i] |= active
                columns[i] |= 1 << j

        # A proper prefix of a connected passing component must be strict.
        remaining = mask
        while remaining:
            first = remaining & -remaining
            remaining ^= first
            group = [first.bit_length() - 1]
            for i in group:
                fresh = connected[i] & remaining
                remaining ^= fresh
                group.extend(_bits(fresh))
            if not self._prefixes(group, levels, columns, adjacency):
                return False
        return True

    def _prefixes(
        self, group: list[int], levels: tuple[Fraction, ...], columns: list[int],
        adjacency: list[int],
    ) -> bool:
        """Evaluate all prefix sums in one component using a parity table."""
        ratios = {0: _ONE}
        table = {(0, 0): (_ONE, 0)}
        future = sum(1 << i for i in group)
        for i in sorted(group):
            bit = 1 << i
            future ^= bit
            updated = {}
            for (flip, edges), (weight, representative) in table.items():
                term = levels[i] * weight if edges & bit else -levels[i] * weight
                for label, neighbors, value, example in (
                    (flip, edges, weight, representative),
                    (flip ^ columns[i], edges ^ adjacency[i], term, representative | bit),
                ):
                    key = label, neighbors & future
                    if label not in ratios:
                        ratios[label] = self.ratio(example)
                    if key in updated:
                        value += updated[key][0]
                    updated[key] = value, example
            table = updated
            total = sum(w * ratios[f] for (f, _), (w, _) in table.items())
            if total < 0 or (future and not total):
                return False
        return True

    def __mul__(self, other: "ParityProfile") -> "ParityProfile":
        """Glue pieces with disjoint interiors and a common terminal graph and coloring."""
        self._check_graph(other)
        power = max(self.power, other.power)
        forced = self.forced_zero | other.forced_zero
        factors = _project(((support, base ** (power // piece.power))
                            for piece in (self, other) for support, base in piece.factors),
                           ~forced)
        return ParityProfile(self.terminal_count, self.terminal_edges, forced,
                             power, tuple(sorted(factors.items())))

    def distinguishing_mask(self, other: "ParityProfile") -> int:
        """Find an inclusion-minimal terminal set whose induced profiles disagree."""
        self._check_graph(other)
        forced = self.forced_zero ^ other.forced_zero
        if forced:
            return forced & -forced
        power = max(self.power, other.power)
        difference = _project(((support, base ** (sign * (power // piece.power)))
                               for piece, sign in ((self, 1), (other, -1))
                               for support, base in piece.factors), ~self.forced_zero)
        mask = 0
        for support in difference:
            mask |= support
        for bit in _bits(mask):
            smaller = mask ^ (1 << bit)
            projected = _project(difference.items(), smaller)
            if projected:
                difference = projected
                mask = smaller
        return mask

    def distinguish(self, other: "ParityProfile") -> tuple[Fraction, ...] | None:
        """Give a rational setting accepted by exactly one piece, if they disagree."""
        mask = self.distinguishing_mask(other)
        if not mask:
            return None
        chosen = self.restrict(mask).distinguish(other.restrict(mask))
        assert chosen is not None
        levels = [Fraction(0)] * self.terminal_count
        for i, level in zip(_bits(mask), chosen, strict=True):
            levels[i] = level
        return tuple(levels)


def profile(
    terminal_count: int,
    interior_coherences: Sequence[Fraction | int],
    edges: Iterable[tuple[int, int]],
) -> ParityProfile | None:
    """Construct a compressed profile on the same inputs as ppt_boundary.profile.

    Each positive component is eliminated against a binary basis for its
    terminal neighborhoods, followed by a multiplicative Walsh transform.
    Return None for an interior that fails PPT.
    """
    levels = _levels(terminal_count, interior_coherences)
    edges = tuple(edges)
    ppt((0,) * len(levels), edges)  # Validate the graph without eliminating any sites.
    terminal_edges = _terminal_graph(terminal_count, edges)
    neighbors: list[list[int]] = [[] for _ in levels]
    for u, v in edges:
        neighbors[u].append(v)
        neighbors[v].append(u)

    remaining = {i for i, level in enumerate(levels) if level}
    forced = 0
    components = []
    while remaining:
        component = [remaining.pop()]
        for vertex in component:
            for neighbor in neighbors[vertex]:
                if neighbor in remaining:
                    remaining.remove(neighbor)
                    component.append(neighbor)
        component.sort()
        local = {vertex: i for i, vertex in enumerate(component)}
        inside = [(local[u], local[v]) for u in component for v in neighbors[u]
                  if v in local and u < v]
        rows = [sum(1 << v for v in neighbors[u] if v < terminal_count) for u in component]
        basis, coordinates = _basis_coordinates(rows)
        rank = len(basis)
        reduced_edges = [(rank + i, rank + j) for i, j in inside]
        for i, row in enumerate(coordinates):
            reduced_edges.extend((j, rank + i) for j in _bits(row))
        result = profile_by_elimination(
            rank, [levels[u] for u in component], reduced_edges
        )
        if result is None:
            return None
        if result.forced_zero:
            for row in rows:
                forced |= row
        elif basis:
            components.append(_component_factors(basis, result.ratios))

    power = max((p for p, _ in components), default=1)
    factors = _project(((mask, base ** (power // p)) for p, entries in components
                        for mask, base in entries), ~forced)
    return ParityProfile(terminal_count, terminal_edges, forced,
                         power, tuple(sorted(factors.items())))
