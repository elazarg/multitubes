"""Exact product-basis expansions for even CZ rings sharing one edge."""

from collections.abc import Iterable, Sequence
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from math import prod

if __package__:
    from .ring_dephasing import _IDENTITY, _multiply, _path_passes, _transfer
else:
    from ring_dephasing import _IDENTITY, _multiply, _path_passes, _transfer


@dataclass(frozen=True, slots=True)
class Profile:
    """Exact coefficients and forced zeros for the shared edge's endpoint coherences."""

    left: Fraction
    right: Fraction
    both: Fraction
    force_left_zero: bool = False
    force_right_zero: bool = False

    def accepts(self, x: Fraction | int, y: Fraction | int) -> bool:
        """Test two endpoint coherences against the profile."""
        x, y = Fraction(x), Fraction(y)
        return (0 <= x <= 1 and 0 <= y <= 1
                and (not self.force_left_zero or x == 0)
                and (not self.force_right_zero or y == 0)
                and x * self.left + y * self.right + x * y * self.both <= 1)

    def __mul__(self, other: "Profile") -> "Profile":
        """Combine interiors with the same terminal graph and terminal coloring.

        The caller must supply compatible path parities.
        """
        if type(self) is not type(other):
            raise ValueError("The two terminal graphs must agree on the shared edge.")
        return type(self)(self.left * other.left, self.right * other.right,
                          self.both * other.both,
                          self.force_left_zero or other.force_left_zero,
                          self.force_right_zero or other.force_right_zero)


def _path_sums(levels: Sequence[Fraction]) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    """Give the path sum and its variants with either or both end signs flipped."""
    matrix = _IDENTITY
    for level in levels:
        matrix = _multiply(matrix, _transfer(level))
    a, b, c, d = matrix
    return a + b, c + d, a - b, c - d


def profile(pages: Sequence[Sequence[Fraction | int]]) -> Profile | None:
    """Compute the endpoint acceptance profile in linear exact arithmetic.

    Each page lists only its internal coherences, in order from the left
    endpoint to the right, with positive even length. Return None if an
    interior fails the path PPT test.
    """
    interiors = tuple(tuple(map(Fraction, page)) for page in pages)
    _pages(tuple(map(len, interiors)))
    return _interior_profile(interiors)


def _interior_profile(interiors: Sequence[tuple[Fraction, ...]]) -> Profile | None:
    if any(not 0 <= level <= 1 for page in interiors for level in page):
        raise ValueError("Coherences must lie in [0, 1].")
    one = Fraction(1)
    combined = Profile(one, one, one)
    for levels in interiors:
        if not _path_passes(levels):
            return None
        if 0 not in levels:
            base, left, right, both = _path_sums(levels)
            piece = (Profile(left / base, right / base, both / base) if base
                     else Profile(one, one, one, True, True))
        else:
            first_zero = levels.index(0)
            last_zero = next(i for i in range(len(levels) - 1, -1, -1) if not levels[i])
            left_base, left_flip, _, _ = _path_sums(levels[:first_zero])
            right_base, _, right_flip, _ = _path_sums(levels[last_zero + 1:])
            left = left_flip / left_base if left_base else one
            right = right_flip / right_base if right_base else one
            piece = Profile(left, right, left * right, not left_base, not right_base)
        combined *= piece
    return combined


def _pages(page_sizes: Sequence[int], *, shared_edge: bool = True) -> tuple[range, ...]:
    if shared_edge and (
        not page_sizes or any(type(size) is not int or size < 2 or size % 2 for size in page_sizes)
    ):
        raise ValueError("Supply at least one page with a positive even internal vertex count.")
    if not shared_edge and (
        len(page_sizes) < 2 or any(type(size) is not int or size < 1 for size in page_sizes)
        or len({size % 2 for size in page_sizes}) != 1
    ):
        raise ValueError("Supply at least two paths of positive internal size and the same parity.")
    pages = []
    start = 2
    for size in page_sizes:
        pages.append(range(start, start + size))
        start += size
    return tuple(pages)


def fused_edges(page_sizes: Sequence[int]) -> tuple[tuple[int, int], ...]:
    """Give the edges with u and v first, followed by each page's internal vertices."""
    return _parallel_edges(_pages(page_sizes), shared_edge=True)


def _parallel_edges(
    pages: Sequence[range], *, shared_edge: bool
) -> tuple[tuple[int, int], ...]:
    edges = [(0, 1)] if shared_edge else []
    for page in pages:
        path = (0, *page, 1)
        edges.extend(zip(path, path[1:]))
    return tuple(edges)


def _mask(vertices: Iterable[int]) -> int:
    return sum(1 << v for v in vertices)


def _components(support: int, neighbors: tuple[int, ...]) -> list[int]:
    components = []
    while support:
        first = support & -support
        pending = first
        support ^= first
        component = first
        while pending:
            bit = pending & -pending
            pending ^= bit
            reached = neighbors[bit.bit_length() - 1] & support
            support ^= reached
            pending |= reached
            component |= reached
        components.append(component)
    return components


@cache
def _basis(
    page_sizes: tuple[int, ...], *, shared_edge: bool = True
) -> tuple[tuple[tuple[int, int], ...], ...]:
    pages = _pages(page_sizes, shared_edge=shared_edge)
    n = 2 + sum(page_sizes)
    full = (1 << n) - 1
    adjacent = [0] * n
    for u, v in _parallel_edges(pages, shared_edge=shared_edge):
        adjacent[u] |= 1 << v
        adjacent[v] |= 1 << u
    neighbors = tuple(adjacent)
    page_masks = tuple(_mask(path) for path in pages)
    same_color = page_sizes[0] % 2

    result = []
    for support in range(full + 1):
        factors = []
        for component in _components(support, neighbors):
            complete = tuple(component & page == page for page in page_masks)
            count = sum(complete)
            if component & 3 != 3 or not count or count % 2 != shared_edge:
                factors.append((component, 1))
                continue
            left = 3 if same_color else 1
            for path, page, is_complete in zip(pages, page_masks, complete):
                if is_complete:
                    left |= _mask(path[1::2])
                    continue
                if same_color:
                    left |= component & page
                    continue
                # Put the initial tail on u's side. The rest of this
                # component's incomplete page is the tail at v.
                for vertex in path:
                    bit = 1 << vertex
                    if not component & bit:
                        break
                    left |= bit
            for side in (left, component ^ left):
                factors.append((side, -(-1) ** len(_components(side, neighbors))))
        result.append(tuple(factors))
    return tuple(result)


def product_factors(page_sizes: Sequence[int], support: int) -> tuple[tuple[int, int], ...]:
    """Give the factors I + sign K_mask for the specified support."""
    return _product_factors(_basis(tuple(page_sizes)), support)


def _product_factors(
    basis: tuple[tuple[tuple[int, int], ...], ...], support: int
) -> tuple[tuple[int, int], ...]:
    if not 0 <= support < len(basis):
        raise ValueError("The support must be a valid vertex mask.")
    return basis[support]


def coefficients(
    coherences: Sequence[Fraction | int], page_sizes: Sequence[int]
) -> tuple[Fraction, ...]:
    """Give exact signed weights for the product basis, indexed by support."""
    return _coefficients(coherences, _basis(tuple(page_sizes)))


def _coefficients(
    coherences: Sequence[Fraction | int], basis: tuple[tuple[tuple[int, int], ...], ...]
) -> tuple[Fraction, ...]:
    levels = tuple(map(Fraction, coherences))
    if 1 << len(levels) != len(basis) or any(not 0 <= level <= 1 for level in levels):
        raise ValueError("Supply one coherence in [0, 1] per vertex.")
    weights = [prod((t for v, t in enumerate(levels) if support & (1 << v)),
                    start=Fraction(1)) for support in range(len(basis))]
    for support in range(len(basis) - 1, 0, -1):
        terms = [(0, 1)]
        for block, sign in basis[support]:
            terms += [(mask | block, scalar * sign) for mask, scalar in terms]
        for mask, sign in terms[:-1]:
            weights[mask] -= sign * weights[support]
    return tuple(weights)
