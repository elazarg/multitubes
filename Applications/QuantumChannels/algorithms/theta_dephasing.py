"""Exact product-basis expansions and endpoint profiles for parallel CZ paths."""

from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction

if __package__:
    from . import fused_rings
else:
    import fused_rings


@dataclass(frozen=True, slots=True)
class Profile(fused_rings.Profile):
    """Endpoint profile for parallel paths with no shared edge."""

    def accepts(self, x: Fraction | int, y: Fraction | int) -> bool:
        """Test the single-endpoint and joint PPT inequalities."""
        x, y = Fraction(x), Fraction(y)
        if (not 0 <= x <= 1 or not 0 <= y <= 1
                or (self.force_left_zero and x) or (self.force_right_zero and y)):
            return False
        left, right = x * self.left, y * self.right
        return left <= 1 and right <= 1 and 1 - left - right + x * y * self.both >= 0


def theta_edges(page_sizes: Sequence[int]) -> tuple[tuple[int, int], ...]:
    """Give the parallel path edges, with endpoints 0 and 1 followed by interiors."""
    return fused_rings._parallel_edges(
        fused_rings._pages(page_sizes, shared_edge=False), shared_edge=False
    )


def product_factors(page_sizes: Sequence[int], support: int) -> tuple[tuple[int, int], ...]:
    """Give the product-basis factors I + sign K_mask at a given support."""
    basis = fused_rings._basis(tuple(page_sizes), shared_edge=False)
    return fused_rings._product_factors(basis, support)


def coefficients(
    coherences: Sequence[Fraction | int], page_sizes: Sequence[int]
) -> tuple[Fraction, ...]:
    """Give exact signed weights for the product basis, indexed by support mask."""
    basis = fused_rings._basis(tuple(page_sizes), shared_edge=False)
    return fused_rings._coefficients(coherences, basis)


def profile(pages: Sequence[Sequence[Fraction | int]]) -> Profile | None:
    """Build the endpoint profile in linear exact arithmetic.

    Supply at least two paths, with only their internal coherences in path
    order. The positive internal vertex counts must all have the same parity.
    Return None if any interior fails the path PPT test.
    """
    interiors = tuple(tuple(map(Fraction, page)) for page in pages)
    fused_rings._pages(tuple(map(len, interiors)), shared_edge=False)
    result = fused_rings._interior_profile(interiors)
    if result is None:
        return None
    return Profile(result.left, result.right, result.both,
                   result.force_left_zero, result.force_right_zero)
