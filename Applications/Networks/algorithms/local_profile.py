"""Recover a terminal budget function from small-subset minimum-payment queries."""

from collections.abc import Callable
from dataclasses import dataclass
from itertools import combinations


@dataclass(frozen=True, slots=True)
class LocalProfile:
    """Nonzero Boolean Möbius coefficients of a terminal demand function."""

    terminal_count: int
    coefficients: tuple[tuple[int, int], ...]

    def required(self, mask: int) -> int:
        """Return the minimum joint payment required at these terminals."""
        if type(mask) is not int or not 0 <= mask < (1 << self.terminal_count):
            raise ValueError("Invalid terminal mask.")
        return sum(value for subset, value in self.coefficients if subset & mask == subset)

    def distinguish(self, other: "LocalProfile") -> int | None:
        """Return a subset with different minimum payments, or None for agreement."""
        if self.terminal_count != other.terminal_count:
            raise ValueError("Expected profiles on the same terminals.")
        first, second = dict(self.coefficients), dict(other.coefficients)
        for mask in sorted(first.keys() | second.keys(), key=int.bit_count):
            if first.get(mask) != second.get(mask):
                return mask
        return None


def recover(
    terminal_count: int, width: int, minimum: Callable[[int], int]
) -> LocalProfile:
    """Learn a feasible demand profile promised to have degree at most width.

    Each call to minimum(mask) gives the smallest joint terminal budget on
    mask allowing an assignment with all other terminal budgets unrestricted.
    The caller guarantees that the empty-set value is zero.
    """
    if not 0 <= width <= terminal_count:
        raise ValueError("Expected a degree between zero and the number of terminals.")
    coefficients = {}
    for size in range(1, width + 1):
        for sites in combinations(range(terminal_count), size):
            mask = sum(1 << i for i in sites)
            value = minimum(mask)
            proper = (mask - 1) & mask
            while proper:
                value -= coefficients.get(proper, 0)
                proper = (proper - 1) & mask
            if value:
                coefficients[mask] = value
    return LocalProfile(terminal_count, tuple(coefficients.items()))
