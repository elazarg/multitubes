"""Terminal budget requirements for assigning edge tokens to their endpoints."""

from collections.abc import Iterable, Sequence
from dataclasses import dataclass

from pinned_equality import _assign


@dataclass(frozen=True, slots=True)
class TokenProfile:
    """Least joint payment at each subset of terminals, indexed by its bit mask."""

    required: tuple[int, ...]

    def accepts(self, budgets: Sequence[int]) -> bool:
        """Decide whether terminal slot budgets suffice for all demands."""
        if (1 << len(budgets) != len(self.required)
                or any(type(b) is not int or b < 0 for b in budgets)):
            raise ValueError("Supply one nonnegative integer budget per terminal.")
        sums = [0]
        for b in budgets:
            sums += [s + b for s in sums]
        return all(cost <= slots for cost, slots in zip(self.required, sums, strict=True))

    def __add__(self, other: "TokenProfile") -> "TokenProfile":
        """Join pieces with the same terminal list and separate token demands."""
        paired = zip(self.required, other.required, strict=True)
        return TokenProfile(tuple(a + b for a, b in paired))

    def distinguish(self, other: "TokenProfile") -> tuple[int, ...] | None:
        """Give a budget vector accepted by just one profile, or None for agreement."""
        if len(self.required) != len(other.required):
            raise ValueError("Profiles must have the same number of terminals.")
        k = len(self.required).bit_length() - 1
        for mask, (a, b) in enumerate(zip(self.required, other.required, strict=True)):
            if a != b:
                cheaper = self if a < b else other
                order = sorted(range(k), key=lambda i: not mask & (1 << i))
                return cheaper.allocate(order)
        return None

    def allocate(self, order: Sequence[int]) -> tuple[int, ...]:
        """Realize each successive prefix minimum in the given terminal order."""
        if len(self.required) != 1 << len(order) or sorted(order) != list(range(len(order))):
            raise ValueError("Expected a permutation of the terminals.")
        allocation = [0] * len(order)
        mask = 0
        for v in order:
            larger = mask | (1 << v)
            allocation[v] = self.required[larger] - self.required[mask]
            mask = larger
        return tuple(allocation)


def profile(
    terminal_count: int, interior_budgets: Sequence[int], edges: Iterable[tuple[int, int, int]]
) -> TokenProfile | None:
    """Compute a demand profile for terminals numbered first and interiors after them.

    An edge (u, v, d) requires d tokens to be assigned to u or v. Return None
    for failure even with unlimited terminal budgets. Tokens are explicit in
    the matching search, as in the coprime-basis application.
    """
    if type(terminal_count) is not int or terminal_count < 0:
        raise ValueError("Expected a nonnegative number of terminals.")
    if any(type(b) is not int or b < 0 for b in interior_budgets):
        raise ValueError("Expected nonnegative integer budgets.")
    edges = tuple(edges)
    n = terminal_count + len(interior_budgets)
    for u, v, d in edges:
        if (any(type(z) is not int for z in (u, v, d))
                or not 0 <= u < n or not 0 <= v < n or u == v or d < 0):
            raise ValueError("Supply distinct valid endpoints and nonnegative integer demands.")

    # For each subset remove the demands payable by other terminals.
    # Identify the chosen terminals with one vertex at index zero.
    index = [0] * terminal_count + list(range(1, len(interior_budgets) + 1))
    requirements = []
    for mask in range(1 << terminal_count):
        pairs = []
        demands = []
        for u, v, demand in edges:
            if any(w < terminal_count and not mask & (1 << w) for w in (u, v)):
                continue
            pairs.append((index[u], index[v]))
            demands.append(demand)
        local = tuple(pairs)
        low, high = 0, sum(demands) if mask else 0
        if not mask and isinstance(_assign(local, demands, [0, *interior_budgets]), tuple):
            return None
        while low < high:
            mid = (low + high) // 2
            if isinstance(_assign(local, demands, [mid, *interior_budgets]), tuple):
                low = mid + 1
            else:
                high = mid
        requirements.append(low)
    return TokenProfile(tuple(requirements))
