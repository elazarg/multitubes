"""Seek noise-independent separability certificates on small bipartite graphs.

Adjacency is a tuple of neighbor masks. A certificate is a list of
(multiplicity, signed subgroup) pairs in the stabilizer basis. Failure
to find one is inconclusive. See squarefree.md and squarefree_check.py.
"""

from functools import cache


def _bits(mask):
    while mask:
        yield mask & -mask
        mask &= mask - 1


def _subsets(mask):
    """Nonempty subsets in decreasing mask order."""
    part = mask
    while part:
        yield part
        part = (part - 1) & mask


def _tables(adjacency):
    odd, sign, reciprocal = [0], [1], [1]
    for mask in range(1, 1 << len(adjacency)):
        bit = mask & -mask
        rest = mask ^ bit
        odd.append(odd[rest] ^ adjacency[bit.bit_length() - 1])
        sign.append(sign[rest] if odd[rest] & bit else -sign[rest])
        reciprocal.append(-sum(sign[a] * reciprocal[mask ^ a] for a in _subsets(mask)))
    return odd, sign, reciprocal


def _basis(adjacency, odd, sign):
    """A unit triangular family in stabilizer coordinates."""
    basis = [{0: 1}]

    def component(mask):
        seen = frontier = mask & -mask
        while frontier:
            bit = frontier & -frontier
            fresh = adjacency[bit.bit_length() - 1] & mask & ~seen
            frontier = (frontier ^ bit) | fresh
            seen |= fresh
        return seen

    def join(left, right):
        return {a | b: i * j
                for a, i in basis[left].items() for b, j in basis[right].items()
                if not (a ^ b) & left & right}

    def column(mask):
        first = component(mask)
        if first != mask:
            return join(first, mask ^ first)
        for bit in _bits(mask):
            first = component(mask ^ bit)
            if first != mask ^ bit:
                return join(first | bit, mask ^ first)
        if sign[mask] == -1:
            return {0: 1, mask: 1}
        for left in _subsets(mask):
            right = mask ^ left
            if right and not (odd[left] & right or odd[right] & left):
                return {0: 1, mask: 1, left: -sign[left], right: -sign[right]}
        raise ValueError("No Eulerian cut. Expected a simple bipartite graph.")

    for mask in range(1, len(odd)):
        basis.append(column(mask))
    return basis


def _alternatives(full, target, odd):
    """Signed subgroups compatible with the Pauli axes of a superset."""
    for extra in (0, *_subsets(full ^ target)):
        mask = target | extra
        kernel = [0] + [a for a in _subsets(mask)
                        if not (odd[a] & (mask ^ a) or odd[mask ^ a] & a)]
        seen = set()
        for flips in (0, *_subsets(mask)):
            signs = tuple((-1) ** (flips & a).bit_count() for a in kernel)
            if signs not in seen:
                seen.add(signs)
                yield dict(zip(kernel, signs, strict=True))
                if len(seen) == len(kernel):
                    break


def certificate(adjacency: tuple[int, ...]) -> list[tuple[int, dict[int, int]]] | None:
    """Decompose the integer operator Q on a simple bipartite graph, if possible."""
    odd, sign, reciprocal = _tables(adjacency)
    full = len(odd) - 1
    basis = _basis(adjacency, odd, sign)
    residual = [reciprocal[full ^ mask] for mask in range(full + 1)]
    for mask in range(full, 0, -1):
        for a, value in basis[mask].items():
            if a != mask:
                residual[a] -= value * residual[mask]

    @cache
    def inverse(mask):
        """Express one stabilizer in the triangular basis."""
        terms = {mask: 1}
        for a, value in basis[mask].items():
            if a != mask:
                for b, weight in inverse(a).items():
                    terms[b] = terms.get(b, 0) - value * weight
        return terms

    result = []
    while min(residual) < 0:
        target = max((i for i, r in enumerate(residual) if r < 0), key=int.bit_count)
        for column in _alternatives(full, target, odd):
            cost = {}
            for a, value in column.items():
                for b, weight in inverse(a).items():
                    cost[b] = cost.get(b, 0) + value * weight
            if cost.get(target, 0) >= 0:
                continue
            if any(v > 0 and residual[b] < v for b, v in cost.items()):
                continue
            result.append((1, column))
            for b, v in cost.items():
                residual[b] -= v
            break
        else:
            return None
    result.extend((r, basis[i]) for i, r in enumerate(residual) if r)
    return result
