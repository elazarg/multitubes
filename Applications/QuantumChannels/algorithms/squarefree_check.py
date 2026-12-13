"""Enumerate bipartite blocks and check squarefree certificates with integers."""

from itertools import combinations_with_replacement, permutations

from squarefree import certificate


def blocks(n):
    """One representative per isomorphism class, forgetting the two colors."""
    for left in range(2, n // 2 + 1):
        right = n - left
        pool = [m for m in range(1 << left) if m.bit_count() >= 2]
        actions = [[sum(1 << p[j] for j in range(left) if m >> j & 1)
                    for m in range(1 << left)] for p in permutations(range(left))]
        seen = set()
        for cols in combinations_with_replacement(pool, right):
            if cols in seen:
                continue
            rows = tuple(sum(1 << i for i, c in enumerate(cols) if c >> j & 1)
                         for j in range(left))
            if any(r.bit_count() < 2 for r in rows):
                continue
            for p in actions:
                seen.add(tuple(sorted(p[c] for c in cols)))
                if left == right:
                    seen.add(tuple(sorted(p[r] for r in rows)))
            adjacency = tuple(r << left for r in rows) + cols
            full = (1 << n) - 1
            if all(connected(adjacency, full ^ (1 << i)) for i in range(n)):
                yield adjacency


def connected(adjacency, mask):
    reached = mask & -mask
    while True:
        old = reached
        for i, neighbors in enumerate(adjacency):
            if reached >> i & 1:
                reached |= mask & neighbors
        if reached == old:
            return reached == mask


def verify(adjacency, terms):
    """Only the proposed decomposition is used from the search."""
    assert terms is not None, adjacency
    full = (1 << len(adjacency)) - 1
    total = [0] * (full + 1)
    z = [sum(1 << i for i, neighbors in enumerate(adjacency)
             if (a & neighbors).bit_count() % 2) for a in range(full + 1)]
    for multiplicity, group in terms:
        assert type(multiplicity) is int and multiplicity > 0
        assert group[0] == 1
        # Generate the subgroup, checking character signs and common local axes.
        span = {0: 1}
        generators = []
        for a, sign in group.items():
            assert 0 <= a <= full and type(sign) is int and abs(sign) == 1
            total[a] += multiplicity * sign
            if a not in span:
                for b in generators:
                    assert a & z[b] == b & z[a]
                generators.append(a)
                span.update({b ^ a: value * sign for b, value in span.items()})
        assert span == group

    # Directly check Z times the proposed reciprocal, modulo squared variables.
    signs = []
    for a in range(full + 1):
        twice_edges = sum((a & neighbors).bit_count()
                          for i, neighbors in enumerate(adjacency) if a >> i & 1)
        signs.append((-1) ** (a.bit_count() + twice_edges // 2))
        value = total[full ^ a]
        b = a
        while b:
            value += signs[b] * total[full ^ a ^ b]
            b = (b - 1) & a
        assert value == int(a == 0), (adjacency, a, value)


def main():
    if not __debug__:
        raise RuntimeError("This exhaustive check requires assertions.")
    for graph in ((), (0,), (2, 1)):
        verify(graph, certificate(graph))
    print("Verified the empty graph, a singleton and an edge.")
    for n, expected in enumerate((1, 1, 5, 8, 42, 146, 956), start=4):
        count = 0
        for graph in blocks(n):
            verify(graph, certificate(graph))
            count += 1
        assert count == expected
        print(f"Verified {count} bipartite blocks on {n} vertices.", flush=True)


if __name__ == "__main__":
    main()
