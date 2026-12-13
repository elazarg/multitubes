"""Check graph-indexed certificates and inequalities for small marked partial orders."""

from itertools import combinations, product
from math import prod

from boundary_network import equilibria
from pinned_graph import GraphResult, certify_minimum, scale_lower_bound


def _replay(vertices: int, edges: tuple[tuple[int, int], ...], n: int, d: int,
            scale: int) -> None:
    """Count equilibria at the observed displays using the original Bellman equations."""
    result = certify_minimum(vertices, edges, n, d)
    assert result.status == "certified" and result.lower_bound == scale, result
    assert result.network is not None
    counts = {}
    for state in equilibria(result.network):
        key = state[:vertices]
        counts[key] = counts.get(key, 0) + 1

    observations = [((), 1), (tuple(range(vertices)), d)]
    observations.extend(((port,), 1) for port in range(vertices))
    observations.extend((pair, n) for pair in edges)
    for marks, expected in observations:
        display = tuple(int(port in marks) for port in range(vertices))
        assert counts.get(display, 0) == scale * expected, (display, counts, expected)


def check_certificates() -> None:
    """Replay trees, branching unicyclic graphs and a complete graph."""
    path = ((0, 1), (1, 2), (2, 3))
    star = ((0, 1), (0, 2), (0, 3))
    branched = ((0, 1), (1, 2), (2, 0), (1, 3), (3, 4), (3, 5))
    clique = tuple(combinations(range(4), 2))
    _replay(4, path, 2, 10, 1)
    _replay(4, star, 2, 8, 1)
    _replay(6, branched, 2, 33, 2)
    _replay(6, branched, 2, 65, 1)
    _replay(4, clique, 4, 514, 2)
    # The product inequality gives 2 at d=92, but the minimum top after
    # doubling is 225. The scale-three divisor construction is optimal.
    assert scale_lower_bound(4, clique, 3, 92) == 3
    _replay(4, clique, 3, 92, 3)
    _replay(4, clique, 3, 113, 2)
    # At n=5 doubling fails and the genuine scale-three rounding gives a witness.
    assert scale_lower_bound(4, clique, 5, 2000) == 3
    rounded = certify_minimum(4, clique, 5, 2000)
    assert rounded.status == "certified" and rounded.lower_bound == 3
    assert rounded.network is not None
    # At n=4 the minimum tripled top is 576, which rules out d=191.
    _replay(4, clique, 4, 192, 3)
    assert scale_lower_bound(4, clique, 4, 191) == 4
    after_triple = certify_minimum(4, clique, 4, 191)
    assert after_triple.status == "certified" and after_triple.lower_bound == 4
    split = certify_minimum(4, clique, 6, 729)
    assert split.status == "certified" and split.lower_bound == 4 and split.network is not None
    dense = tuple(combinations(range(6), 2)) + tuple((0, i) for i in range(6, 11))
    # At scale four the product bound is tight, but the six-vertex clique
    # demands fifteen factors of two and has room for only twelve.
    assert scale_lower_bound(11, dense, 6, 9 ** 10) == 5
    assert certify_minimum(11, dense, 6, 9 ** 10) == GraphResult("inconclusive", 5)
    impossible = certify_minimum(4, path, 2, 7)
    assert impossible.status == "infeasible"
    assert impossible.lower_bound is None and impossible.network is None
    print("Replayed eight graph certificates against the original equations.")


def _connected_graphs(marks: int) -> list[tuple[tuple[tuple[int, int], ...], tuple[int, ...]]]:
    """Return edge sets and degrees for every connected labelled graph on the marks."""
    pairs = tuple(combinations(range(marks), 2))
    graphs = []
    for size in range(marks - 1, len(pairs) + 1):
        for edges in combinations(pairs, size):
            reached = {0}
            for _ in range(marks - 1):
                reached |= {a for a, b in edges if b in reached}
                reached |= {b for a, b in edges if a in reached}
            if len(reached) == marks:
                degrees = tuple(sum(port in pair for pair in edges) for port in range(marks))
                graphs.append((edges, degrees))
    return graphs


def check_orders() -> None:
    """Test every connected graph on three or four marks against small partial orders."""
    checked = 0
    graphs = {marks: _connected_graphs(marks) for marks in (3, 4)}
    assert tuple(map(len, graphs.values())) == (4, 38)
    for size in range(3, 6):
        pairs = tuple(combinations(range(size), 2))
        for choices in product(range(2), repeat=len(pairs)):
            relation = {pair for pair, chosen in zip(pairs, choices, strict=True) if chosen}
            if any((a, c) not in relation for a, b in relation for src, c in relation if b == src):
                continue
            upsets = tuple(state for state in product(range(2), repeat=size)
                           if all(state[a] <= state[b] for a, b in relation))
            for marks, connected in graphs.items():
                for vertices in combinations(range(size), marks):
                    counts = [0] * (1 << marks)
                    for state in upsets:
                        mask = sum(state[vertex] << i for i, vertex in enumerate(vertices))
                        counts[mask] += 1
                    for edges, degrees in connected:
                        left = prod(counts[(1 << a) | (1 << b)] for a, b in edges)
                        right = counts[-1] * prod(counts[1 << i] ** (degree - 1)
                                                  for i, degree in enumerate(degrees))
                        assert left <= right, (relation, vertices, edges, counts)
                        checked += 1
    print(f"Verified {checked:,} graph inequalities on marked partial orders.")


if __name__ == "__main__":
    check_certificates()
    check_orders()
