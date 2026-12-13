"""Unweighted synthesis of the four pinned counts at two Boolean ports."""

from itertools import product
from math import gcd, prod

from boundary_network import Edge, Network, equilibria

Matrix = tuple[int, int, int, int]


def one_chain_size(counts: Matrix) -> int | None:
    """Minimum chain size for positive data, counting no hidden vertex as size one."""
    a, b, c, d = counts
    if min(counts) <= 0:
        raise ValueError("The one-chain test requires four positive counts.")
    if min(b, c) > min(a, d) or b + c > a + d:
        return None
    return a + d - min(b, c)


class _Builder:
    """A graph of implications between thresholds, with an identity at every vertex."""

    def __init__(self) -> None:
        self.sizes: list[int] = []
        self.edges: list[Edge] = []
        self.forced: set[int] = set()

    def chain(self, size: int) -> int:
        vertex = len(self.sizes)
        self.sizes.append(size)
        self.edges.append(Edge(vertex, vertex, tuple(range(size))))
        return vertex

    def wire(self, source: int, target: int, threshold: int = 1, level: int = 1) -> None:
        if level and threshold < self.sizes[source]:
            table = tuple(level if i >= threshold else 0 for i in range(self.sizes[source]))
            self.edges.append(Edge(source, target, table))

    def unary(self, port: int, off: int, on: int) -> None:
        if max(off, on) > 1:
            h = self.chain(max(off, on))
            self.wire(h, port, off)
            self.wire(port, h, level=max(0, off - on))

    def shear(self, source: int, target: int, k: int) -> None:
        self.wire(source, target)
        if k > 1:
            h = self.chain(k)
            self.wire(source, h, level=k - 1)
            self.wire(h, target)

    def core(self, p: int, q: int, a: int, b: int, c: int, d: int) -> None:
        size = a + d - min(b, c)
        if size == 1:
            return
        h = self.chain(size)
        self.wire(p, h, level=max(0, a - c))
        self.wire(q, h, level=max(0, a - b))
        self.wire(h, p, max(a, b))
        self.wire(h, q, max(a, c))

    def network(self) -> Network:
        floors = tuple(int(v in self.forced) for v in range(len(self.sizes)))
        return Network(tuple(self.sizes), floors, tuple(self.edges))


def _quotient(a: int, b: int, c: int, d: int) -> int:
    """Maximum number of copies of the nonzero second vector in the first."""
    return min(x // y for x, y in ((a, c), (b, d)) if y)


def realize_pinned(counts: Matrix) -> Network | None:
    """Realize N(z,z) in order 00, 01, 10, 11, or reject infeasible data."""
    a, b, c, d = counts
    if min(counts) < 0 or d == 0 or a * d < b * c:
        return None
    graph = _Builder()
    p, q = graph.chain(2), graph.chain(2)
    while True:
        if not a:
            if b:
                graph.forced.add(q)
                graph.unary(p, b, d)
            elif c:
                graph.forced.add(p)
                graph.unary(q, c, d)
            else:
                graph.forced.update((p, q))
                if d > 1:
                    graph.chain(d)
            break
        if min(b, c) <= min(a, d) and b + c <= a + d:
            graph.core(p, q, a, b, c, d)
            break
        if a * d == b * c:
            r = gcd(a, b)
            graph.unary(p, r, c // (a // r))
            graph.unary(q, a // r, b // r)
            break
        # Factor out a maximal shear on the left (rows) or right (columns).
        mid = graph.chain(2)
        if a >= c and b >= d:
            k = _quotient(a, b, c, d)
            graph.shear(p, mid, k)
            p, a, b = mid, a - k * c, b - k * d
        elif a <= c and b <= d:
            k = _quotient(c, d, a, b)
            graph.shear(mid, p, k)
            p, c, d = mid, c - k * a, d - k * b
        elif a >= b and c >= d:
            k = _quotient(a, c, b, d)
            graph.shear(q, mid, k)
            q, a, c = mid, a - k * b, c - k * d
        else:
            assert a <= b and c <= d
            k = _quotient(b, d, a, c)
            graph.shear(mid, q, k)
            q, b, d = mid, b - k * a, d - k * c
    return graph.network()


def check() -> None:
    """Read every constructed matrix back from the original equations."""
    tested = 0
    for counts in product(range(6), repeat=4):
        a, b, c, d = counts
        graph = realize_pinned(counts)
        if graph is None:
            assert not d or a * d < b * c, counts
            continue
        assert d and a * d >= b * c
        if min(counts):
            size = one_chain_size(counts)
            assert (len(graph.sizes) <= 3) == (size is not None)
            if size is not None:
                assert prod(graph.sizes[2:]) == size
        for request in product(range(2), repeat=2):
            observed = [0] * 4
            for p, q, *_ in equilibria(graph, request):
                observed[2 * p + q] += 1
            mask = 2 * request[0] + request[1]
            expected = [n if i & mask == mask else 0 for i, n in enumerate(counts)]
            assert observed == expected, (counts, graph, request, observed)
        tested += 1
    print(f"Replayed all four requests on {tested} feasible matrices with entries 0 to 5.")


if __name__ == "__main__":
    check()
