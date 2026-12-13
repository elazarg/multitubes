"""Exact synthesis for incomparable optional Boolean ports with a cyclic mark."""

from itertools import chain, product

from boundary_network import Edge, Network, equilibria
from two_port_pinned import realize_pinned

Column = tuple[int, int]


def _tp2(columns: tuple[Column, ...]) -> bool:
    return all(a * d >= b * c
               for i, (a, b) in enumerate(columns) for c, d in columns[i + 1:])


class _Builder:
    """Chain thresholds and implications, with the acyclic port at vertex one."""

    def __init__(self) -> None:
        self.sizes = [2, 2]
        self.implications: list[tuple[int, int, int, int]] = []

    def chain(self, size: int) -> int:
        vertex = len(self.sizes)
        self.sizes.append(size)
        return vertex

    def imply(self, source: int, threshold: int, target: int, level: int) -> None:
        if threshold < self.sizes[source] and level:
            self.implications.append((source, threshold, target, level))

    def intervals(self, observed: int, hidden: int,
                  bounds: tuple[tuple[int, int], ...]) -> None:
        """Require the hidden value at each observed level to lie in its interval."""
        for j, (lo, hi) in enumerate(bounds):
            self.imply(observed, j, hidden, lo)
            self.imply(hidden, hi + 1, observed, j + 1)

    def network(self) -> Network:
        """Eliminate inaccessible upper levels, then translate implications to edges."""
        sizes = self.sizes.copy()
        while True:
            previous = sizes.copy()
            for source, threshold, target, level in self.implications:
                if level >= sizes[target]:
                    sizes[source] = min(sizes[source], threshold)
            if sizes == previous:
                break
        assert min(sizes) > 0 and sizes[:2] == [2, 2]
        edges = [Edge(v, v, tuple(range(size))) for v, size in enumerate(sizes) if v != 1]
        for source, threshold, target, level in self.implications:
            if threshold < sizes[source]:
                edges.append(Edge(source, target, (0,) * threshold
                                  + (level,) * (sizes[source] - threshold)))
        return Network(tuple(sizes), (0,) * len(sizes), tuple(edges))


def _core(builder: _Builder, p: int, q: int, columns: tuple[Column, ...]) -> None:
    """Build the irreducible table as intersections of intervals on one chain."""
    t = columns[0][0] - columns[0][1]
    s = t + max(min(x, y) for x, y in columns)
    size = s + columns[-1][1] - columns[-1][0]
    h = builder.chain(size)
    builder.imply(p, 1, h, t)
    builder.imply(h, s, p, 1)

    bounds = []
    for x, y in columns:
        if y < x:
            lo, end = t - (x - y), t + y
        elif x < y:
            lo, end = s - x, s + (y - x)
        else:
            lo, end = t, t + x
        bounds.append((lo, end - 1))
    builder.intervals(q, h, tuple(bounds))


def _reduce(builder: _Builder, p: int, q: int, columns: tuple[Column, ...]) -> None:
    while True:
        occupied = tuple(j for j, column in enumerate(columns) if any(column))
        if len(occupied) < len(columns):
            mid = builder.chain(len(occupied))
            builder.intervals(mid, q, tuple((j, j) for j in occupied))
            q, columns = mid, tuple(columns[j] for j in occupied)

        if not any(x for x, _ in columns):
            builder.imply(p, 0, p, 1)
            break
        if not any(y for _, y in columns):
            builder.imply(p, 1, p, 2)
            break

        if all(x >= y for x, y in columns):
            mid = builder.chain(2)
            builder.imply(p, 1, mid, 1)
            p, columns = mid, tuple((x - y, y) for x, y in columns)
            continue
        if all(y >= x for x, y in columns):
            mid = builder.chain(2)
            builder.imply(mid, 1, p, 1)
            p, columns = mid, tuple((x, y - x) for x, y in columns)
            continue

        for target, source in product(range(len(columns)), repeat=2):
            if abs(target - source) != 1:
                continue
            x, y = columns[target]
            u, v = columns[source]
            reduced = columns[:target] + ((x - u, y - v),) + columns[target + 1:]
            if x >= u and y >= v and _tp2(reduced):
                mid = builder.chain(len(columns))
                bounds = tuple((min(j, source), max(j, source)) if j == target
                               else (j, j) for j in range(len(columns)))
                builder.intervals(q, mid, bounds)
                q, columns = mid, reduced
                break
        else:
            _core(builder, p, q, columns)
            return

    # With one surviving row, an interval partition gives arbitrary column counts.
    counts = tuple(x + y for x, y in columns)
    hidden = builder.chain(sum(counts))
    start = 0
    bounds = []
    for count in counts:
        bounds.append((start, start + count - 1))
        start += count
    builder.intervals(q, hidden, tuple(bounds))


def realize_binary(signature: tuple[int, ...]) -> Network | None:
    """Realize incomparable optional ports when at least one is cyclic."""
    if len(signature) != 9 or min(signature) < 0:
        return None
    a, x, b, y, c, z, u, v, d = signature
    if min(a, b, c, d) == 0:
        return None
    p_cyclic = y == c and d == u
    q_cyclic = x == b and d == v
    if p_cyclic and q_cyclic:
        if z == d:
            return realize_pinned((a, b, c, d))
        return None
    if not p_cyclic:
        if not q_cyclic:
            return None
        piece = realize_binary((a, y, c, x, b, z, v, u, d))
        if piece is None:
            return None
        order = (1, 0) + tuple(range(2, len(piece.sizes)))
        edges = tuple(Edge(order[e.source], order[e.target], e.table) for e in piece.edges)
        return Network(tuple(piece.sizes[i] for i in order),
                       tuple(piece.floors[i] for i in order), edges)

    if z != v or min(b - x, d - z) <= 0 or b - x > a or d - z > c:
        return None
    columns = ((a - (b - x), c - (d - z)), (b - x, d - z), (x, z))
    if not _tp2(columns):
        return None

    builder = _Builder()
    observer = builder.chain(3)
    builder.imply(observer, 2, 1, 1)
    builder.imply(1, 1, observer, 1)
    _reduce(builder, 0, observer, columns)
    return builder.network()


def check() -> None:
    """Replay small tables directly against the original Bellman equations."""
    keys = (((0, 0), (0, 0)), ((0, 0), (0, 1)), ((0, 1), (0, 1)),
            ((0, 0), (1, 0)), ((1, 0), (1, 0)), ((0, 0), (1, 1)),
            ((0, 1), (1, 1)), ((1, 0), (1, 1)), ((1, 1), (1, 1)))
    # Include irreducible cores with a left-skewed, balanced or right-skewed middle.
    cores = ((9, 4, 1, 3, 2, 5), (9, 4, 1, 5, 4, 5), (7, 2, 1, 5, 4, 5))
    tested = 0
    for a, b, c, d, e, f in chain(product(range(4), repeat=6), cores):
        if not (a and d and b + c and e + f):
            continue
        signature = (a, c, b + c, d, d, f, e + f, f, e + f)
        transpose = (a, d, d, c, b + c, f, f, e + f, e + f)
        expected = b <= a and e <= d and _tp2(((a, d), (b, e), (c, f)))
        for data in (signature, transpose):
            piece = realize_binary(data)
            assert (piece is not None) == expected, data
            if piece is None:
                continue
            observed = {}
            for request in product(range(2), repeat=2):
                for state in equilibria(piece, request):
                    key = request, state[:2]
                    observed[key] = observed.get(key, 0) + 1
            assert tuple(observed.get(key, 0) for key in keys) == data, data
            tested += 1
    print(f"Replayed all four requests on {tested} feasible histograms.")


if __name__ == "__main__":
    check()
