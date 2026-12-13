"""Exact finite search for minimum two-port multiplicity realizations."""

from collections.abc import Iterator
from dataclasses import dataclass
from itertools import permutations
from math import prod

from boundary_network import Edge, Network
from two_port_pinned import one_chain_size, realize_pinned

ChainPartition = tuple[tuple[int, ...], ...]


@dataclass(frozen=True)
class MinimumRealizations:
    """Minimizers of the hidden vertex count and hidden configuration count."""

    fewest_vertices: Network
    fewest_configurations: Network


@dataclass(frozen=True)
class NormalForm:
    """An order of optional components with marked ports and local support rules."""

    predecessors: tuple[int, ...]
    marks: tuple[tuple[int, ...], ...]
    floors: tuple[int, int]
    loops: tuple[int, ...]

    def hidden_points(self) -> tuple[int, ...]:
        """Return the indices of the unmarked points in topological order."""
        return tuple(i for i, ports in enumerate(self.marks) if not ports)

    def signature(self, upsets: tuple[int, ...]) -> tuple[int, ...]:
        """Count extensions by their off, deficit or supported status at each port."""
        display_masks = [0, 0]
        supply_masks = [0, 0]
        for i, ports in enumerate(self.marks):
            point = 1 << i
            for port in ports:
                display_masks[port] = point
                support = point if port in self.loops or len(ports) == 2 else 0
                supply_masks[port] = self.predecessors[i] | support

        histogram = [0] * 9
        for active in upsets:
            p, q = (2 if self.floors[i] else int(bool(display_masks[i] & active))
                    + int(bool(supply_masks[i] & active)) for i in range(2))
            histogram[3 * p + q] += 1
        a, b, c, d, e, f, g, h, i = histogram
        return a, c, b + c, g, d + g, i, h + i, f + i, e + f + h + i

    def realize(self, chains: ChainPartition) -> Network:
        """Encode each hidden chain by its number of active points."""
        sizes = (2, 2) + tuple(len(chain) + 1 for chain in chains)
        floors = self.floors + (0,) * len(chains)
        locations = [tuple((port, 1) for port in ports) for ports in self.marks]
        identity = (0, 1)
        edges = [Edge(port, port, identity) for port in self.loops]
        for ports in self.marks:
            if len(ports) == 2:
                p, q = ports
                edges.extend((Edge(p, q, identity), Edge(q, p, identity)))
        for vertex, chain in enumerate(chains, start=2):
            edges.append(Edge(vertex, vertex, tuple(range(sizes[vertex]))))
            for level, point in enumerate(reversed(chain), start=1):
                locations[point] = ((vertex, level),)

        for point, predecessors in enumerate(self.predecessors):
            for lower in range(point):
                if not predecessors & (1 << lower):
                    continue
                for source, threshold in locations[lower]:
                    for target, output in locations[point]:
                        if source != target:
                            table = (0,) * threshold + (output,) * (sizes[source] - threshold)
                            edges.append(Edge(source, target, table))
        return Network(sizes, floors, tuple(edges))


def _orders(size: int, total: int) -> Iterator[tuple[tuple[int, ...], tuple[int, ...]]]:
    """Enumerate topologically indexed orders with exactly total upsets."""
    def extend(predecessors: tuple[int, ...], upsets: tuple[int, ...]):
        i = len(predecessors)
        remaining = size - i
        # Each new maximal point adds at least one upset and at most doubles the count.
        if not len(upsets) + remaining <= total <= len(upsets) << remaining:
            return
        if not remaining:
            yield predecessors, upsets
            return
        with_new = tuple(active | (1 << i) for active in upsets)
        # The predecessor set of a new maximal point is the complement of an upset.
        for complement in upsets:
            lower = ((1 << i) - 1) ^ complement
            without_new = tuple(active for active in upsets if not active & lower)
            yield from extend((*predecessors, lower), with_new + without_new)

    yield from extend((), (0,))


def _normal_forms(signature: tuple[int, ...]) -> Iterator[tuple[NormalForm, tuple[int, ...]]]:
    """Read forced ports, cycles and coincidences from the data before ordering the points."""
    a, x, b, y, c, z, u, v, d = signature
    floors = (int(a + b == 0), int(a + c == 0))
    optional = tuple(i for i in range(2) if not floors[i])
    coincident = a > 0 and b == c == 0
    groups = ((0, 1),) if coincident else tuple((i,) for i in optional)
    # Every optional acyclic port has a deficit in its principal upset.
    deficits = (c - y + d - u, b - x + d - v)
    loops = () if coincident else tuple(i for i in optional if deficits[i] == 0)
    unforced = a + x + y + z
    cyclic_marks = len(loops) + int(coincident)
    for hidden in range(unforced - cyclic_marks):
        size = hidden + len(groups)
        for predecessors, upsets in _orders(size, a + b + c + d):
            for marked in permutations(range(size), len(groups)):
                if len(marked) == 2:
                    p, q = marked
                    if bool(predecessors[p] & (1 << q)) != (b == 0):
                        continue
                    if bool(predecessors[q] & (1 << p)) != (c == 0):
                        continue
                marks = [()] * size
                for point, ports in zip(marked, groups, strict=True):
                    marks[point] = ports
                yield NormalForm(predecessors, tuple(marks), floors, loops), upsets


def exclusive_counts(signature: tuple[int, ...]) -> tuple[int, ...]:
    """Count blocked, free and supplied pairs for two incomparable acyclic marks."""
    a, x, b, y, c, z, u, v, d = signature
    m = d - u - v + z
    return (a - b + x - c + y + m, b - x - m, x - v + z,
            c - y - m, m, v - z, y - u + z, u - z, z)


def _passes_bounds(signature: tuple[int, ...]) -> bool:
    """Reject negative histogram cells, negative minors and impossible deficits."""
    a, x, b, y, c, z, u, v, d = signature
    rows = ((a, b - x, x), (c - y, d - u - v + z, v - z), (y, u - z, z))
    if min(map(min, rows)) < 0:
        return False
    pairs = ((0, 1), (0, 2), (1, 2))
    for i, j in pairs:
        for k, l in pairs:
            if rows[i][k] * rows[j][l] < rows[i][l] * rows[j][k]:
                return False
    for table in (rows, tuple(zip(*rows, strict=True))):
        if table[1][0] > table[0][0] or table[1][1] > table[0][1]:
            return False
        if sum(table[1][1:]) > sum(table[0][1:]):
            return False
        if b and c and table[1][2] > table[0][2]:
            return False
    if b > x and c > y:
        # Both incomparable ports can be deficient. Check the mixed counts at saturation.
        cells = exclusive_counts(signature)
        r, f, i, g, m, k, j, h, s = cells
        if min(cells) < 0 or not m:
            return False
        if f and k and g == m * r and h == m * s and j % m:
            return False
        if g and h and f == m * r and k == m * s and i % m:
            return False
    return True


def _chain_partitions(form: NormalForm) -> Iterator[ChainPartition]:
    """Partition the hidden points into reachability chains in topological order."""
    hidden = form.hidden_points()

    def extend(chains: ChainPartition, index: int) -> Iterator[ChainPartition]:
        if index == len(hidden):
            yield chains
            return
        point = hidden[index]
        for i, chain in enumerate(chains):
            if form.predecessors[point] & (1 << chain[-1]):
                yield from extend(chains[:i] + ((*chain, point),) + chains[i + 1:], index + 1)
        yield from extend((*chains, (point,)), index + 1)

    yield from extend((), 0)


def minimum_realizations(signature: tuple[int, ...]) -> MinimumRealizations | None:
    """Optimize each hidden cost for a realizable two-Boolean-port signature.

    Within each display group 00, 01, 10, 11, the signature gives the counts
    for the requests below that display in lexicographic order. The unforced
    fixed points include the empty and principal upsets of the hidden cyclic
    components, giving a finite bound on the number of hidden order points.
    """
    if len(signature) != 9 or any(count < 0 for count in signature) or not signature[-1]:
        return None
    if not _passes_bounds(signature):
        return None
    a, x, b, y, c, z, u, v, d = signature
    if max(b + u, c + v, d) > a + x + y + z:
        return None
    least_product = max(signature)
    least_vertices = int(least_product > 1)
    if min(a, b, c, d) > 0:
        least_product = max(least_product, a + d - min(b, c))
        if one_chain_size((a, b, c, d)) is None:
            least_vertices = 2
        elif x == b and y == c and z == u == v == d:
            # The optimal pinned chain already has every port supplied.
            piece = realize_pinned((a, b, c, d))
            assert piece is not None
            return MinimumRealizations(piece, piece)
    fewest_vertices = None
    fewest_configurations = None
    vertices_cost = (float('inf'), float('inf'))
    configurations_cost = (float('inf'), float('inf'))

    for form, upsets in _normal_forms(signature):
        if form.signature(upsets) != signature:
            continue
        for chains in _chain_partitions(form):
            vertices = len(chains)
            hidden_configurations = prod(len(chain) + 1 for chain in chains)
            if ((vertices, hidden_configurations) >= vertices_cost
                    and (hidden_configurations, vertices) >= configurations_cost):
                continue
            piece = form.realize(chains)
            if (vertices, hidden_configurations) < vertices_cost:
                fewest_vertices = piece
                vertices_cost = vertices, hidden_configurations
            if (hidden_configurations, vertices) < configurations_cost:
                fewest_configurations = piece
                configurations_cost = hidden_configurations, vertices
            if (vertices, hidden_configurations) == (least_vertices, least_product):
                return MinimumRealizations(piece, piece)
    if fewest_vertices is None or fewest_configurations is None:
        return None
    return MinimumRealizations(fewest_vertices, fewest_configurations)
