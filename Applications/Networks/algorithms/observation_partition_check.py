"""Compare count queries with exact mixed-radix tensors of small chain networks."""

from collections import Counter
from itertools import product
from random import Random

from boundary_network import Edge, Network
from observation_partition import recover_partition, structural_factors


def equilibria(domain_sizes, edges, floors, ports, pinned=frozenset()):
    """Enumerate states after adding port loops and raising the requested floors."""
    for values in product(*(range(size) for size in domain_sizes)):
        supply = list(floors)
        for edge in edges:
            signal = edge.table[values[edge.source]]
            supply[edge.target] = max(supply[edge.target], signal)
        updated = supply.copy()
        for port in ports:
            updated[port] = max(updated[port], values[port])
        for port in pinned:
            updated[port] = domain_sizes[port] - 1
        if values == tuple(updated):
            yield values, supply


def marginal(histogram, axes):
    """Sum a sparse mixed-radix tensor over the unselected axes."""
    result = Counter()
    for coordinate, count in histogram.items():
        result[tuple(coordinate[axis] for axis in axes)] += count
    return result


def factors(histogram, blocks):
    """Test exact normalized factorization, including cells with zero count."""
    marginals = [marginal(histogram, block) for block in blocks]
    expected_support = 1
    for counts in marginals:
        expected_support *= len(counts)
    if len(histogram) != expected_support:
        return False
    normalization = histogram.total() ** (len(blocks) - 1)
    for coordinate, count in histogram.items():
        weight = 1
        for block, counts in zip(blocks, marginals):
            weight *= counts[tuple(coordinate[axis] for axis in block)]
        if count * normalization != weight:
            return False
    return True


def check_finest(histogram, blocks, arity):
    """Compare the recovered blocks with every bipartition of the tensor axes."""
    assert factors(histogram, blocks), (histogram, blocks)
    for mask in range(1, 1 << (arity - 1)):
        left = tuple(axis for axis in range(arity) if mask & (1 << axis))
        right = tuple(axis for axis in range(arity) if not mask & (1 << axis))
        whole_blocks = all(
            all(axis in left for axis in block) or all(axis in right for axis in block)
            for block in blocks
        )
        assert factors(histogram, (left, right)) == whole_blocks, (histogram, left, right)


def supply_coordinate(values, supply, ports):
    """Encode display and original supply in one coordinate per port."""
    return tuple(values[port] * (values[port] + 1) // 2 + supply[port] for port in ports)


def check_structural(domain_sizes, edges, floors, ports, blocks, histogram):
    """Compare structural factors with the oracle's partition and the exact histogram."""
    arity = len(ports)
    order = (*ports, *(v for v in range(len(domain_sizes)) if v not in ports))
    indices = {vertex: index for index, vertex in enumerate(order)}
    network = Network(
        tuple(domain_sizes[v] for v in order),
        tuple(floors[v] for v in order),
        tuple(Edge(indices[e.source], indices[e.target], e.table) for e in edges),
    )
    factors = structural_factors(network, arity)
    factor_axes = [tuple(v for v in vertices if v < arity) for vertices, _ in factors]
    assert tuple(axes for axes in factor_axes if axes) == blocks, (factors, blocks)
    factor_tables = []
    for (_, factor), axes in zip(factors, factor_axes):
        local_ports = tuple(range(len(axes)))
        factor_tables.append(Counter(
            supply_coordinate(values, supply, local_ports)
            for values, supply in equilibria(factor.sizes, factor.edges, factor.floors, local_ports)
        ))
    combined = Counter()
    for entries in product(*(table.items() for table in factor_tables)):
        coordinate = [0] * arity
        weight = 1
        for axes, (entry, count) in zip(factor_axes, entries):
            for axis, status in zip(axes, entry):
                coordinate[axis] = status
            weight *= count
        combined[tuple(coordinate)] += weight
    assert combined == histogram, (factors, combined, histogram)


def check_instance(domain_sizes, edges, floors, ports, expected=None):
    """Verify the partition and scalar query bound against full enumeration."""
    queries = set()

    def count(pinned):
        assert pinned not in queries
        queries.add(pinned)
        return sum(1 for _ in equilibria(domain_sizes, edges, floors, ports, pinned))

    partition = recover_partition(ports, count)
    if expected is not None:
        assert partition == expected, (partition, expected)
    arity = len(ports)
    assert len(queries) <= 1 + arity * (3 + 2 * (arity - 1).bit_length())
    axes = {port: axis for axis, port in enumerate(ports)}
    blocks = tuple(tuple(axes[port] for port in block) for block in partition)
    assert sorted(axis for block in blocks for axis in block) == list(range(arity))
    displays, statuses, supplies = Counter(), Counter(), Counter()
    for values, supply in equilibria(domain_sizes, edges, floors, ports):
        displays[tuple(values[port] for port in ports)] += 1
        statuses[tuple(2 * values[port] - (values[port] > supply[port])
                       for port in ports)] += 1
        supplies[supply_coordinate(values, supply, ports)] += 1
    if ports:
        for histogram in (displays, statuses, supplies):
            check_finest(histogram, blocks, arity)
    check_structural(domain_sizes, edges, floors, ports, blocks, supplies)


def main():
    """Exercise forced ports, mixed chain lengths, and indirect dependencies."""
    check_instance((), (), (), (), ())
    # The first two ports share only a hidden downstream choice.
    check_instance(
        (2, 3, 1, 2, 3, 2),
        (Edge(0, 5, (0, 1)), Edge(1, 5, (0, 1, 1)), Edge(5, 5, (0, 1)),
         Edge(3, 4, (1, 2)), Edge(4, 3, (0, 1, 1))),
        (0, 0, 0, 0, 0, 0),
        (0, 2, 4, 3, 1),
        ((0, 1), (2,), (4,), (3,)),
    )
    # Several representatives exist when a connected port is read.
    check_instance(
        (2,) * 8,
        tuple(Edge(port, 7 - port, (0, 1)) for port in range(4)),
        (0,) * 8,
        tuple(range(8)),
        ((0, 7), (1, 6), (2, 5), (3, 4)),
    )
    # An acyclic sink determined by two free ports creates no interaction.
    # A separate loop contributes a scalar factor, even with no observed ports.
    sink_network = (
        (2, 3, 3, 4),
        (Edge(0, 2, (0, 2)), Edge(1, 2, (0, 1, 2)), Edge(3, 3, (0, 1, 2, 3))),
        (0, 0, 0, 1),
    )
    check_instance(*sink_network, (0, 1), ((0,), (1,)))
    check_instance(*sink_network, (), ())

    random = Random(5819)
    for _ in range(600):
        size = random.randrange(1, 7)
        domain_sizes = tuple(random.randrange(1, 4) for _ in range(size))
        floors = tuple(random.randrange(s) if random.randrange(3) == 0 else 0
                       for s in domain_sizes)
        ports = tuple(random.sample(range(size), random.randrange(size + 1)))
        edges = []
        for _ in range(random.randrange(3 * size + 1)):
            source, target = random.randrange(size), random.randrange(size)
            table = tuple(sorted(random.randrange(domain_sizes[target])
                                 for _ in range(domain_sizes[source])))
            edges.append(Edge(source, target, table))
        check_instance(domain_sizes, edges, floors, ports)
    print("Verified partition recovery and structural factors for 605 finite-chain networks.")


if __name__ == "__main__":
    main()
