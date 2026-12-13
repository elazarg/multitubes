"""Replay the scaling constructions using the original max-network equations."""
from two_port_scaling import family_network, min_scale, scaled_data
from boundary_network import Edge, Network
from two_port_completion import _Witness
from two_port_completion_check import exclusive_signature, replay
from two_port_pinned import realize_pinned


def build(cells):
    """Instantiate MN1 with the sibling's pinned synthesizer and slack chains."""
    t, first, second, length, dr, ds = scaled_data(cells)
    graph = _Witness()
    for port, block in enumerate((first, second)):
        a, b, c, d = block
        if a and d:
            net = realize_pinned(block)
            assert net is not None and not any(net.floors)
            x = len(graph.sizes)
            y = x+1
            graph.sizes.extend(net.sizes)
            graph.edges.extend(Edge(e.source+x, e.target+x, e.table) for e in net.edges)
            missing = graph.chain(length)
            added = graph.chain(length)
            graph.force(x, missing)
            graph.force(port, missing)
            graph.force(added, y)
            graph.force(added, 1-port)
        else:
            assert not b
            center = graph.chain(sum(block)-1)
            if a:
                missing = graph.chain(length)
                graph.force(port, missing)
                graph.edges.append(Edge(center, missing, (0,)*a+(length,)*c))
            if d:
                added = graph.chain(length)
                graph.force(added, 1-port)
                graph.edges.append(Edge(added, center, (0,)+(c,)*length))
    return t, graph.finish(dr, ds)


def tests():
    examples = (
        (1, 1, 0, 2, 2, 1, 1, 2, 1),
        (1, 1, 1, 1, 1, 1, 0, 1, 1),
        (1, 0, 0, 1, 2, 1, 0, 0, 1),
        (1, 1, 0, 0, 2, 0, 0, 1, 1),
        (0, 0, 0, 0, 2, 0, 0, 0, 0),
    )
    for cells in examples:
        t, net = build(cells)
        assert replay(net) == exclusive_signature(tuple(t*x for x in cells))
    print("MN1: pinned synthesis and Bellman replay for", len(examples), "scaled tables")
    count = 0
    for m in (2, 3, 4, 6, 8, 9, 12):
        for j in range(m+1):
            t = min_scale(m, j)
            tops, edges = family_network(m, 1, 1, j, t)
            graph = Network(tuple(x+1 for x in tops), (0,)*len(tops),
                            tuple(Edge(*edge) for edge in edges))
            cells = (1, 1, 0, m, m, 1, j, m, 1)
            assert replay(graph) == exclusive_signature(tuple(t*x for x in cells))
            count += 1
    print("MN3: all nine request counts at", count, "minimum multipliers")


if __name__ == "__main__":
    tests()
