"""Check every extension of the binary dot product graph D3 by two vertices."""

import sys
from subprocess import run

from squarefree_cut_check import dot_graph
from squarefree_nauty_check import executable, graph6


def extensions():
    """Add two arbitrary sites on one side or one on each side."""
    core = dot_graph(14)+(0, 0)
    for s in range(128):
        for t in range(s+1):
            for mask in [t << 7, t, t | (1 << 14)]:
                graph = list(core)
                for i, neighbours in [(14, s << 7), (15, mask)]:
                    graph[i] = neighbours
                    for j in range(i):
                        if neighbours >> j & 1:
                            graph[j] |= 1 << i
                yield tuple(graph)


def deletions(graph):
    for i in range(len(graph)):
        low = (1 << i)-1
        yield tuple((v & low) | ((v >> (i+1)) << i) for v in graph[:i]+graph[i+1:])


def representatives(graphs):
    """Use canonical labels as keys while retaining the original adjacency lists."""
    graphs = list(graphs)
    data = b"".join(map(graph6, graphs))
    out = run([executable("labelg"), "-qg"], input=data, capture_output=True, check=True)
    labels = out.stdout.splitlines()
    assert len(labels) == len(graphs)
    return list(dict(zip(labels, graphs)).values())


def layers():
    layer = representatives(extensions())
    for n in (16, 15, 14):
        assert all(len(g) == n for g in layer)
        dense = [g for g in layer if all(x.bit_count() >= 2 for x in g)]
        print(n, len(layer), "classes,", len(dense), "of minimum degree two or more", flush=True)
        yield b"".join(map(graph6, dense))
        if n > 14:
            layer = representatives(child for graph in layer for child in deletions(graph))


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit("Run with assertions and the path to the squarefree block verifier.")
    for data in layers():
        run([sys.argv[1]], input=data, check=True)
