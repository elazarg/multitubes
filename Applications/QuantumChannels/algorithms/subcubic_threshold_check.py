"""Exact checks of the degree-three threshold reduction. Run with assertions enabled."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import prod


def ratio(x):
    return (1 + x) / (1 - x)


def test_bounds():
    for t in (Q(1, 32), Q(1, 10)):
        y = t
        for _ in range(10):
            assert 0 < y < 1 and (t > Q(1, 32) or y < Q(1, 8))
            previous, y = y, t * ratio(y)**2
        if t == Q(1, 10):
            assert 524 < previous * 1000 < 525 and 1029 < y * 1000 < 1030
        else:
            assert t * ratio(y) * ratio(Q(1, 6)) < Q(3, 5)
    # Upper bound on correction / baseline after removing the dependence on t.
    factor = 2 * Q(10, 7)**3 * (1 + Q(7, 6)**2) * 16 * Q(5, 7)**100
    assert 2 * 23 * Q(5, 3) * factor < 1  # b <= 2^b for b >= 1


def path(q, length):
    """Two-end matrix without the endpoint weights."""
    rows = [(1, 1), (1, -1)]
    for _ in range(length - 1):
        rows = [(a - q*b, a + q*b) for a, b in rows]
    return rows


def test_paths(q):
    samples = set()
    for length in range(1, 45):
        mat = path(q, length)
        a, b = mat[0]
        assert a > 0
        x = Q(b, a)
        assert x not in samples
        samples.add(x)
        u = (x - 1) / (ratio(q) - 1)
        assert mat[1][0] == b and mat[1][1] == a * (2*u - 1)
    z = Q(0)
    for j in range(1, 25):
        z = q * ratio(z)
        x, y = (a - q*b for a, b in path(q, j))
        assert y / x == ratio(z)


def layout(n, edges):
    types, groups, positions = [], [], {}
    for v in range(n):
        types.append("rep")
        groups.append(v)
        for e in edges:
            if v in e:
                positions[e, v] = len(types)
                types.extend(["inc", "aux"])
                groups.extend([v, v])
    links = [(positions[e, i], positions[e, j]) for e in edges for i, j in [e]]
    return types, groups, links


def test_physical_graph(types, links):
    """Build the full graph with binary cap, sampling path and all field paths."""
    graph = [set() for _ in types]

    def extend(v, length, end=None):
        for i in range(length):
            u = len(graph) if i + 1 < length or end is None else end
            if u == len(graph):
                graph.append(set())
            graph[u].add(v)
            graph[v].add(u)
            v = u
        return v

    for i, kind in enumerate(types):
        if kind == "aux":
            extend(i, 1)
        if i:
            mediator = extend(i - 1, 2)
            extend(mediator, 2, i)
            extend(mediator, 1)
    length = 200 * len(graph)
    for a, b in links:
        extend(a, length, b)
    assert len(graph[0]) == 1
    assert all(len(graph[u]) < 3 or len(graph[v]) < 3
               for u, row in enumerate(graph) for v in row)
    extend(0, 5)
    layer = [extend(0, 1)]
    for _ in range(10):
        layer = [extend(u, 1) for u in layer for _ in range(2)]
    color, stack = {0: 0}, [0]
    while stack:
        i = stack.pop()
        assert len(graph[i]) <= 3
        for j in graph[i]:
            if j not in color:
                color[j] = 1 - color[i]
                stack.append(j)
            assert color[j] != color[i]
    assert len(color) == len(graph)


def test_decoder(q, n, edges):
    types, groups, links = layout(n, edges)
    test_physical_graph(types, links)
    # Contract all chain bits at the formal target, independently of the input sum.
    got = [Q(0), Q(0)]
    for bits in product((0, 1), repeat=len(types)):
        factors = prod(1 + (-1)**(bits[i] + bits[i-1]) for i in range(1, len(types))
                       if groups[i] == groups[i-1])
        if not factors:
            continue
        factors *= prod(-1/q if types[i] == "aux" else -q
                        for i in range(1, len(bits)) if bits[i])
        got[bits[0]] += factors * (-1)**sum(bits[i]*bits[j] for i, j in links)
    want = [Q(0), Q(0)]
    for bits in product((0, 1), repeat=n):
        want[bits[0]] += (-q)**sum(bits[1:]) * (-1)**sum(bits[i]*bits[j] for i, j in edges)
    assert got == [x * 2**(len(types)-n) for x in want]


if __name__ == "__main__":
    test_bounds()
    q = Q(1, 256)
    test_paths(q)
    for n in (2, 3):
        edges = list(combinations(range(n), 2))
        for k in range(len(edges)+1):
            for subset in combinations(edges, k):
                test_decoder(q, n, subset)
    print("Verified cap, path interpolation, correction budget and 10 physical layouts and decoders.")
