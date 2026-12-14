"""Exact checks for a shared contact and for a hub over a cactus."""

from itertools import product

from squarefree import _subsets, _tables


def comparison(n):
    # B has n contact sites and two opposite sites.
    size = 1 << (n+2)
    subsets = [(0, *_subsets(m)) for m in range(size)]
    count = 0
    for edges in range(1 << (2*n)):
        adj = [0]*(n+2)
        for i, j in product(range(n), range(2)):
            if edges >> (2*i+j) & 1:
                adj[i] |= 1 << (n+j)
                adj[n+j] |= 1 << i
        _, h, inv = _tables(adj)
        ratios = [[sum((-1)**(t & a).bit_count()*h[t]*inv[m ^ t] for t in subsets[m])
                   for m in range(size)] for a in range(1 << n)]
        for a, d in product(range(1 << n), repeat=2):
            delta = a ^ d
            if not ((a.bit_count() == 2 and a & d)
                    or (delta.bit_count() == 2 and delta & d)):
                continue
            r, s, c = ratios[a], ratios[d], ratios[delta]
            for m in range(size):
                assert sum(r[t]*(2*s[m ^ t]-c[m ^ t]) for t in subsets[m]) >= 0
                count += 1
    return count


def cycles(g):
    # List simple cycles once, in the graph without hub 0.
    def visit(path):
        for j in g[path[-1]]:
            if j == path[0] and len(path) >= 3 and path[1] < path[-1]:
                yield path
            if j > path[0] and j not in path:
                yield from visit(path + (j,))

    for i in g:
        if i:
            yield from visit((i,))


def allowed(g, left):
    used = set()
    for path in cycles(g):
        if sum(i in left and len(g[i]) >= 3 for i in path) > 1:
            return False
        for i, j in zip(path, path[1:] + path[:1]):
            edge = (min(i, j), max(i, j))
            if edge in used:
                return False
            used.add(edge)
    return True


def step(g, left):
    for v, ends in g.items():
        if not v or len(ends) != 2:
            continue
        for a in ends - {0}:
            b, = ends - {a}
            # Merge into b, keeping the hub's label whenever it participates.
            keep = g.keys() - {a, b, v}
            shared = {i for i in keep if g[i] == ends}
            A, D = (g[a] & keep) - shared, (g[b] & keep) - shared
            if not (min(len(A), len(D)) <= 1 or len(A ^ D) <= 2
                    or (min(len(A), len(D)) == 2 and A & D)):
                continue
            deletion = {i: g[i] - {v} for i in g if i != v}
            fusion = {i: (g[i] & keep) | ({b} if i in A ^ D else set()) for i in keep}
            fusion[b] = A ^ D
            if allowed(fusion, left):
                assert allowed(deletion, left)
                return True
    return False


def test_graphs():
    # Generate all bipartite graphs on these fixed colour classes,
    # discarding degrees below two before testing the hub hypothesis.
    for n, m in [(4, 4), (5, 4), (4, 5)]:
        left = set(range(n))
        rows = [{n+j for j in range(m) if mask >> j & 1}
                for mask in range(1 << m) if mask.bit_count() >= 2]
        count = 0
        for contacts in product(rows, repeat=n):
            g = dict(enumerate(contacts))
            for j in range(n, n+m):
                g[j] = {i for i in left if j in g[i]}
                if len(g[j]) < 2:
                    break
            else:
                if allowed(g, left):
                    assert step(g, left), g
                    count += 1
        print(n, m, 'sites per colour,', count, 'reductions', flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Enable assertions.")
    print(comparison(3)+comparison(4), 'scalar comparisons', flush=True)
    test_graphs()
