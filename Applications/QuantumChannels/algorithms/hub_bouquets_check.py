"""Check hub columns against the signed series in all one-hub blocks through order ten."""

from collections import Counter
from functools import cache
from itertools import combinations

from reconnecting_paths_check import components, restricted, series, zero_pattern
from squarefree import _bits, _subsets, _tables
from squarefree_check import blocks


def column(graph, hub, s):
    """Expand joined cycle columns directly as polynomials in the stabilizers."""
    p = 1 << hub

    def multiply(v, w):
        return {x | y: a * b for x, a in v.items() for y, b in w.items()}

    out = {0: 1}
    for part in components(graph, s):
        if part & p:
            constant, selected = {0: 1}, {p: 1}
            for path in components(graph, part ^ p):
                e = {bit: 1 for bit in _bits(path)}
                e[0] = path.bit_count()
                constant = multiply(constant, e)
                selected = multiply(selected, {0: 1, path: 1})
            factor = constant | selected
        elif part.bit_count() == 1:
            factor = {0: 1, part: 1}
        else:
            factor = {bit: 1 for bit in _bits(part)}
            factor.update({0: part.bit_count() - 1, part: 1})
        out = multiply(out, factor)
    return out


def check(graph):
    """Evaluate the endpoint rule, then expand the resulting columns."""
    hub = max(range(len(graph)), key=lambda i: graph[i].bit_count())
    p = 1 << hub
    full = (1 << len(graph)) - 1
    assert sum(x.bit_count() > 3 for x in graph) == 1
    poly, c, _ = zero_pattern(graph)
    total = Counter()
    for s in poly:
        if not poly[s]:
            continue
        single = sum(part for part in components(graph, s) if part.bit_count() == 1)
        u = full & ~s & ~p
        tags = [t if t.bit_count() <= 1 and not t & ~(single | p) else -1
                for row in graph for t in [row & s]]
        small = restricted(graph, u, tags)
        weight = sum(v*c[full ^ s ^ t] for t, v in small.items())
        if not s & p and not graph[hub] & s & ~single:
            w = sum(1 << i for i, tag in enumerate(tags) if u >> i & 1 and tag >= 0)
            contacts = w & graph[hub]
            labels = sum(1 << i for i, tag in enumerate(tags) if w >> i & 1 and tag)
            mixed = contacts ^ labels

            @cache
            def valid(part):
                ends = part & mixed
                if not ends:
                    return all((row & part).bit_count() % 2 == 0
                               for i, row in enumerate(graph) if part >> i & 1)
                if ends.bit_count() != 2 or any(
                        (row & part).bit_count() != 2 - (ends >> i & 1)
                        for i, row in enumerate(graph) if part >> i & 1):
                    return False
                if ends & contacts:
                    return True
                return len({tags[b.bit_length()-1] for b in _bits(ends)}) == 1

            for t in (0, *_subsets(w)):
                if not all(valid(part) for part in components(graph, t)):
                    continue
                parity = graph[hub] & s
                for bit in _bits(t & labels):
                    parity ^= tags[bit.bit_length()-1]
                if not parity:
                    sign = (-1) ** sum(1 for part in components(graph, t)
                                       if part & mixed or part.bit_count() == 1)
                    weight -= (-1) ** (graph[hub] & s).bit_count() * sign * c[u ^ t]
            valid.cache_clear()
        assert weight >= 0, (graph, s, weight)
        for t, v in column(graph, hub, s).items():
            total[t] += weight*v
    assert all(total[t] == (c[full ^ t] if poly[t] else 0) for t in poly)
    return sum(bool(v) for v in poly.values())


def routes(graph, part, start, end):
    """All simple paths between two fixed ends, returned by their vertex masks."""
    if start == end:
        yield end
        return
    for v in _bits(graph[start.bit_length()-1] & part):
        for t in routes(graph, part ^ start, v, end):
            yield start | t


def check_marks(graph, left, right):
    """Group the replica by its marked component and invert each group separately."""
    odd, signs, _ = _tables(graph)
    full = len(odd) - 1
    marks = left | right
    allowed = {s: signs[s] if not s & (odd[s] ^ marks) else 0 for s in range(full + 1)}
    inv, _ = series(allowed)
    groups = {}
    theta = set()
    for s in range(full + 1):
        if not s & left or not allowed[s]:
            continue
        part = next(t for t in components(graph, s) if t & left)
        paths = list(routes(graph, part, left, right))
        assert len(paths) in (1, 3)
        if len(paths) == 3:
            assert signs[part] == -1 and paths[0] | paths[1] | paths[2] == part
            theta.add(part)
            core = part
        else:
            core, = paths
        groups.setdefault(core, []).append(s)

    @cache
    def square(s):
        return sum(inv[t]*inv[s ^ t] for t in (0, *_subsets(s)))

    total = Counter()
    for core, inputs in groups.items():
        row = Counter()
        for s in inputs:
            row[s] += inv[full ^ s]
            for t in (0, *_subsets(full ^ s)):
                if allowed[t]:
                    row[t] -= signs[s]*square(full ^ s ^ t)
        total.update(row)
        # Contract the core for the joined column. Keep the full masks for inversion.
        anchor = core & -core
        adj = list(graph)
        adj[anchor.bit_length()-1] = 0
        for i, neighbors in enumerate(graph):
            if not core >> i & 1 and neighbors & core:
                adj[i] |= anchor
                adj[anchor.bit_length()-1] |= 1 << i
        for s in sorted(row, reverse=True):
            weight = row[s]
            assert weight >= 0, (graph, marks, core, s, weight)
            if weight:
                small = (s & ~core) | (anchor if s & core else 0)
                for t, v in column(adj, anchor.bit_length()-1, small).items():
                    row[t | core if t & anchor else t] -= weight*v
        assert not any(row.values())
    assert all(total[t] == (inv[full ^ t] if allowed[t] else 0) for t in allowed)
    return len(groups) - len(theta), len(theta)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for n in range(5, 11):
        rows, pairs = [], []
        for graph in blocks(n):
            high = sum(x.bit_count() > 3 for x in graph)
            if high == 1:
                rows.append(check(graph))
            if not high:
                cubic = [1 << i for i, x in enumerate(graph) if x.bit_count() == 3]
                pairs.extend(check_marks(graph, i, j) for i, j in combinations(cubic, 2))
        print(n, "hubs", len(rows), sum(rows),
              "pairs", len(pairs), *map(sum, zip(*pairs)), flush=True)
