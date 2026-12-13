"""Compare path compression with direct Pauli expansions for all eleven terminal colourings."""

from functools import cache
from itertools import permutations

import numpy as np

from squarefree import _tables
from squarefree_check import verify
from squarefree_rank3 import CASES, Core, bits, rays, subsets


def check_coverage(links, colours):
    """Audit colour orbits and all the characters used in the inverse."""
    n = max(max(e) for e in links) + 1
    seen = set()
    for c in colours:
        assert c not in seen
        for p in permutations(range(n)):
            image = sorted(tuple(sorted((p[x], p[y]))) for x, y in links)
            if image == sorted(links):
                mask = sum(1 << p[i] for i in bits(c))
                seen.update([mask, mask ^ ((1 << n) - 1)])
        core = Core(links, c)
        for component in range(1, 1 << len(links)):
            if len(core.components(component)) != 1:
                continue
            _, sites = core.components(component)[0]
            h = (-1)**(component.bit_count() + sites.bit_count())
            xi = {(0, 0): 1, (0, sites): h}
            for f, u, multiplier in core.rule(component, sites):
                assert (f, u) in core.cuts(component, sites)
                xi[f, u] = -h * multiplier
            assert sum(xi.values()) == 0
            for (f, u), a in xi.items():
                for (g, v), b in xi.items():
                    assert xi[f ^ g, u ^ v] == a*b
                    # Polar form of h on the intersection. All interior degrees are even.
                    assert sum((u & v & core.ends[i]).bit_count()
                               for i in bits(component)) % 2 == 0
    assert seen == set(range(1 << n))



def subdivision(core, lengths):
    adj = [0] * core.all_sites.bit_length()
    paths = []
    colours = core.colour
    for (x, y), length in zip(core.links, lengths, strict=True):
        path = [x]
        for j in range(1, length):
            if (colours >> x ^ j) & 1:
                colours |= 1 << len(adj)
            path.append(len(adj))
            adj.append(0)
        path.append(y)
        for i, j in zip(path, path[1:]):
            assert (colours >> i ^ colours >> j) & 1 and not adj[i] >> j & 1
            adj[i] |= 1 << j
            adj[j] |= 1 << i
        paths.append(tuple(path))
    return tuple(adj), paths, colours


def direct(core, adj, paths):
    """Build the actual columns and eliminate in decreasing mask order."""
    _, h, b = _tables(adj)
    masks = [sum(1 << i for i in path) for path in paths]

    @cache
    def column(t):
        if not t:
            return {0: 1}
        c = t & -t
        while True:
            old = c
            for i in bits(c):
                c |= adj[i] & t
            if old == c:
                break
        if c != t:
            return {u | v: a*z for u, a in column(c).items() for v, z in column(t ^ c).items()}
        result = {0: 1, t: 1}
        links = sum(1 << i for i, mask in enumerate(masks) if mask & t == mask)
        if not links:
            return result
        (component,) = core.components(links)
        for crossed, kept, multiplier in core.rule(*component):
            # Extend from terminals by propagating the cut across actual edges.
            colours = {i: kept >> i & 1 for i in bits(t & core.all_sites)}
            for i, path in enumerate(paths):
                for order in (path, path[::-1]):
                    for x, y in zip(order, order[1:]):
                        if x in colours and t >> y & 1:
                            expected = colours[x] ^ (crossed >> i & 1)
                            assert colours.setdefault(y, expected) == expected
            assert len(colours) == t.bit_count()
            u = sum(a << i for i, a in colours.items())
            result[u] = -h[t] * h[u] * multiplier
        return result

    # Keep the very same columns for each induced operator, as needed for sampling.
    for support in range(len(b) - 1):
        residual = {s: b[support ^ s] for s in subsets(support)}
        for t, weight in residual.items():
            assert weight >= 0, (core.links, support, t, weight)
            if weight:
                for u, sign in column(t).items():
                    if t != u:
                        residual[u] -= sign * weight
    column.cache_clear()
    coefficients = b[::-1]
    terms = []
    for t in range(len(b) - 1, 0, -1):
        group = column(t)
        weight = coefficients[t]
        assert weight >= 0
        if weight:
            terms.append((weight, group))
        for u, sign in group.items():
            if u != t:
                coefficients[u] -= sign * weight
    assert coefficients[0] == 0
    verify(adj, terms)
    return coefficients


@cache
def signature(pattern, first_colour):
    """Compute path entries with a direct squarefree reciprocal on the unmarked interior."""
    n = len(pattern)
    end = 1 | 1 << (n - 1)
    marks = sum(a << i for i, a in enumerate(pattern))
    full = (1 << n) - 1
    interior = full & ~(marks | end)
    adj = tuple(((1 << i) << 1 | (1 << i) >> 1) & full for i in range(n))
    _, h, b = _tables(adj)

    def flip(r, u):
        return (-1)**sum((adj[i] & u).bit_count() for i in bits(r))

    def ratio(r, u):
        return sum(h[v] * flip(r, v) * b[u ^ v] for v in subsets(u))

    row = [0] * 9
    for k, present in enumerate((0, 0, 1, end - 1, end)):
        if marks & end & ~present:
            continue
        missing = end ^ present
        for chosen in subsets(interior):
            t = chosen | present | marks
            if t == full:
                continue
            if any(adj[i] & (t ^ marks) for i in bits(marks)):
                continue
            free = interior ^ chosen
            weight = h[t ^ marks] * (-1)**((present & ~marks).bit_count())
            if not missing:
                row[k] += weight * b[free]
                continue
            if k == 0:
                row[k] += weight * sum(ratio(1, u) * ratio(end - 1, v) * b[free ^ u ^ v]
                                       for u in subsets(free) for v in subsets(free ^ u))
            else:
                row[k] += weight * (-1)**(k == 1 and n == 2) * sum(
                    ratio(missing, u) * b[free ^ u] for u in subsets(free))
    colours = {first_colour ^ (i % 2) for i in bits(marks)}
    if marks == full:
        row[6] = 1
    elif len(colours) <= 1:
        index = 5 if not marks else 7 + colours.pop()
        row[index] = h[full ^ marks] * (-1)**((end & ~marks).bit_count())
    return row


def check(core, lengths):
    adj, paths, colours = subdivision(core, lengths)
    target = direct(core, adj, paths)
    c = core.colour
    for m in subsets(core.all_sites):
        rows = [rays(c >> x & 1, c >> y & 1, m >> x & 1, m >> y & 1, True)
                for x, y in core.links]
        form = core.form(m, rows)
        indices = np.nonzero(form)
        for interior in subsets((len(target) - 1) ^ core.all_sites):
            s = m | interior
            values = form[indices]
            for path, ids in zip(paths, indices):
                row = signature(tuple(s >> i & 1 for i in path), colours >> path[0] & 1)
                values *= np.array(row)[ids]
            assert values.sum() == target[s], (core.links, lengths, s, values.sum(), target[s])
    return len(target)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    count = size = 0
    for links, colours in CASES:
        check_coverage(links, colours)
        for c in colours:
            core = Core(links, c)
            minimum = [2 if (c >> x ^ c >> y) & 1 == 0 else 1 + 2*((x, y) in links[:i])
                       for i, (x, y) in enumerate(links)]
            for extra in range(-1, len(links)):
                lengths = [length + 2*(i == extra) for i, length in enumerate(minimum)]
                size += check(core, lengths)
                count += 1
    print(f"Matched {size:,} coordinates on {count} subdivisions.")
