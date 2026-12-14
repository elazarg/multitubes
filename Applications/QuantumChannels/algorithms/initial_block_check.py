"""Reserve a whole initial set of terminals in the orientation expansion."""

from functools import cache
from itertools import combinations, combinations_with_replacement, product

from pair_cover_check import instance, subsets
from squarefree import _bits, certificate
from squarefree_check import verify


def reserve(t, group, l, p, x, direct, adj, powers, values, result, quota=None):
    """Multiply the local operator by the exterior right-only row."""
    outside = l ^ t
    crossing = p & adj[t] & adj[outside]
    local_p = p & ~adj[outside]
    outer_p = p & ~adj[t]
    local_x = x & adj[t]
    degrees = dict(zip(_bits(x), [1]*x.bit_count() if powers is None else powers, strict=True))
    types = {j: sum(i for i in _bits(l) if adj[i] & j) for j in _bits(x)}
    types.update({v: k for k, v in direct.items()})

    @cache
    def project(side, selected, extras, exponents):
        bits = list(_bits(side | selected | extras))

        def restrict(j):
            return sum(1 << k for k, i in enumerate(_bits(side)) if i & types[j])

        local = [restrict(j) for j in _bits(selected)]
        extra = [restrict(j) for j in _bits(extras)]
        n = side.bit_count()
        data = instance(n, local, extra, exponents or None)
        masks = [sum(b for i, b in enumerate(bits) if a >> i & 1) for a in range(1 << len(bits))]
        if all(k == 1 for k in exponents) and side == t:
            cols = local + extra
            graph = tuple(sum(1 << (n+j) for j, v in enumerate(cols) if v >> i & 1)
                          for i in range(n)) + tuple(cols)
            verify(graph, certificate(graph))
        return [{a: v for a, v in zip(masks, row, strict=True) if v} for row in data[6:8]]

    @cache
    def exterior(side, m, exponents):
        # Subtract each nonempty maximal extension of the reserved set.
        designated = p & ~adj[l ^ side]
        weight = project(side, designated, x, exponents)[0].get(m, 0)
        for prefix in subsets(side & group if quota is None else side):
            if quota is not None and (((l ^ side) | prefix) & ~group).bit_count() > quota:
                continue
            if not prefix:
                continue
            rest = side ^ prefix
            boundary = designated & adj[prefix] & adj[rest]
            if m & boundary:
                continue
            internal = designated & ~adj[rest]
            for k in product(*(range(e+1) for e in exponents)):
                factor = project(prefix, internal, x, k)[0].get(m & internal, 0)
                if factor:
                    rem = tuple(e-i for e, i in zip(exponents, k, strict=True))
                    weight -= (4**boundary.bit_count() * factor
                               * exterior(rest, m & ~internal, rem))
        assert weight >= 0
        return weight

    for exponents in product(*(range(degrees[j]+1) for j in _bits(local_x))):
        taken = dict(zip(_bits(local_x), exponents, strict=True))
        local, plain = project(t, local_p, local_x, exponents)
        for row in subsets(outer_p | (x ^ local_x)):
            rest = tuple(degrees[j] - taken.get(j, 0) - int(bool(row & j)) for j in _bits(x))
            if any(e < 0 for e in rest):
                continue
            weight = exterior(outside, row & p, rest)
            if not weight:
                continue
            for table, sign in [(local, -1), (plain, 1)]:
                for mask, amount in table.items():
                    incident = adj[mask & t] & crossing
                    scale = weight * amount * 4**(crossing ^ incident).bit_count()
                    for o in subsets(incident):
                        k = scale * 3**(incident ^ o).bit_count()
                        if sign < 0:
                            values[mask | o | row] -= k
                        else:
                            for part in subsets(row):
                                result[mask | o | part] += k
    assert min(values) >= 0
    exterior.cache_clear()
    project.cache_clear()


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    from missing_pair_check import check

    cases = [(4, 3, (3, 5)), (5, 1, (3, 5, 24)), (6, 0, (3, 5, 24, 40)),
             (5, 1, (3, 5, 9)), (5, 1, (3, 6, 12)), (5, 1, (3, 6, 12, 9)),
             (6, 0, (3, 6, 12, 9, 48))]
    for n, cap, gaps in cases:
        types = [u for u in range(1 << n) if u.bit_count() >= 2]
        runs = [check(n, extra, gaps=gaps) for k in range(cap+1)
                for extra in combinations_with_replacement(types, k)]
        print(n, 'terminals,', gaps, len(runs), 'graphs,', sum(runs), 'coefficients', flush=True)
    runs = [check(4, extra, powers, (3, 5))
            for extra in [(7, 11), (15, 15), (3, 12), (14, 13)]
            for powers in product(range(4), repeat=2)]
    print(len(runs), 'power choices,', sum(runs), 'coefficients', flush=True)
