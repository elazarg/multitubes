"""Compare preparations and all requested slacks with independent series division."""

from functools import cache

from mixed_incidence import adjacent, both, parity
from parity_cost_check import data, expand, ratios
from replica_merge import passive
from squarefree import _bits
from vertex_join import Joins, project


def check(g, left, common, patterns=None, roots=None, projections=False, opposite=False):
    u = (1 << len(g))-1
    op = Joins(g, left, common)
    pair = ratios(g)
    stats = [0, 0, 0]
    for m in both(u) if patterns is None else patterns:
        if parity(m) < 0:
            continue
        odd, _, inv, _ = data(g, m)

        @cache
        def prep(x):
            p = op.build(u, m, x)
            got = expand(p, odd, m)
            for z in both(u):
                if not z & (odd[z] ^ m):
                    assert got[z] == inv[u ^ z], (g, m, z, got[z], inv[u ^ z])
            stats[0] += 1
            return p

        for x in _bits(u if roots is None else roots):
            same = left if left & x else u ^ left
            other = u ^ same
            terms = prep(0 if common else x)
            for d in both(same ^ x) if projections else (0,):
                pp = project(terms, d)
                cost = expand(project(pp-passive(pp, x), x), odd, m)
                masks = set(both(other))
                if not opposite:
                    masks.update(both(same ^ x ^ d))
                for t in sorted(masks):
                    slack = op.excess(u, m, x, t, d)
                    got = expand(slack, odd, m)
                    for z in both(u ^ x):
                        if z & (odd[z] ^ m):
                            continue
                        v = u ^ x ^ z
                        rhs = (0 if z & d else sum(pair(y, t, t ^ adjacent(g, x))*inv[v ^ y]
                                                   for y in both(v & ~d)))
                        assert got[z]+parity(t & z)*cost[z] == rhs, (
                            g, m, x, t, d, z, got[z], parity(t & z)*cost[z], rhs)
                    stats[1] += 1
                    stats[2] += len(slack)
    return stats


def cactus(*blocks):
    g = [0]
    left = 1
    for start, size in blocks:
        prev = start
        for _ in range(size-1):
            cur = len(g)
            g[prev] |= 1 << cur
            g.append(1 << prev)
            if not left >> prev & 1:
                left |= 1 << cur
            prev = cur
        g[start] |= 1 << prev
        g[prev] |= 1 << start
    return tuple(g), left


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    for k in (2, 4, 6):
        print(k, check(*cactus((0, k)), True, projections=True), flush=True)
    g, left = cactus((0, 4), (0, 4))
    print('Squares', check(g, left, True, opposite=True), flush=True)
    print('Projected', check(g, left, True, roots=left, projections=True), flush=True)
    print('Fixed', check(g, left, False), flush=True)

    masks = [0, 3, 15, 33]
    for blocks in [((0, 4), (0, 2), (1, 2)), ((0, 4), (0, 4), (2, 2))]:
        g, left = cactus(*blocks)
        print('Successive', check(g, left, False, masks), flush=True)
        if blocks[-1][0] == 2:
            print('Successive projected', check(g, left, True, masks, left, True), flush=True)
