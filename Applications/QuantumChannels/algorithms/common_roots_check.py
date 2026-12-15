"""Check the same preparation against every root by direct polynomial division."""

from common_roots import Common
from marked_joint import MarkedJoint
from mixed_incidence import adjacent, both, parity
from parity_cost import even
from parity_cost_check import expand, ratios
from replica_merge import passive
from squarefree import _bits, _subsets
from twin_filter_check import data


def check(g, left, masks=None, transfer=False):
    u = (1 << len(g))-1
    op = Common(left)
    pair = ratios(g)
    merged = MarkedJoint(left)
    count = cols = preps = 0
    for m in both(u) if masks is None else masks:
        if parity(m) < 0:
            continue
        odd, _, inv, _ = data(g, m)
        terms = op.prepare(g, u, m)
        got = expand(terms, odd, m)
        for z in both(u):
            if not z & (odd[z] ^ m):
                assert got[z] == inv[u ^ z], (g, m, z, got[z], inv[u ^ z])
        preps += 1
        if transfer:
            for r in _subsets(left):
                if r.bit_count() < 2:
                    continue
                active = {p: w for p, w in terms.items() if any(parity(abs(z) & r) < 0 for z in p)}
                charge = expand(even(active, r), odd, m)
                for j in both(u ^ left):
                    diff = op.parity_slack(g, u, m, r, j, merged)
                    values = expand(diff, odd, m)
                    for z in both(u):
                        if z & (odd[z] ^ m):
                            continue
                        rhs = sum((pair(y, j ^ r, j ^ r)-pair(y, j, j))*inv[u ^ z ^ y]
                                  for y in both(u ^ z))/2
                        assert values[z]+parity(j & z)*charge[z] == rhs, (g, m, r, j, z)
                    count += 1
                    cols += len(diff)
            continue
        for f in _bits(u):
            charge = expand(even(terms-passive(terms, f), f), odd, m)
            n = adjacent(g, f)
            for j in both(u ^ left if f & left else left):
                slack = op.slack(g, u, m, f, j)
                diff = expand(slack, odd, m)
                for z in both(u ^ f):
                    if z & (odd[z] ^ m):
                        continue
                    v = u ^ z ^ f
                    rhs = sum(pair(y, j, j ^ n)*inv[v ^ y] for y in both(v))
                    assert diff[z]+parity(j & z)*charge[z] == rhs, (
                        g, m, f, j, z, diff[z], charge[z], rhs)
                count += 1
                cols += len(slack)
    return preps, count, cols


def ring(n, tails=()):
    g = [(1 << ((i-1) % n)) | (1 << ((i+1) % n)) for i in range(n)]
    left = sum(1 << i for i in range(0, n, 2))
    for v in tails:
        i = 1 << len(g)
        g[v] |= i
        if not left & (1 << v):
            left |= i
        g.append(1 << v)
    return tuple(g), left


def joined():
    g, left = ring(4)
    h = tuple(n << 4 for n in g)
    return (g[0] | 16, *g[1:], h[0] | 1, *h[1:]), left | ((15 ^ left) << 4)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    for n, tails in [(4, ()), (4, (0,)), (4, (0, 1)), (4, (0, 4)), (6, ())]:
        print(n, tails, *check(*ring(n, tails)), flush=True)

    for g, left in (ring(8), joined()):
        print(g, *check(g, left, [0, 3, 5, 17, 51, 85, 165, 255]), flush=True)

    for n, tails in [(4, ()), (6, ()), (4, (1,))]:
        print('Transfer', n, tails, *check(*ring(n, tails), transfer=True), flush=True)
