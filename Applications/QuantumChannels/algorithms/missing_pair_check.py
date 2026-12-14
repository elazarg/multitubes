"""Replay the product decompositions when one dedicated pair is absent."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product

from pair_cover_check import instance, subsets, walsh
from squarefree import _bits


def check(n, extra, powers=None):
    pairs = [i | j for i, j in combinations(_bits((1 << n)-1), 2) if (i | j) != 3]
    l, r, p, x, direct, adj, values, target, result, add = instance(n, pairs, extra, powers)
    residual = Counter({m: values[m] for m in subsets(r)})
    singleton = {(i, m, o): values[i | m | o]
                 for i in _bits(l) for m in subsets(r ^ adj[i]) for o in subsets(adj[i])}
    paid = defaultdict(Counter)

    def emit(m, group, *factors):
        """Check a positive multiplier and expand its even strings in the right basis."""
        support = 0
        for c in group:
            assert not (c & ~r)
            support |= c
        assert min(walsh([group[c] for c in sorted(subsets(support))])) >= 0
        for c, amount in group.items():
            if c:
                add(amount, m, *factors, (c, 1))
                add(-amount, m, *factors)
            else:
                add(amount, m, *factors)

    # Special triples have two internal designated sites. Fold every projected
    # pair of extras into a product with these sites that misses the terminals.
    for k in _bits(l ^ 3):
        a = k | 3
        d = direct[k | 1]
        e = direct[k | 2]
        both = adj[1] & adj[2] & adj[k]
        shared = ((adj[1] & adj[2]) | (adj[3] & adj[k])) & x & ~both
        odd = adj[a] ^ shared ^ d ^ e
        for m in subsets(r ^ adj[a]):
            for o in subsets(odd):
                base = a | m | o
                g = Counter()
                for u in subsets(shared):
                    amount = values[base | u]
                    assert all(values[base | u | v] == amount for v in (d, e, d | e))
                    c = u
                    for i, h in [(1, d), (2, e)]:
                        if (u & adj[i]).bit_count() % 2:
                            c |= h
                    g[c] = amount
                s = sum(g.values())
                emit(m, g, (a | o, 1))
                emit(m, g, (a | o | d | e, 1))
                for i, j, h in [(1, 2, d), (2, 1, e)]:
                    oj = o & adj[j]
                    oi = o & adj[i] & ~both
                    ok = o & adj[k] & ~both
                    y = j | oj
                    z = i | k | oi | ok
                    singleton[j, m, oj] -= s
                    if (o & both).bit_count() % 2 == 0:
                        # Marginalize over extras meeting the opposite end.
                        cap = Counter()
                        for c, amount in g.items():
                            u = c & shared & ~adj[j]
                            cap[u | (h if u.bit_count() % 2 else 0)] += amount
                        gap = cap.copy()
                        gap.subtract(g)
                        emit(m, gap, (a | o | h, -1))
                        emit(m, cap, (z | h, 1), (y, 1))
                        rest = Counter({0: s})
                        rest.subtract(cap)
                        emit(m, rest, (y, 1))
                        paid[z | h | m].update(cap)
                        residual[m] -= s
                    else:
                        gap = Counter({0: s})
                        gap.subtract(g)
                        emit(m, gap, (a | o | h, -1))
                        add(s, m, (z, -1), (y | h, -1))
                        add(s, m, (i | oi, 1), (k | ok, 1))
                        add(s, m | h, (y, 1))
                        singleton[i, m, oi] -= s
                        singleton[k, m, ok] -= s
                        residual[m] -= 3*s
                        residual[m | h] -= s

    for a in pairs + [3]:
        i, j = _bits(a)
        shared = adj[i] & adj[j] & x
        odd = adj[i] ^ adj[j]
        for m in subsets(r ^ adj[a]):
            for o in subsets(odd):
                base = a | m | o
                f = {u: values[base | u] for u in subsets(shared)}
                s = sum(f.values())
                if a == 3:
                    # Even and odd parts on shared sites. In the common basis
                    # their extreme diagonal values are the two opposite words.
                    even = Counter({u: v for u, v in f.items() if u.bit_count() % 2 == 0})
                    cost = sum(even.values())
                    q = 2*cost-s
                    assert q >= 0
                    gap = Counter({0: cost})
                    gap.subtract(even)
                    emit(m, gap, (a | o, -1))
                    if shared:
                        pivot = shared & -shared
                        for sign in (1, -1):
                            g = even.copy()
                            g[0] -= q
                            for u, v in f.items():
                                if u.bit_count() % 2:
                                    g[u ^ pivot] += sign*v
                            emit(m, Counter({c: Fraction(v, 2) for c, v in g.items()}),
                                 (a | o | pivot, sign))
                    residual[m] -= s
                else:
                    cost = s
                    h = direct[a]
                    assert all(values[base | h | u] == v for u, v in f.items())
                    t = Counter({u | (h if u.bit_count() % 2 else 0): v for u, v in f.items()})
                    gap = Counter({0: s})
                    gap.subtract(t)
                    emit(m, gap, (a | o, -1))
                    used = paid.pop(base | h, Counter())
                    bound = t.copy()
                    bound.subtract({c: 3*v for c, v in used.items()})
                    assert min(walsh([bound[c] for c in sorted(subsets(shared | h))])) >= 0
                    t.subtract(used)
                    emit(m, t, (a | o | h, 1))
                    residual[m] -= 2*s
                add(cost, m, (i | (o & adj[i]), 1), (j | (o & adj[j]), 1))
                for b in (i, j):
                    singleton[b, m, o & adj[b]] -= cost
    assert not paid
    for (i, m, o), amount in singleton.items():
        assert amount >= 0
        if i > 2:
            assert 9*amount >= values[i | m | o]
        add(amount, m, (i | o, 1))
        residual[m] -= amount
    for a in subsets(l):
        if (a & ~2).bit_count() < 3 and (a & ~1).bit_count() < 3:
            continue
        first = list(_bits(a ^ (2 if a & 3 == 3 else 0)))[:3]
        triangle = sum(direct[i | j] for i, j in combinations(first, 2))
        pivot = triangle & -triangle
        for m in subsets(r ^ adj[a]):
            for u in subsets(adj[a] ^ pivot):
                weight = values[a | m | u]
                assert weight == values[a | m | (u ^ triangle)]
                add(weight, m, (a | u, 1), (triangle, 1))
                for e in _bits(triangle):
                    residual[m | e] -= weight
                    add(weight, m | e)
                add(-weight, m, (triangle, 1))
    assert min(residual.values()) >= 0
    for m, amount in residual.items():
        add(amount, m)
    assert result == target
    return len(values)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    for n, cap in [(3, 4), (4, 3), (5, 0)]:
        types = [u for u in range(1 << n) if u.bit_count() >= 2]
        runs = [check(n, extra) for k in range(cap+1)
                for extra in combinations_with_replacement(types, k)]
        print(n, 'terminals,', len(runs), 'graphs,', sum(runs), 'coefficients', flush=True)
    runs = [check(3, extra, powers)
            for extra in [(3, 7), (7, 7), (3, 5), (5, 7)]
            for powers in product(range(5), repeat=2)]
    print(len(runs), 'power choices,', sum(runs), 'coefficients', flush=True)
