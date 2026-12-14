"""Replay the product decompositions for a matching of missing pairs."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product

from pair_cover_check import instance, subsets, walsh
from squarefree import _bits


def check(n, extra, powers=None, gaps=(3,)):
    pairs = [i | j for i, j in combinations(_bits((1 << n)-1), 2) if (i | j) not in gaps]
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

    for gap, other in combinations(gaps, 2):
        # Write a,b and c,d for the two opposite pairs.
        a, b = _bits(gap)
        c, d = _bits(other)
        whole = gap | other
        ac, ad = direct[a | c], direct[a | d]
        bc, bd = direct[b | c], direct[b | d]
        cycle = ac | ad | bc | bd
        paths = {i: direct[i] for i in (a | c, a | d, b | c, b | d)}
        paths.update({gap: ac | bc, other: ac | ad, whole: ac | bd})
        both = {v: adj[v] & x & ~adj[whole ^ v] for v in paths}
        # Require each terminal of v to occur.
        for v in paths:
            for i in _bits(v):
                both[v] &= adj[i]
        even = sum(both.values())
        odd = adj[whole] ^ even ^ cycle
        assert all(not (odd & adj[i] & adj[j]) for i, j in combinations(_bits(whole), 2))

        def project(u):
            for v, h in paths.items():
                if (both[v] & u).bit_count() % 2:
                    u ^= h
            return u

        anchors = [(0, gap | c), (ac | bc, gap | c), (ac | ad, other | a), (ac | bd, a | c)]
        for m in subsets(r ^ adj[whole]):
            for o in subsets(odd):
                base = whole | m | o
                g = Counter()
                for u in subsets(even):
                    amount = values[base | u]
                    assert all(values[base | u | w] == amount for w in subsets(cycle))
                    g[project(u)] = amount
                for e in _bits(cycle):
                    emit(m, g, (whole | o | e, 1), (cycle, 1))
                for w, left in anchors:
                    z = whole | o | w
                    emit(m, g, (z ^ cycle, 1), (cycle, -1))
                    fixed = []
                    for v in (left, whole ^ left):
                        h = v | (o & adj[v]) | (w & adj[v])
                        inner = even & ~adj[whole ^ v]
                        cap = Counter()
                        for t, amount in g.items():
                            cap[project(t & inner)] += 2*amount
                        if v.bit_count() == 1:
                            assert set(cap) == {0}
                            singleton[v, m, h ^ v] -= cap[0]
                            residual[m] -= cap[0]
                        else:
                            paid[m | h].update(cap)
                        fixed.append((h, inner, cap))
                    (f, u, cap1), (h, v, cap2) = fixed
                    joint, twice = Counter(), Counter()
                    for t, amount in g.items():
                        joint[project(t & (u | v))] += 2*amount
                        twice[t] += 2*amount
                    emit(m, joint, (f, 1), (h, 1))
                    diff = joint.copy()
                    diff.subtract(twice)
                    emit(m, diff, (z, -1))
                    for index, _, cap in fixed:
                        gapcost = cap.copy()
                        gapcost.subtract(joint)
                        emit(m, gapcost, (index, 1))

    for omitted in gaps:
        first, last = _bits(omitted)
        # Special triples have two internal designated sites. Fold every projected
        # pair of extras into a product with these sites that misses the terminals.
        for k in _bits(l ^ omitted):
            a = k | omitted
            d = direct[k | first]
            e = direct[k | last]
            both = adj[first] & adj[last] & adj[k]
            shared = ((adj[first] & adj[last]) | (adj[omitted] & adj[k])) & x & ~both
            odd = adj[a] ^ shared ^ d ^ e
            for m in subsets(r ^ adj[a]):
                for o in subsets(odd):
                    base = a | m | o
                    g = Counter()
                    for u in subsets(shared):
                        amount = values[base | u]
                        assert all(values[base | u | v] == amount for v in (d, e, d | e))
                        c = u
                        for i, h in [(first, d), (last, e)]:
                            if (u & adj[i]).bit_count() % 2:
                                c |= h
                        g[c] = amount
                    s = sum(g.values())
                    for h in (a | o, a | o | d | e):
                        used = paid.pop(m | h, Counter())
                        bound = Counter({c: 2*v for c, v in g.items()})
                        bound.subtract({c: 9*v for c, v in used.items()})
                        assert min(walsh([bound[c] for c in sorted(subsets(shared | d | e))])) >= 0
                        left = g.copy()
                        left.subtract(used)
                        emit(m, left, (h, 1))
                    for i, j, h in [(first, last, d), (last, first, e)]:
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

    for a in pairs + list(gaps):
        i, j = _bits(a)
        shared = adj[i] & adj[j] & x
        odd = adj[i] ^ adj[j]
        for m in subsets(r ^ adj[a]):
            for o in subsets(odd):
                base = a | m | o
                f = {u: values[base | u] for u in subsets(shared)}
                s = sum(f.values())
                if a in gaps:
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
                    scale, limit = (3, 1) if len(gaps) == 1 else (18, 7)
                    bound = Counter({c: limit*v for c, v in t.items()})
                    bound.subtract({c: scale*v for c, v in used.items()})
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
        if not any(i & g for g in gaps):
            assert 9*amount >= values[i | m | o]
        add(amount, m, (i | o, 1))
        residual[m] -= amount
    for a in subsets(l):
        keep = a
        for gap in gaps:
            if (gap & a) == gap:
                keep ^= gap & -gap
        if keep.bit_count() < 3:
            continue
        first = list(_bits(keep))[:3]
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
    for n, cap in [(4, 3), (5, 1)]:
        types = [u for u in range(1 << n) if u.bit_count() >= 2 and (u & 15).bit_count() != 3]
        runs = [check(n, extra, gaps=(3, 12)) for k in range(cap+1)
                for extra in combinations_with_replacement(types, k)]
        print(n, 'terminals, two gaps,', len(runs), 'graphs,', sum(runs), 'coefficients', flush=True)
    runs = [check(4, extra, powers, (3, 12))
            for extra in [(3, 12), (5, 10), (3, 15), (15, 15)]
            for powers in product(range(5), repeat=2)]
    print(len(runs), 'power choices, two gaps,', sum(runs), 'coefficients', flush=True)
