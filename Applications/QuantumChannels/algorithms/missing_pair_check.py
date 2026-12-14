"""Replay the product decompositions after reserving initial sets of terminals."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product

from pair_cover_check import instance, subsets, walsh
from squarefree import _bits


def check(n, extra, powers=None, gaps=(3,), quota=None, clique=None):
    pairs = [i | j for i, j in combinations(_bits((1 << n)-1), 2) if (i | j) not in gaps]
    l, r, p, x, direct, adj, values, target, result, add = instance(n, pairs, extra, powers)
    if quota is not None:
        from initial_block_check import reserve
        universal = l
        for gap in gaps:
            universal &= ~gap
        if clique is None:
            clique = universal
        assert all(e & ~clique for e in gaps)
        exceptional = l ^ clique
        if quota >= 3:
            assert (clique & ~universal).bit_count() <= quota
            assert clique & universal and quota < clique.bit_count()
        else:
            assert not (clique & ~universal)
        for t in subsets(l):
            if t & exceptional and t.bit_count() >= 3 and (t & clique).bit_count() <= quota:
                reserve(t, exceptional, l, p, x, direct, adj, powers, values, result, quota)
        for t in subsets(l):
            if t & exceptional and t.bit_count() >= 3 and (t & clique).bit_count() <= quota:
                assert all(values[t | u] == 0 for u in subsets(r))
    else:
        groups = []
        unseen = l
        while unseen:
            group = unseen & -unseen
            while any(group & e and e & ~group for e in gaps):
                for e in gaps:
                    if e & group:
                        group |= e
            groups.append(group)
            unseen ^= group
            if group.bit_count() >= 3:
                from initial_block_check import reserve
                for t in subsets(group):
                    if t.bit_count() >= 3:
                        reserve(t, group, l, p, x, direct, adj, powers, values, result)
                for t in subsets(group):
                    if t.bit_count() >= 3:
                        assert all(values[t | u] == 0 for u in subsets(r))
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
        if quota is not None or any(gap & group and other & group for group in groups):
            continue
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
        boundary = {s: 0 for s in subsets(whole)}
        for s in boundary:
            for i in _bits(s):
                boundary[s] ^= adj[i]

        def split(term, selected, edges, leaves, nodes):
            """Recurse on even cuts, stripping edges that have become isolated."""
            for h in _bits(edges & ~adj[term]):
                leaves.append(h)
                nodes.append((term | selected | (edges ^ h), -(-1)**(term | (edges ^ h)).bit_count(),
                              h, 1))
                edges ^= h
            # At a split, isolated right leaves are separate. Non-isolated
            # edges have both endpoints in the same terminal part.
            assert not (edges & boundary[term]) and not (selected & ~boundary[term])
            if (term | edges).bit_count() % 2:
                leaves.append(term | selected | edges)
                return
            for a1 in subsets(term ^ (term & -term)):
                if not a1 or boundary[a1] & edges:
                    continue
                a2 = term ^ a1
                o1 = selected & boundary[a1]
                o2 = selected ^ o1
                for p1 in subsets(edges):
                    p2 = edges ^ p1
                    if any((adj[i] & group).bit_count() % 2
                           for side, group in ((a1, o2 | p2), (a2, o1 | p1))
                           for i in _bits(side)):
                        continue
                    sign = -(-1)**(a1 | p1).bit_count()
                    nodes.append((a1 | o1 | p1, sign, a2 | o2 | p2, sign))
                    split(a1, o1, p1, leaves, nodes)
                    split(a2, o2, p2, leaves, nodes)
                    return
            raise AssertionError('No even cut')

        def project(u):
            for v, h in paths.items():
                if (both[v] & u).bit_count() % 2:
                    u ^= h
            return u

        anchors = (0, ac | bc, ac | ad, ac | bd)
        for m in subsets(r ^ adj[whole]):
            for o in subsets(odd):
                base = whole | m | o
                f = Counter()
                for u in subsets(even):
                    amount = values[base | u]
                    assert all(values[base | u | w] == amount for w in subsets(cycle))
                    f[u] = amount
                for e in _bits(cycle):
                    emit(m, Counter({project(u): v for u, v in f.items()}),
                         (whole | o | e, 1), (cycle, 1))
                for w in anchors:
                    leaves, nodes = [], []
                    split(whole, o, w, leaves, nodes)
                    # A projected opposite pair goes through the third vertex
                    # of its terminal leaf, if there is one.
                    inner = {}
                    for h in leaves:
                        v = h & whole
                        assert v.bit_count() <= 3
                        if v.bit_count() == 3:
                            paths[gap if gap & v == gap else other] = cycle & ~adj[whole ^ v]
                        inner[h] = even & ~adj[whole ^ v]
                    kept = sum(inner.values())
                    g, twice, joint = Counter(), Counter(), Counter()
                    for u, amount in f.items():
                        g[project(u)] = amount
                        twice[project(u)] = 2*amount
                        joint[project(u & kept)] += 2*amount
                    z = whole | o | w
                    emit(m, g, (z ^ cycle, 1), (cycle, -1))
                    diff = joint.copy()
                    diff.subtract(twice)
                    emit(m, diff, (z, -1))
                    for left, sx, right, sy in nodes:
                        emit(m, joint, (left, sx), (right, sy))
                    for h in leaves:
                        cap = Counter()
                        for u, amount in f.items():
                            cap[project(u & inner[h])] += 2*amount
                        i = h & whole
                        if not i:
                            assert set(cap) == {0} and h.bit_count() == 1
                            residual[m | h] -= cap[0]
                        elif i.bit_count() == 1:
                            assert set(cap) == {0}
                            singleton[i, m, h ^ i] -= cap[0]
                            residual[m] -= cap[0]
                        else:
                            paid[m | h].update(cap)
                        gapcost = cap.copy()
                        gapcost.subtract(joint)
                        emit(m, gapcost, (h, 1))

    for omitted in gaps if quota is None else ():
        first, last = _bits(omitted)
        # Special triples have two internal designated sites. Fold every projected
        # pair of extras into a product with these sites that misses the terminals.
        for k in _bits(l ^ omitted):
            a = k | omitted
            if (k | first) in gaps or (k | last) in gaps:
                assert not any(values[a | u] for u in subsets(r))
                continue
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
                        bound = Counter({c: 8*v for c, v in g.items()})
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
                    scale, limit = (3, 1) if len(gaps) == 1 else (9, 5)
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
        if quota is not None:
            if a.bit_count() < 3 or (a & exceptional and (a & clique).bit_count() <= quota):
                continue
            choices = a & clique
            if quota >= 3 and choices.bit_count() > quota:
                last = choices & universal
                assert last
                choices ^= last & -last
            first = (list(_bits(choices)) + list(_bits(a & exceptional)))[:3]
        else:
            first = next((t for t in combinations(_bits(a), 3)
                          if all((i | j) in direct for i, j in combinations(t, 2))
                          and not any(sum(t) & ~group == 0 for group in groups)), None)
            if not first:
                continue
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
        types = [u for u in range(1 << n) if u.bit_count() >= 2]
        runs = [check(n, extra, gaps=(3, 12)) for k in range(cap+1)
                for extra in combinations_with_replacement(types, k)]
        print(n, 'terminals, two gaps,', len(runs), 'graphs,', sum(runs), 'coefficients', flush=True)
    runs = [check(4, extra, powers, (3, 12))
            for extra in [(3, 12), (5, 10), (3, 15), (15, 15), (7, 11), (7, 15), (7, 7)]
            for powers in product(range(5), repeat=2)]
    print(len(runs), 'power choices, two gaps,', sum(runs), 'coefficients', flush=True)
