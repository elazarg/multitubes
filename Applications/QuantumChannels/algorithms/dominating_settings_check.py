"""Exact covering counts on forests and forced path patterns at common coherence."""

from fractions import Fraction as Q
from itertools import combinations


def forests():
    count = words = incompatible = 0
    for n in range(1, 7):
        edges = list(combinations(range(n), 2))
        for mask in range(1 << len(edges)):
            if mask.bit_count() >= n:
                continue
            parts = list(range(n))
            adj = [0]*n
            for bit, (i, j) in enumerate(edges):
                if mask >> bit & 1:
                    u, v = parts[i], parts[j]
                    if u == v:
                        break
                    parts = [v if a == u else a for a in parts]
                    adj[i] |= 1 << j
                    adj[j] |= 1 << i
            else:
                count += 1
                whole = (1 << n)-1
                union, odd = [0], [0]
                for nbrs in adj:
                    union += [u | nbrs for u in union]
                    odd += [u ^ nbrs for u in odd]
                dom = []
                for s in range(whole+1):
                    f = s | (whole ^ (s | union[s]))
                    assert f | union[f] == whole
                    # On f the chosen setting has X bit one, Z bit odd[f].
                    assert not (s & ~f)
                    assert (odd[s] & f) == (s & odd[f])
                    words += 1
                    if s == f:
                        for t in dom:
                            assert (s & odd[t]) ^ (t & odd[s])
                            incompatible += 1
                        dom.append(s)
    return count, words, incompatible


def cyclic():
    count = verified = 0
    for n in range(3, 6):
        edges = list(combinations(range(n), 2))
        for bits in range(1 << len(edges)):
            e = [(1 << i) | (1 << j) for k, (i, j) in enumerate(edges) if bits >> k & 1]

            def chords(edges):
                parts = [1 << i for i in range(n)]
                for pair in edges:
                    touched = [c for c in parts if c & pair]
                    if len(touched) == 1:
                        yield pair
                    else:
                        parts = [c for c in parts if not c & pair]+[sum(touched)]

            extra = list(chords(e))
            if not extra:
                continue
            count += 1
            dom = {}
            for s in range(1 << n):
                u = s
                z = 0
                for pair in e:
                    if s & pair:
                        u |= pair
                        z ^= pair ^ (s & pair) if pair & s != pair else pair
                if u != (1 << n)-1:
                    continue
                key = tuple(max(a & s, a & -a) for a in extra)
                covers = any(chords(a for a in e if a & s))
                for t, (y, k, c) in dom.items():
                    if (s & y) == (t & z):
                        assert k != key and covers and c
                    verified += 1
                dom[s] = z, key, covers
    return count, verified


def bounds():
    q = Q(5437, 10000)
    assert q+q*q+q**3 > 1
    low = Q(5436, 10000)
    assert low+low*low+low**3 < 1
    assert 3**10 < 4**8
    a = Q(117, 1000)
    rate = 2*a/(1-a*a)
    alpha = a/(1+a)
    assert rate < Q(1, 4) and rate/alpha < 4
    roots = [Q(k, 1000) for k in (1086, 940, 814)]
    for j, y in enumerate(roots, 1):
        assert y**10 > rate**j/alpha
    assert sum(q**j*y for j, y in enumerate(roots, 1)) < 1

    # Use the largest admissible parameters and C = 1/4 for all lengths.
    # Every extra block multiplies the test by rate**j / alpha,
    # increasing with a for each possible j.
    counts = [{} for _ in range(129)]
    counts[0][1] = 1
    power = [rate**i/4 for i in range(138)]
    threshold = [alpha**i for i in range(130)]
    for length, by_ones in enumerate(counts):
        n = length+8
        assert 6*sum(by_ones.values())*Q(5436, 10000)**length >= 1
        for k, number in by_ones.items():
            assert power[n+1] <= threshold[k]
            for j in (1, 2, 3):
                if length+j < len(counts) and power[n+1+j] <= threshold[k+1]:
                    dest = counts[length+j]
                    dest[k+1] = dest.get(k+1, 0)+number
    return len(counts)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    f, w, p = forests()
    print(f, 'forests,', w, 'words,', p, 'incompatible pairs,', bounds(), 'path lengths')
    graphs, pairs = cyclic()
    print(graphs, 'cyclic graphs,', pairs, 'pairs of dominating sets')
