"""Exact scale tests for two Boolean ports. No sibling repository required."""
from itertools import product, combinations
from math import gcd


def min_scale(m, j):
    """Smallest positive t with m dividing j*t*t, by trial division."""
    n = m // gcd(m, j)
    answer = 1
    p = 2
    while p*p <= n:
        while n % (p*p) == 0:
            n //= p*p
            answer *= p
        if n % p == 0:
            answer *= p
            n //= p
        p += 1
    return answer*n


def family_network(m, r, s, j, t):
    """Chain tops and edges (source, target, monotone table).

    First two vertices are the acyclic ports, all others identity-looped.
    """
    if min(m, r, s, t) < 1 or not 0 <= j <= m*r*s:
        raise ValueError("parameters outside the family")
    if j*t*t % m:
        return None
    n = m // gcd(m, j)
    u = gcd(n, t)
    v = n // u
    assert t % u == t % v == 0
    p, q, a, b, c, f, g, h, k = range(9)
    tops = (1, 1, u-1, v-1, t*m//n-1, t//u, r*u, s*v, t//v)
    edges = [(i, i, tuple(range(tops[i]+1))) for i in range(2, 9)]
    for x, y in ((p, f), (q, g), (h, p), (k, q), (a, g), (h, b),
                 (b, f), (c, f), (k, a), (k, c), (k, f)):
        edges.append((x, y, (0,)+(tops[y],)*tops[x]))
    # With i>0 additions allow a nonincreasing number of omissions.
    cells = j*n//m
    threshold = [0]
    for i in range(tops[h]):
        permitted = min(tops[g], max(0, cells-i*tops[g]))
        threshold.append(tops[g]-permitted)
    edges.append((h, g, tuple(threshold)))
    return tops, edges


def replay(net):
    """Solve the equations at each port request and recover status counts."""
    tops, edges = net
    for x, y, table in edges:
        assert len(table) == tops[x]+1 and list(table) == sorted(table)
        assert 0 <= table[0] <= table[-1] <= tops[y]
    # Identity loops reduce hidden equations to inequalities.
    hidden = [(x, y, table) for x, y, table in edges if x >= 2 and y >= 2 and x != y]
    boundary = [(x, y, table) for x, y, table in edges if x < 2 or y < 2]
    tally = [[0]*3 for _ in range(3)]
    for fields in product(*(range(d+1) for d in tops[2:])):
        state = (0, 0)+fields
        if any(table[state[x]] > state[y] for x, y, table in hidden):
            continue
        for z in product((0, 1), repeat=2):
            state = z+fields
            out = list((0, 0)+fields)
            for x, y, table in boundary:
                out[y] = max(out[y], table[state[x]])
            if tuple(out[2:]) != fields:
                continue
            # Solve under the pinned request z. Compute the status
            # separately according to the supply without that request.
            if any(out[i] > z[i] for i in (0, 1)):
                continue
            tally[z[0]+out[0]][z[1]+out[1]] += 1
    # Invert H = T K T^transpose.
    for col in range(3):
        tally[0][col] -= tally[1][col]
    for row in tally:
        row[0] -= row[1]
    return tuple(x for row in tally for x in row)


def check_equality():
    """All monotone events on upsets of naturally ordered four-point posets."""
    n = 4
    edges = tuple(combinations(range(n), 2))
    cases = 0
    for mask in range(1 << len(edges)):
        pairs = [(i, j) for e, (i, j) in enumerate(edges) if mask >> e & 1]
        # Ignore non-transitively-closed relations.
        if any((a, d) not in pairs for a, b in pairs for c, d in pairs if b == c):
            continue
        comp = [1 << i for i in range(n)]
        for i, j in pairs:
            group = comp[i] | comp[j]
            comp = [group if c & group else c for c in comp]
        states = [x for x in range(1 << n)
                  if all(not (x >> i & 1) or x >> j & 1 for i, j in pairs)]
        # Each increasing event is a union of principal events.
        events = {0}
        for x in states:
            upper = sum(1 << y for y in states if x & y == x)
            events |= {e | upper for e in events}
        support = {}
        for e in events:
            used = 0
            for x in states:
                for i in range(n):
                    y = x ^ (1 << i)
                    if y in states and (e >> x ^ e >> y) & 1:
                        used |= comp[i]
            support[e] = used
        for e, f in product(events, repeat=2):
            diff = (e & f).bit_count()*len(states)-e.bit_count()*f.bit_count()
            assert diff >= 0 and (diff > 0) == bool(support[e] & support[f])
            cases += 1
    print("MN2:", cases, "event pairs on four-point orders")


def tests():
    check_equality()
    checked = realizations = 0
    for m, r, s in product(range(2, 11), range(1, 3), range(1, 3)):
        for j in range(m*r*s+1):
            t0 = min_scale(m, j)
            for t in range(1, 2*m+1):
                net = family_network(m, r, s, j, t)
                assert (net is not None) == (t % t0 == 0)
                checked += 1
                if net is not None and (t == t0 or t == 2*t0) and t <= 5:
                    counts = (r, 1, 0, m*r, m, 1, j, m*s, s)
                    assert replay(net) == tuple(t*x for x in counts)
                    realizations += 1
    print("MN3:", checked, "scales,", realizations, "network replays")


if __name__ == "__main__":
    tests()
