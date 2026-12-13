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


def gate_block(f, k, i, m, length):
    """Counts of the two controlling bits in one independent center."""
    a, b, d = f*length-i, i, k*length-i
    c = m*length**2-a-b-d
    assert min(a, b, c, d) >= 0 and a*d >= b*c
    return a, b, c, d


def scaled_data(cells):
    """Projective feasibility for a positive free/free cell.

    Return the common scale, two gate blocks, their chain length and
    the two diagonal corrections. Zero marginals use the one-gate rule.
    """
    r, f, i, g, m, k, j, h, s = cells
    if m <= 0:
        raise ValueError("requires positive central count")
    if min(cells) < 0 or r*m < f*g or s*m < h*k or i*m > f*k or j*m > g*h:
        return None
    length = 1+max(f+k, g+h)
    t = m*length**4
    return (t, gate_block(f, k, i, m, length), gate_block(g, h, j, m, length),
            length, t*r-t*f*g//m, t*s-t*h*k//m)


def check_gates():
    cases = 0
    for f, g, h, k, m in product(range(4), range(4), range(4), range(4), range(1, 5)):
        for i, j in product(range(f*k//m+1), range(g*h//m+1)):
            r, s = f*g//m+1, h*k//m+1
            cells = (r, f, i, g, m, k, j, h, s)
            t, first, second, length, dr, ds = scaled_data(cells)
            total = [dr, 0, 0, 0, 0, 0, 0, 0, ds]
            for x, y in product(range(4), repeat=2):
                mult = first[x]*second[y]
                a, b = divmod(x, 2)
                c, d = divmod(y, 2)
                for row, col in product(range(3), repeat=2):
                    p = ((1-a)*length, 1, d*length)[row]
                    q = ((1-c)*length, 1, b*length)[col]
                    total[3*row+col] += mult*p*q
            assert total == [t*value for value in cells]
            cases += 1
    print("MN1:", cases, "independent gate calculations")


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
    check_gates()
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
