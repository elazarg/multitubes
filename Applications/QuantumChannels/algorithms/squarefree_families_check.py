"""Verify the prescribed squarefree expansions on cycles and bicliques."""

from squarefree_check import verify


def masks(full):
    part = full
    while part:
        yield part
        part = (part - 1) & full


def product_column(factors):
    result = {0: 1}
    for mask, sign in factors:
        result.update({s ^ mask: c * sign for s, c in result.items()})
    return result


def check(adj, left, ring):
    n = len(adj)
    full = (1 << n) - 1

    def components(s):
        while s:
            c = s & -s
            while True:
                old = c
                for i, neighbors in enumerate(adj):
                    if c >> i & 1:
                        c |= s & neighbors
                if old == c:
                    break
            yield c, 1
            s ^= c

    def column(mask):
        a, b = mask & left, mask & ~left
        if ring:
            if mask != full:
                return product_column(components(mask))
            sign = -(-1)**(n // 2)
            return product_column([(a, sign), (b, sign)])
        if not a or not b:
            return product_column(components(mask))
        if a.bit_count() % 2 == b.bit_count() % 2 == 0:
            return product_column([(a, -1), (b, -1)])
        return {0: 1, mask: 1}

    h, reciprocal = [1], [1]
    for mask in range(1, full + 1):
        v = mask & -mask
        s = mask ^ v
        e = (adj[v.bit_length() - 1] & s).bit_count()
        h.append(h[s] * (-1)**(1 + e))
        reciprocal.append(-sum(h[t] * reciprocal[mask ^ t] for t in masks(mask)))
    residual = reciprocal[::-1]
    terms = []
    for mask in range(full, 0, -1):
        weight = residual[mask]
        assert weight >= 0
        group = column(mask)
        if weight:
            terms.append((weight, group))
        for s, c in group.items():
            residual[s] -= weight * c
    assert not any(residual)
    verify(adj, terms)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for n in range(4, 13, 2):
        adj = tuple((1 << ((i - 1) % n)) | (1 << ((i + 1) % n)) for i in range(n))
        check(adj, sum(1 << i for i in range(0, n, 2)), True)
    count = 0
    for n in range(2, 13):
        for a in range(1, n // 2 + 1):
            left = (1 << a) - 1
            check((((1 << n) - 1) ^ left,) * a + (left,) * (n - a), left, False)
            count += 1
    print(f"Verified prescribed columns on 5 even cycles and {count} complete bipartite graphs.")
