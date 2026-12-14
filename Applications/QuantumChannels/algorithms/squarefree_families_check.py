"""Verify the prescribed squarefree expansions on cycles, parallel paths and bicliques."""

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


def check(adj, left, ring, paths=(), *, reserve=False):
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
        if paths:
            factors = []
            for component, _ in components(mask):
                complete = [x for x in paths if x & component == x]
                if not complete or len(complete) % 2:
                    factors.append((component, 1))
                    continue
                core = 0
                for x in complete:
                    core |= x
                for side in (left, full ^ left):
                    part = core & side
                    # Attach only the hanging trees that meet this side.
                    for tree, _ in components(component & ~core):
                        if any(adj[i] & part for i in range(n) if tree >> i & 1):
                            part |= tree
                    factors.append((part, -h[part]))
            return product_column(factors)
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
    if reserve:
        for mask in range(1, full+1):
            terms.append((1, {0: 1, mask: -h[mask]}))
            residual[0] -= 1
            residual[mask] += h[mask]
        if ring and (n//2) % 2:
            for side in (left, full ^ left):
                first = side & -side
                repair = product_column((i, -1 if i == first else 1)
                                        for i in (1 << j for j in range(n)) if i & side)
                terms.append((2, repair))
                for mask, sign in repair.items():
                    residual[mask] -= 2*sign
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


def parallel(lengths):
    adj = [0, 0]
    left = 1 | (2 if lengths[0] % 2 == 0 else 0)
    paths = []
    for length in lengths:
        path = 3
        a = 0
        for j in range(1, length + 1):
            b = 1 if j == length else len(adj)
            if b != 1:
                adj.append(0)
                path |= 1 << b
                if j % 2 == 0:
                    left |= 1 << b
            adj[a] |= 1 << b
            adj[b] |= 1 << a
            a = b
        paths.append(path)
    check(tuple(adj), left, False, paths)


def families(budget, start):
    for length in range(start, budget + 2, 2):
        yield (length,)
        for rest in families(budget - length + 1, max(start, length, 2 + length % 2)):
            yield (length, *rest)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for n in range(4, 13, 2):
        adj = tuple((1 << ((i - 1) % n)) | (1 << ((i + 1) % n)) for i in range(n))
        for reserve in (False, True):
            check(adj, sum(1 << i for i in range(0, n, 2)), True, reserve=reserve)
    count = 0
    for n in range(2, 13):
        for a in range(1, n // 2 + 1):
            left = (1 << a) - 1
            for reserve in (False, True):
                check((((1 << n) - 1) ^ left,) * a + (left,) * (n - a),
                      left, False, reserve=reserve)
            count += 1
    print(f"Verified prescribed columns with and without reserves on 5 even cycles and {count} complete bipartite graphs.")
    count = 0
    for first in (1, 2):
        for lengths in families(10, first):
            if len(lengths) >= 3:
                parallel(lengths)
                count += 1
    print(f"Verified prescribed columns on {count} parallel-path families through order 12.")
