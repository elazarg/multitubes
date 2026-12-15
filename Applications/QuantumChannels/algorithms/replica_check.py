"""Check the parity refinement of the squarefree tables by integer arithmetic."""

from functools import cache
from math import prod

from squarefree import _basis, _subsets, _tables
from squarefree_check import blocks


def refined_tables(graph, odd, sign):
    """Expand 1/H_d for all restrictions at once, indexed by d inside each."""
    full = (1 << len(graph)) - 1
    c = [{0: 1}]
    for u in range(1, full + 1):
        row = {}
        for s in _subsets(u):
            required = s & odd[s]
            for rest, value in c[u ^ s].items():
                key = required | rest
                row[key] = row.get(key, 0) - sign[s] * value
        c.append(row)

    # Independently recover every entry by Walsh transforming the two copies.
    _, _, b = _tables(graph)
    for u, row in enumerate(c):
        values = {s: b[s] * b[u ^ s] for s in (0, *_subsets(u))}
        for i in range(len(graph)):
            bit = 1 << i
            if bit & u:
                for s in (0, *_subsets(u ^ bit)):
                    a, w = values[s], values[s | bit]
                    values[s], values[s | bit] = a + w, a - w
        for d, v in values.items():
            assert v == row.get(d, 0) << u.bit_count()
            assert v >= 0 and (not v or d.bit_count() % 2 == 0)

    total = [0] * (full + 1)
    for d in range(full + 1):
        if d.bit_count() % 2:
            continue
        target = {}
        for s in range(full + 1):
            if not s & (odd[s] ^ d):
                value = c[full ^ s].get(d & ~s, 0)
                target[s] = value
                total[s] += value
        assert target[0] > 0
        yield d, target
    assert total == b[::-1]


def search(target, basis, odd):
    """Eliminate from the top, then repair negative coordinates with characters."""
    residual = target.copy()
    for s in reversed(residual):
        for u, sign in basis[s].items():
            if u != s:
                residual[u] -= sign * residual[s]

    @cache
    def inverse(s):
        result = {s: 1}
        for u, sign in basis[s].items():
            if u != s:
                for v, weight in inverse(u).items():
                    result[v] = result.get(v, 0) - sign * weight
        return result

    def repair(s):
        for m in reversed(residual):
            if m & s != s or odd[m ^ s] & s:
                continue
            kernel = [a for a in residual if a & m == a
                      and not a & odd[m ^ a] and not (m ^ a) & odd[a]]
            seen = set()
            for x in range(len(odd)):
                values = tuple((-1) ** (a & x).bit_count() for a in kernel)
                if values in seen:
                    continue
                seen.add(values)
                col = dict(zip(kernel, values, strict=True))
                cost = {}
                for a, sign in col.items():
                    for b, w in inverse(a).items():
                        cost[b] = cost.get(b, 0) + w * sign
                if cost.get(s, 0) < 0 and all(z <= 0 or residual[a] >= z
                                              for a, z in cost.items()):
                    return col, cost
        raise ValueError("No repair found")

    terms = []
    while min(residual.values()) < 0:
        s = max((a for a in residual if residual[a] < 0), key=int.bit_count)
        column, cost = repair(s)
        terms.append((1, column))
        for a, value in cost.items():
            residual[a] -= value
    return terms + [(z, basis[a]) for a, z in residual.items() if z]


def check(graph):
    """Check each character, its local axes, the target and the entire kernel."""
    odd, sign, _ = _tables(graph)
    basis = _basis(graph, odd, sign)
    size = 1 << len(graph)
    boundary = [sum(1 << i for i, neighbours in enumerate(graph)
                    if (s & neighbours).bit_count() % 2) for s in range(size)]
    assert boundary == odd
    # For a nonnegative sum the kernel is the intersection of the kernels.
    # Encode the colour-transposed graph labels by bits of a single integer.
    labels = (1 << size) - 1
    plus = [sum(1 << x for x in range(size) if (x & s).bit_count() % 2 == 0)
            for s in range(size)]

    @cache
    def support(items):
        span = {0: 1}
        mask = labels
        for s, value in items:
            assert type(value) is int and abs(value) == 1
            if s not in span:
                assert all(s & boundary[t] == t & boundary[s] for t in span)
                span.update({t ^ s: value * w for t, w in span.items()})
                mask &= plus[s] if value == sign[s] else labels ^ plus[s]
        assert span == dict(items)
        return mask

    count = 0
    for d, target in refined_tables(graph, odd, sign):
        total = dict.fromkeys(target, 0)
        kernel = labels
        for mult, group in search(target, basis, odd):
            assert type(mult) is int and mult > 0
            kernel &= ~support(tuple(group.items()))
            for s, w in group.items():
                total[s] += mult * w
        assert total == target
        assert kernel == 1 | (1 << d)
        count += 1
    return count


def physical(graph):
    """Compare the raw product spectrum and the proposed formula at rational inputs."""
    n = len(graph)
    size = 1 << n
    odd, sign, _ = _tables(graph)
    den = 2 * n + 1
    num = range(1, n + 1)
    weights = []
    for s in range(size):
        weights.append(sign[s] * prod(t if s >> i & 1 else den for i, t in enumerate(num)))
    p = [sum(w * (-1) ** (s & x).bit_count() for s, w in enumerate(weights))
         for x in range(size)]
    for a in range(size):
        coeff = [0] * size
        for s in range(size):
            if not s & (odd[s] ^ a):
                coeff[s] = sign[s] * prod(
                    2 * t * den if s >> i & 1 else
                    den ** 2 + (-1) ** ((odd[s] ^ a) >> i & 1) * t ** 2
                    for i, t in enumerate(num))
        for x in range(size):
            assert p[x] * p[x ^ a] == sum(w * (-1) ** (s & x).bit_count()
                                          for s, w in enumerate(coeff))


def joining(left, right):
    """Identify the last site on the left with the first site on the right."""
    shift = len(left) - 1
    v = 1 << shift
    graph = (*left[:-1], left[-1] | (right[0] << shift),
             *(row << shift for row in right[1:]))

    def tables(g):
        odd, sign, _ = _tables(g)
        return dict(refined_tables(g, odd, sign))

    ltab, rtab = tables(left), tables(right)
    for d, target in tables(graph).items():
        a, b = d & (v - 1), (d >> shift) & ~1
        p = ltab[a | (a.bit_count() % 2) * v]
        q = rtab[b | (b.bit_count() % 2)]
        for s in range(1 << len(graph)):
            assert target.get(s, 0) == p.get(s & (2 * v - 1), 0) * q.get(s >> shift, 0)


if __name__ == "__main__":
    samples = [(2, 1), *blocks(4), *blocks(5)]
    for graph in [*samples, *blocks(6)]:
        physical(graph)
    for left in samples:
        for right in samples:
            joining(left, right)
    total = 0
    for order in range(4, 10):
        count = sum(map(check, blocks(order)))
        print(order, count, flush=True)
        total += count
    print("Total", total)
