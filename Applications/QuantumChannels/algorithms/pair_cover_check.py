"""Reconstruct squarefree operators for the pair-cover theorem using integer arithmetic."""

from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, product

from squarefree import _bits, _tables


def subsets(mask):
    part = mask
    while True:
        yield part
        if not part:
            return
        part = (part - 1) & mask


def walsh(values):
    """Test all eigenvalues of a polynomial in commuting involutions."""
    v = list(values)
    h = 1
    while h < len(v):
        for i in range(len(v)):
            if not i & h:
                v[i], v[i+h] = v[i]+v[i+h], v[i]-v[i+h]
        h *= 2
    return v


def powers_target(l, core, extra, powers, signs, full):
    """Extract after clearing the extra-site denominators, independently of (2)."""
    masks = [i for i in _bits(full ^ core)]
    assert len(masks) == len(powers) == len(extra)
    odd = {u: sum(i for i, d in zip(masks, extra, strict=True)
                  if (u & l & d).bit_count() % 2) for u in subsets(core)}

    def drop(a, mask):
        return tuple(k-int(bool(mask & i)) for k, i in zip(a, masks, strict=True))

    @cache
    def reciprocal(s, a):
        if not s:
            return int(not any(a))
        used = sum(i for k, i in zip(a, masks, strict=True) if k)
        return -sum(signs[u] * 2**v.bit_count() * reciprocal(s ^ u, drop(a, v))
                    for u in subsets(s) if u for v in subsets(odd[u] & used))

    def entry(s):
        a = drop(powers, s)
        if min(a) < 0:
            return 0
        free = sum(i for k, i in zip(a, masks, strict=True) if k and not s & i)
        return sum(reciprocal(core & ~s, drop(a, w)) for w in subsets(free))

    return [entry(s) for s in range(full+1)]


def instance(n, pairs, extra, powers):
    l = (1 << n)-1
    cols = pairs + list(extra)
    full = (1 << (n+len(cols)))-1
    r = full ^ l
    p = ((1 << len(pairs))-1) << n
    x = r ^ p
    adj = tuple(sum((1 << (n+j)) for j, d in enumerate(cols) if i & d)
                for i in _bits(l)) + tuple(cols)
    boundary, signs, b = _tables(adj)
    target = b[::-1]
    if powers is not None:
        target = powers_target(l, l | p, extra, powers, signs, full)
        if all(k == 1 for k in powers):
            assert target == b[::-1]
    direct = {d: 1 << (n+j) for j, d in enumerate(pairs)}
    neighbours = {a: sum(1 << (n+j) for j, d in enumerate(cols) if d & a)
                  for a in subsets(l)}
    # Change to D_m on inactive sites directly in the defining coefficients.
    values = target.copy()
    for a in subsets(l):
        for j in _bits(r ^ neighbours[a]):
            for u in subsets(r ^ j):
                values[a | u] -= values[a | u | j]
    assert min(values) >= 0
    result = [0]*(full+1)

    def add(weight, m, *factors):
        """Expand a product of (I + K_i) and signed binomials in the ambient graph."""
        if not weight:
            return
        terms = {0: weight}
        for v, sign in [(i, 1) for i in _bits(m)] + list(factors):
            assert v and v not in terms and sign in (1, -1)
            assert all((v & boundary[u]) == (u & boundary[v]) for u in terms)
            terms.update({u ^ v: sign*c for u, c in terms.items()})
        for u, c in terms.items():
            result[u] += c

    return l, r, p, x, direct, neighbours, values, target, result, add


def check(n, extra, powers=None):
    pairs = [i | j for i, j in combinations(_bits((1 << n)-1), 2)]
    l, r, p, x, direct, neighbours, values, target, result, add = instance(
        n, pairs, extra, powers)
    # Pair payments consume only singleton entries. Work before summing over o.
    singleton = Counter()
    for i in _bits(l):
        for m in subsets(r ^ neighbours[i]):
            for o in subsets(neighbours[i]):
                singleton[i, m, o] = values[i | m | o]
    residual = Counter({m: values[m] for m in subsets(r)})
    for a in pairs:
        i, j = _bits(a)
        d = direct[a]
        shared = neighbours[i] & neighbours[j] & x
        odd = neighbours[i] ^ neighbours[j]
        w = sorted(subsets(shared))
        cycles = [u | (d if u.bit_count() % 2 else 0) for u in w]
        for m in subsets(r ^ neighbours[a]):
            for o in subsets(odd):
                base = a | m | o
                f = [values[base | u] for u in w]
                assert f == [values[base | d | u] for u in w]
                s = sum(f)
                assert all(0 <= v <= s for v in walsh(f))
                # Check T and sI-T spectrally above. Expand them linearly here.
                for c, weight in zip(cycles, f, strict=True):
                    for h, sign, amount in [(a | o | d, 1, weight),
                                             (a | o, -1, (s if not c else 0)-weight)]:
                        if c:
                            # K_c = (I+K_c) - I.
                            add(amount, m, (h, sign), (c, 1))
                            add(-amount, m, (h, sign))
                        else:
                            add(amount, m, (h, sign))
                add(s, m, (i | (o & neighbours[i]), 1), (j | (o & neighbours[j]), 1))
                for t in (i, j):
                    singleton[t, m, o & neighbours[t]] -= s
                residual[m] -= 2*s
    for (i, m, o), weight in singleton.items():
        assert 3*weight >= 2*values[i | m | o]
        add(weight, m, (i | o, 1))
        residual[m] -= weight
    assert min(residual.values()) >= 0
    for a in subsets(l):
        if a.bit_count() < 3:
            continue
        first = list(_bits(a))[:3]
        triangle = sum(direct[i | j] for i, j in combinations(first, 2))
        pivot = triangle & -triangle
        for m in subsets(r ^ neighbours[a]):
            for u in subsets(neighbours[a] ^ pivot):
                weight = values[a | m | u]
                assert weight == values[a | m | (u ^ triangle)]
                add(weight, m, (a | u, 1), (triangle, 1))
                # Extra right-only payment, sum of D_e minus (I+K_triangle).
                for e in _bits(triangle):
                    residual[m | e] -= weight
                    add(weight, m | e)
                add(-weight, m, (triangle, 1))
    assert min(residual.values()) >= 0
    for m, weight in residual.items():
        add(weight, m)
    assert result == target
    return len(values)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    for n, cap in [(2, 4), (3, 4), (4, 2), (5, 0)]:
        types = [u for u in range(1 << n) if u.bit_count() >= 2]
        runs = [check(n, extra) for k in range(cap+1)
                for extra in combinations_with_replacement(types, k)]
        print(n, 'terminals,', len(runs), 'graphs,', sum(runs),
              'coefficients checked', flush=True)
    runs = [check(3, extra, powers)
            for extra in [(3, 7), (7, 7), (3, 5)]
            for powers in product(range(5), repeat=2)]
    print(len(runs), 'power choices,', sum(runs), 'coefficients checked')
