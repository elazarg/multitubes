"""Check local parity tests, split quotients and the eight-cycle repair over integers."""

from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, product
from math import prod

from mixed_incidence import both, parity
from reconnecting_paths_check import components, series
from replica_check import refined_tables
from squarefree import _bits, _subsets, _tables
from squarefree_check import blocks


def analyse(g):
    odd, h, _ = _tables(g)
    full = len(h) - 1
    parts = [tuple(components(g, t)) for t in range(full + 1)]

    @cache
    def leaves(t):
        if len(parts[t]) > 1:
            return frozenset().union(*(leaves(c) for c in parts[t]))
        if h[t] < 0:
            return frozenset([t])
        for a in _subsets(t):
            b = t ^ a
            if b and not (a & odd[b] or b & odd[a]):
                assert h[t] == h[a] * h[b]
                return leaves(a) | leaves(b)
        raise AssertionError(t)

    def partitions(u):
        if not u:
            yield ()
            return
        for b in _subsets(u):
            if b & (u & -u) and len(parts[b]) == 1 and h[b] < 0:
                for rest in partitions(u ^ b):
                    yield (b, *rest)

    targets = {m: Counter(row) for m, row in refined_tables(g, odd, h)}
    counts = Counter()
    groups, failures = {}, []
    for pieces in partitions(full):
        marks = sum(p & odd[p] for p in pieces)
        k = len(pieces)
        top = (1 << k) - 1
        words = range(top + 1)
        ix = {1 << j: b for j, b in enumerate(pieces)}
        union = [sum(ix[i] for i in _bits(t)) for t in words]
        graph = tuple(sum(i for i, b in ix.items() if p != b and
                          any(g[j.bit_length() - 1] & b for j in _bits(p))) for p in pieces)
        adj = dict(zip(ix, graph, strict=True))
        cc = [tuple(components(graph, t)) for t in words]
        requests = {t for t in words if len(cc[t]) == 1 and h[union[t]] > 0
                    and leaves(union[t]) == frozenset(ix[i] for i in _bits(t))}
        span = {i: {0} for i in ix}
        for t in requests:
            for i in _bits(t):
                span[i] |= {s ^ (adj[i] & t) for s in span[i]}

        natural, minimal = {}, {}
        for t in words:
            natural[t] = parity(t) if all(not ix[i] & odd[union[t ^ i]]
                                           for i in _bits(t)) else 0
            minimal[t] = parity(t) if all(adj[i] & t in span[i] for i in _bits(t)) else 0
            assert not minimal[t] or minimal[t] == natural[t]
        den = {t: parity(t) if all(c in ix or c in requests for c in cc[t]) else 0
               for t in words}
        inv, log = series(den)
        passed = min(log.values()) >= 0
        counts['partitions'] += 1
        counts['log'] += passed
        groups[frozenset(pieces)] = requests
        if not passed:
            center, = (i for i in ix if adj[i] == top ^ i)
            assert all(adj[i] == center for i in ix if i != center)
            assert len(requests) == 2 and log[top] == -1
            failures.append((ix, center, requests))
        for key, reference in [('natural', natural), ('span', minimal)]:
            _, base = series(reference)
            assert min(base.values()) >= 0
            assert all(not den[t] or den[t] == reference[t] == h[union[t]] for t in words)
            if not any(len(cc[t]) == 1 and t not in ix and reference[t] < 0 for t in words):
                assert all(log[t] >= base[t] for t in words)
                counts[key] += 1

        # Triangular columns written directly in the piece stabilizer basis.
        cols = {}
        for t in words:
            if not den[t]:
                continue
            col = {0: 1}
            for b in cc[t]:
                factor = {0: 1, b: 1} if b in ix else {0: b.bit_count() - 1, b: 1,
                                                        **{i: 1 for i in _bits(b)}}
                col = {x | y: a * v for x, a in col.items() for y, v in factor.items()}
            cols[t] = col
            targets[marks][union[t]] -= inv[top ^ t]
        good = True
        for u in words:
            row = {t: inv[u ^ t] for t in cols if not t & ~u}
            eigen = sum(den[t] * (-1 if t & (u & -u) else 1) * v for t, v in row.items())
            assert eigen == (2 * log[u] if u else 1)
            for t in reversed(row):
                a = row[t]
                good &= a >= 0
                for v, w in cols[t].items():
                    row[v] -= a * w
            assert not any(row.values())
        assert good == passed
    assert all(not any(v.values()) for v in targets.values())
    spent = set()
    for ix, center, requests in failures:
        first, second = requests
        extra = first ^ second
        assert center & first & second and not center & extra
        coarse = frozenset([sum(ix[i] for i in _bits(extra | center)),
                            *(b for i, b in ix.items() if not i & (extra | center))])
        assert coarse not in spent and not groups[coarse]
        spent.add(coarse)
        leaves = sum(ix) ^ center
        space = {0, first ^ center, second ^ center, extra}
        star(ix, center, leaves, space, odd, h)
    return counts


def star(ix, center, leaves, space, odd, h):
    """Compare direct division, the character average and the local axes."""
    top = center | leaves
    union = {t: sum(ix[i] for i in _bits(t)) for t in both(top)}
    for t in space:
        assert not (odd[union[t]] & ix[center] or odd[ix[center]] & union[t])
        assert all(t ^ a in space for a in space)
    dual = {a for a in both(leaves) if all(parity(a & t) == 1 for t in space)}
    den = {t: h[union[t]] if not t & center or t ^ center in space else 0 for t in both(top)}
    inv, _ = series(den)
    for k in both(leaves):
        diag = sum(parity(k & t) * inv[top ^ t] for t in both(leaves))
        trans = sum(parity(k & t) * inv[leaves ^ t] for t in space)
        avg = sum(prod(2 + parity(i & k) - parity(i & a) for i in _bits(leaves))
                  for a in dual)
        assert diag * len(dual) == avg and diag >= trans == len(space) * (k in dual)


def centres():
    """Check the simultaneous expansion for all triples of subspaces on three leaves."""
    leaves, centres = 7, 56
    spaces = [frozenset(t for t in range(8) if mask >> t & 1) for mask in range(1, 256, 2)]
    spaces = [w for w in spaces if all(a ^ b in w for a in w for b in w)]
    assert len(spaces) == 16
    count = 0
    for triple in combinations_with_replacement(spaces, 3):
        w = dict(zip(_bits(centres), triple, strict=True))
        allowed = {s: {t for t in both(leaves) if all(t in w[i] for i in _bits(s))}
                   for s in both(centres)}
        den = {v: parity(v) if v & leaves in allowed[v & centres] else 0 for v in range(64)}
        inv, log = series(den)
        assert min(log.values()) >= 0
        for s in both(centres):
            u = 63 ^ s
            dual = [a for a in both(leaves) if all(parity(a & t) > 0 for t in allowed[s])]
            for k in both(leaves):
                direct = sum(parity((centres | k) & v) * inv[u ^ v]
                             for v in both(u) if den[v | s])
                avg = sum(den[v] * parity((a ^ leaves ^ k) & v) * inv[u ^ v]
                          for a in dual for v in both(u))
                assert direct >= 0 and direct * len(dual) == avg
        count += 1
    assert count == 816


def repair():
    # Cycle with additional edges 05 and 25, marks 0 and 2.
    g = (162, 5, 42, 20, 40, 85, 160, 65)
    odd, h, _ = _tables(g)
    target = dict(refined_tables(g, odd, h))[5]
    full, joint, x, y = 255, 37, 168, 87
    assert x ^ y == full and not odd[x] & y and not odd[y] & x
    assert h[x] == h[y] == -1
    assert {t for t in range(256) if odd[t] == (5 & t)} == {0, x, y, full}
    den = {t: h[t] if t & joint in (0, joint) and not t & (odd[t] ^ 5) else 0
           for t in range(256)}
    inv, _ = series(den)
    j = Counter({t: inv[full ^ t] for t in range(256) if den[t]})
    assert j[0] == 71 and j[full] == 1
    for label in (0, 33):
        assert sum(a * h[t] * parity(label & t) for t, a in j.items()) == 0

    def add(table, weight, *terms):
        assert weight > 0
        for a in terms:
            for b in terms:
                assert a == b or not (a & b or a & odd[b])
        for chosen in product(*((0, t) for t in terms)):
            table[sum(chosen)] += weight

    prepared = Counter()
    add(prepared, 1, x, y)
    add(prepared, 4, joint)
    # Exterior F times 1/H, excluding the empty support of F.
    factors = [(2, 1), (24, 2), (192, 2)]
    for v in _subsets(218):
        choices = []
        weight = 1
        for edge, scalar in factors:
            active = v & edge
            if active:
                choices.append(tuple(_bits(active)))
            else:
                weight *= scalar
        for chosen in product(*choices):
            add(prepared, weight, *chosen)
    add(j, 1, x)
    add(j, 1, y)
    assert prepared == j
    for a in (7, 8, 16, 32, 64, 128):
        add(prepared, 8, a)
    for a in (8, 16):
        for b in (64, 128):
            add(prepared, 8, a, b)
    for a, b in ((7, 16), (7, 64), (32, 8), (32, 128)):
        add(prepared, 4, a, b)
    assert prepared == Counter(target)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    repair()
    centres()
    for n in range(4, 9):
        total = Counter()
        for g in blocks(n):
            total.update(analyse(g))
        print(n, *(total[key] for key in ('partitions', 'natural', 'span', 'log')), flush=True)
