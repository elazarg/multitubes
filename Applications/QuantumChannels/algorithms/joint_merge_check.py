"""Verify joint and sharp columns by independent squarefree division."""

from collections import Counter
from joint_merge import Joint
from mixed_incidence import both, parity
from mixed_incidence_check import group
from squarefree import _bits, _subsets, _tables
from squarefree_check import blocks


def inverse(h):
    c = [1]
    for s in range(1, len(h)):
        c.append(-sum(h[t]*c[s ^ t] for t in _subsets(s)))
    return c


def check(g, left):
    full = (1 << len(g))-1
    right = full ^ left
    assert all((g[j] & (left if 1 << j & left else right)) == 0 for j in range(len(g)))
    a = Joint(left)
    odd, signs, _ = _tables(g)
    h = [x if not s & odd[s] else 0 for s, x in enumerate(signs)]
    c = inverse(h)
    stats = [0]*4

    def verify(terms, target):
        total = Counter()
        for (p, q), w in terms.items():
            assert w > 0
            l = group(p, left, False)
            r = group(q, right, False)
            for b, x in l.items():
                for d, y in r.items():
                    assert not (odd[b] & d or odd[d] & b)
                    total[b | d] += x*y*w
        for s, value in enumerate(target):
            assert total[s] == value, (g, left, s, total[s], value)

    for s in _subsets(left):
        # Treat the whole set as one selection by deleting partially meeting monomials.
        den = [v if x & s in (0, s) else 0 for x, v in enumerate(h)]
        inv = inverse(den)
        terms = a.joint(g, full, s)
        verify(terms, [-parity(s)*v*inv[full ^ x] for x, v in enumerate(den)])
        stats[0] += 1
        stats[1] += len(terms)
        if parity(s) == -1:
            continue
        # Odd coefficients of H(-_s z)/H(z) give sinh(2l_s).
        scalar = [-2] + [sum(parity(t & s)*h[t]*c[x ^ t] for t in both(x))
                         if parity(x & s) == -1 else 0 for x in range(1, full+1)]
        terms = a.sharp(g, full, s)
        verify(terms, [v*sum(scalar[t]*c[full ^ x ^ t] for t in both(full ^ x)) if v else 0
                       for x, v in enumerate(h)])
        stats[2] += 1
        stats[3] += len(terms)
    for fn in (a.prepare, a.slack, a.scalar, a.ratio, a.z, a.recip, a.odd):
        fn.cache_clear()
    return stats


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required.")
    for n in range(4, 10):
        data = []
        for graph in blocks(n):
            low = (graph[0] & -graph[0])-1
            for l in (low, ((1 << n)-1) ^ low):
                if sum(d.bit_count() > 2 for i, d in enumerate(graph) if not (1 << i) & l) <= 1:
                    data.append(check(graph, l))
        print(n, len(data), *map(sum, zip(*data)), flush=True)
    cols = (3, 6, 12, 9, 15)
    rows = tuple(sum(16 << j for j, x in enumerate(cols) if x & b) for b in (1, 2, 4, 8))
    print("Wheel", *check(rows+cols, 15))
