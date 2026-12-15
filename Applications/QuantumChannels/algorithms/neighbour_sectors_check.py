"""Check the neighbour split, lifted Pauli columns and every shifted scalar payment."""

from collections import Counter
from functools import cache

from mixed_incidence import both, parity
from parity_cost_check import expand
from replica_check import search
from squarefree import _basis, _bits, _subsets, _tables
from squarefree_check import blocks


def check(g):
    full = (1 << len(g))-1
    odd, h, inv = _tables(g)
    basis = _basis(g, odd, h)

    @cache
    def rec(v, m):
        if not v:
            return 1
        return -sum(h[t]*rec(v ^ t, m & ~t) for t in _subsets(v) if not t & (odd[t] ^ m))

    @cache
    def r(v, t):
        a, b = divmod(sum(h[w]*parity(w & t)*inv[v ^ w] for w in both(v)), 1 << v.bit_count())
        assert b == 0 and a >= 0
        return a

    @cache
    def pair(v, j, k):
        return sum(r(w, j & w)*r(v ^ w, k & ~w) for w in both(v))

    def prove(v, m, target):
        table = {y: target(y) for y in sorted(both(v)) if not y & (odd[y] ^ m)}
        return search(table, basis, odd)

    def column(col):
        return tuple(sorted(k*v for k, v in col.items() if k))

    stats = [0]*5
    for x in _bits(full):
        u = full ^ x
        a = odd[x]
        b = u ^ a

        @cache
        def lifted(s, v):
            # On v plus x use x as the merged vertex before copying.
            p = odd[s] & v
            q = tuple(p if i == x else ((odd[i] & v) | (x if p & i else 0)) if i & v else 0
                      for i in _bits(full))
            qo, qh, _ = _tables(q)
            qb = _basis(q, qo, qh)
            table = {y: rec((v | x) ^ y, 0) if x & y
                     else sum(r(t, t & p)*rec(v ^ y ^ t, 0) for t in both(v ^ y))
                     for y in sorted(both(v | x)) if not y & qo[y]}
            terms = search(table, qb, qo)
            return [(w, column({y | s if y & x else y: sign for y, sign in col.items()
                                if not odd[y & v] & s}))
                    for w, col in terms if any(y & x for y in col)]

        for m in both(u):
            residual = m ^ a

            @cache
            def share(s, v):
                return parity(s)*sum(h[s | y]*rec((a ^ s) | (v ^ y), m & ~s & ~y & (v | a))
                                     for y in both(v) if not (s | y) & (odd[s | y] ^ residual))

            for v in both(b):
                assert sum(share(s, v) for s in both(a)) == r(a | v, a)
                stats[0] += 1
            if len(g) == 4 and not m:
                assert share(a, b) == -1
            if residual.bit_count() > 1:
                continue
            stats[1] += 1
            marks = m | (x if parity(m) < 0 else 0)
            out = Counter()
            for s in both(a):
                if s & residual:
                    assert all(share(s, v) == 0 for v in both(b))
                    continue
                part = Counter()
                # Strip the common exterior quotient before applying the merged construction.
                for v in both(b & ~residual):
                    e = u ^ s ^ v
                    weight = sum(h[y]*rec(e ^ y, m & (e ^ y)) for y in both(e & b)
                                 if not y & (odd[y] ^ m))
                    assert weight >= 0
                    if not weight:
                        continue
                    for w, p in lifted(s, v):
                        part[p] += w*weight
                got = expand(part, odd, marks)
                for y in both(b):
                    expected = rec(u ^ s ^ y, m & ~(s | y)) if not (s | y | x) & (
                        odd[s | y | x] ^ marks) else 0
                    assert got[x | s | y] == expected
                def slack(y):
                    return sum(share(s, z)*rec(b ^ y ^ z, m & (b ^ y ^ z))
                               for z in both(b ^ y))-got[y]
                for w, col in prove(b, m & b, slack):
                    part[column(col)] += w
                out.update(part)
                stats[2] += 1
            # All terms with at least one neighbour supplied by F_U are uncharged.
            def rest(y):
                return sum(r(z, a & z)*rec(u ^ y ^ z, m & (u ^ y ^ z))
                           for z in both(u ^ y) if a & ~z)
            for w, col in prove(u, m, rest):
                out[column(col)] += w
            got = expand(out, odd, marks)
            for y in both(full):
                target = rec(full ^ y, marks & ~y) if not y & (odd[y] ^ marks) else 0
                assert got[y] == target
            stats[3] += len(out)
            @cache
            def restriction(v, avoid):
                return sum(h[y]*rec(v ^ y, m & (v ^ y)) for y in both(v & ~avoid)
                           if not y & (odd[y] ^ m))

            # Compare the coefficient using all neighbours in the scalar, before F_B.
            for avoid in both(a):
                for t in both(u ^ avoid):
                    for v in both(b):
                        lhs = sum(pair(d, t & d, (t ^ a) & d)*restriction((a | v) ^ d, avoid)
                                  for d in both((a | v) & ~avoid))
                        rhs = sum(pair(z, t & z, t & z)*share(s, v ^ z)
                                  for z in both(v) for s in both(a ^ avoid))
                        assert lhs >= rhs >= 0
                        stats[4] += 1
    return stats


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    for n in range(4, 8):
        rows = [check(g) for g in blocks(n)]
        print(n, len(rows), *map(sum, zip(*rows)), flush=True)
