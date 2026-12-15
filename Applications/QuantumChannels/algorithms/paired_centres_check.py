"""Check the paired extension and assemble marked replicas from product columns."""

from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, product

from mixed_incidence import both, parity
from reconnecting_paths_check import series
from replica_check import search
from squarefree import _basis, _bits, _tables


def convolve(a, b):
    return {u: sum(a[t] * b[u ^ t] for t in both(u)) for u in a}


def scalar_test(g):
    """Compare the five column groups with division for all single sign masks."""
    odd, h, _ = _tables(g)
    top = len(h) - 1
    a, b = top + 1, 2 * (top + 1)
    for marks in both(top):
        den = {t: h[t] if not t & (odd[t] ^ marks) else 0 for t in both(top)}
        inv, log = series(den)
        assert min(log.values()) >= 0

        @cache
        def ratio(j, s):
            d = {t: (0 if t & j else parity(s & t) * den[t]) for t in den}
            r = convolve(d, inv)
            assert min(r.values()) >= 0
            return r

        square = {j: convolve(ratio(j, 0), ratio(j, 0)) for j in den}
        for j, s, t in product(both(top), repeat=3):
            p, q, r = ratio(j, s), ratio(j, t), ratio(0, s ^ t)
            pq = convolve(p, q)
            assert all(pq[u] >= r[u] for u in den)
            # This is one term of the independent character average.
            d = dict(den)
            num = {}
            for m, w in den.items():
                d[a | m] = 0 if j & m else -w * parity(m & s)
                d[b | m] = 0 if j & m else -w * parity(m & t)
                d[a | b | m] = w * parity(m & (s ^ t))
                for x in (0, a, b, a | b):
                    num[m | x] = d[m | x] * parity(x) * w
            full = top | a | b
            c, _ = series(d)
            for m, w in den.items():
                if not w:
                    continue
                u = top ^ m
                keep = not j & m
                ps, pt = parity(s & m), parity(t & m)
                # Coefficients at a fixed base word m of the five groups.
                e = ps * pt * inv[u]
                z = sum(pq[u ^ v] * inv[v] * (2 if j & (v | m) else
                        2 - parity(s & (v | m)) - parity(t & (v | m)))
                        - r[u ^ v] * inv[v] * (1 - parity((s ^ t) & (v | m))) for v in both(u))
                if keep:
                    base = ps * pt * sum(square[j][u ^ v] * inv[v] for v in both(u & ~j))
                    x = ps * sum(q[u ^ v] * inv[v] for v in both(u))
                    y = pt * sum(p[u ^ v] * inv[v] for v in both(u))
                else:
                    base = x = y = 0
                out = {0: z + (x - base) + (y - base) + base + (base - e),
                       a: x, b: y, a | b: e}
                assert all(value == num[m | k] * c[full ^ (m | k)]
                           for k, value in out.items())


def absorbed(words, first, second, centre, v, link, top, den, emit, odd, basis):
    """The unmarked contact follows its old neighbour and exactly one centre."""
    x, y = (first, second) if centre & first else (second, first)
    u = top ^ link
    # A marked contact following v would see both v and the selected centre.
    if words[v] != v:
        return
    expanded = {s: words[s] | (x | link if s & v else 0) for s in both(u)}
    base = {s: den[w] for s, w in expanded.items()}
    inv, log = series(base)
    if min(log.values()) < 0:
        raise AssertionError(base)
    # The other centre can occur only off v. Its allowed old words are a restriction.
    linear = {s: -den[w | y] if not s & v else 0 for s, w in expanded.items()}
    assert all(not linear[s] or linear[s] == base[s] for s in base)
    ratio = convolve(linear, inv)
    assert min(ratio.values()) >= 0
    # Compare the projected and signed parts even if no old word selects some sites.
    scalar = convolve(ratio, inv)
    target = {s: scalar[u ^ s] for s in sorted(base) if base[s]}
    trans = {s: inv[u ^ s] for s in sorted(base) if linear[s]}
    for sign, row in ((1, trans), (0, {s: w - trans.get(s, 0) for s, w in target.items()})):
        if not any(row.values()):
            continue
        for weight, col in search(row, basis, odd):
            mapped = {expanded[s]: value for s, value in col.items()}
            if sign:
                mapped |= {s | y: value for s, value in mapped.items()}
            emit(weight, mapped)


def solve(old, attachments, n_free, special=0):
    """Append two sites and marked degree-three contacts, plus optional common leaves."""
    n = len(old)
    a, b = 1 << n, 2 << n
    ports = {4 << (n + i): v for i, v in enumerate(attachments)}
    marked = sum(ports)
    g = list(old) + [0, 0]
    link = 4 << (n + len(attachments)) if special else 0
    for v in (*attachments, *([special] if special else []), *([0] * n_free)):
        j = 1 << len(g)
        for i in _bits(a | b | v):
            g[i.bit_length() - 1] |= j
        g.append(a | b | v)
    full = (1 << len(g)) - 1
    old_mask = (1 << n) - 1
    free = full ^ (old_mask | a | b | marked)
    top = old_mask | free
    odd, h, _ = _tables(g)
    groups = 0
    padded = list(old) + [0] * (len(g) - n)
    if special:
        padded[link.bit_length() - 1] = special
        padded[special.bit_length() - 1] |= link
    odd_base, signs_base, _ = _tables(padded)
    basis = _basis(padded, odd_base, signs_base)

    for m in both(old_mask | a | b):
        if m & (a | b) == a | b:
            continue
        marks = m | marked
        den = {s: h[s] if not s & (odd[s] ^ marks) else 0 for s in both(full)}
        inv, _ = series(den)
        goal = Counter({s: inv[full ^ s] for s in den if den[s]})
        got = Counter()

        def emit(weight, col):
            nonlocal groups
            if not weight:
                return
            assert weight > 0 and col[0] == 1
            for x, sign in col.items():
                got[x] += weight * sign
                for y, v in col.items():
                    assert col[x ^ y] == sign * v
                    assert odd[x] & y == odd[y] & x
            groups += 1

        required = sum(q for q in ports if not ports[q])
        for left in both(marked):
            for right in both(marked ^ left):
                mismatch = (a if parity(left) != parity(a & m) else 0)
                mismatch |= b if parity(right) != parity(b & m) else 0
                fixed = marked ^ left ^ right
                if fixed & required:
                    continue
                first, second = a | left, b | right
                words = {s: s | sum(p for p in _bits(fixed) if ports[p] & s) for s in both(top)}
                if mismatch:
                    if special and mismatch in (a, b):
                        absorbed(words, first, second, mismatch, special, link, top,
                                 den, emit, odd_base, basis)
                    continue
                base = {s: den[w] for s, w in words.items()}
                c, _ = series(base)
                assert min(c.values()) >= 0
                # A separate small-graph search supplies the input columns.
                @cache
                def columns(u):
                    target = {s: c[u ^ s] for s in sorted(both(u)) if base[s]}
                    if not any(target.values()):
                        return []
                    return [(w, {words[s]: v for s, v in col.items()})
                            for w, col in search(target, basis, odd_base)]

                def ratio(j):
                    return convolve({s: 0 if j & s else base[s] for s in base}, c)

                def add(weight, col, x):
                    emit(weight, col | {s ^ x: v for s, v in col.items()})

                j = free
                mask = free
                for p in _bits(fixed):
                    j |= ports[p]
                    mask ^= ports[p]
                if left | right:
                    for root, own in ((first, left), (second, right)):
                        avoid = j
                        for p in _bits(own):
                            avoid |= ports[p]
                        other = j
                        for p in _bits((left | right) ^ own):
                            other |= ports[p]
                        scalar = convolve(ratio(avoid), ratio(other))
                        for u in both(top):
                            if not scalar[top ^ u]:
                                continue
                            for w, col in columns(u):
                                if u & avoid:
                                    emit(w * scalar[top ^ u], col)
                                else:
                                    add(w * scalar[top ^ u], col, root)
                    continue

                p = ratio(j)
                p2 = convolve(p, p)
                r = convolve({s: base[s] * parity(mask & s) for s in base}, c)
                for u in both(top):
                    for w, col in columns(u):
                        if u & j:
                            emit(w * (2 * p2[top ^ u] - (r[top ^ u] if parity(u & mask) < 0 else 0)),
                                 col)
                        else:
                            paired = col | {s | a: v for s, v in col.items()}
                            add(w * p2[top ^ u], paired, b)

                # Recursively exhibit the erasure difference, then average the parity.
                def erase(u, pending, scale):
                    if not pending or not scale:
                        return
                    bit = pending & -pending
                    rest = u ^ bit
                    for w, col in columns(u):
                        even = {s: v * parity(bit & s) for s, v in col.items()
                                if parity(mask & s) > 0}
                        neg = even | {s | a | b: -v for s, v in even.items()}
                        emit(scale * w, neg)
                    for v in both(rest):
                        if not v & pending:
                            continue
                        # The multiplier on the stripped bit is 2 [z_bit](-log H).
                        k = -2 * sum(base[bit | z] * c[(rest ^ v) ^ z] for z in both(rest ^ v))
                        erase(v, pending & v, scale * k)
                erase(top, j, 1)
        assert got == goal, (g, marks, got - goal, goal - got)
        assert not any(s & (odd[s] ^ marks) for s in got)
    return groups


def cycle(n):
    """Check the two exceptional partitions and the six-term repair."""
    a, b = 1, 1 << n
    full = 2 * b - 1
    contacts = 2 | (b >> 1)
    g = tuple((1 << ((i - 1) % n)) | (1 << ((i + 1) % n)) | (b if 1 << i & contacts else 0)
              for i in range(n)) + (contacts,)
    odd = [0]
    h = [1]
    for s in range(1, full + 1):
        i = s & -s
        odd.append(odd[s ^ i] ^ g[i.bit_length() - 1])
        h.append(h[s ^ i] if odd[s ^ i] & i else -h[s ^ i])
    y = sum(1 << i for i in range(1, n, 2))
    long = {full ^ a, full ^ b}
    assert {s for s in both(full) if not s & odd[s] and s & contacts and
            any(s & g[i] & ~(a | b) for i in (1, n - 1) if s >> i & 1)} == long
    assert h[a | b] == 1
    for omit in (a, b):
        c = full ^ omit
        x = c ^ y
        assert h[c] == 1 and h[omit] == -1 and not (odd[x] & y or odd[y] & x)
        out = Counter({0: -2, c: 1, omit: -1})
        for w in (omit, x, y):
            out[0] += 1
            out[w] -= h[w]
        assert out == Counter({0: 1, x: -h[x], y: -h[y], c: h[x] * h[y]})


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    for n in range(6, 13, 2):
        cycle(n)
    for graph in [(2, 1), (2, 5, 2), (10, 5, 10, 5)]:
        scalar_test(graph)
    for graph, side, k, extra in [((2, 1), (1,), 3, 0), ((2, 5, 2), (1, 4), 3, 1),
                                   ((10, 5, 10, 5), (1, 4), 3, 0),
                                   ((2, 5, 10, 20, 8), (1, 4, 16), 2, 0),
                                   ((2, 5, 2), (0, 1, 4), 2, 1)]:
        total = sum(solve(graph, p, extra) for p in combinations_with_replacement(side, k))
        print(graph, k, extra, total, flush=True)
    for graph, side in [((2, 1), (1,)), ((2, 5, 2), (1, 4))]:
        total = sum(solve(graph, p, 0, v) for v in side
                    for p in combinations_with_replacement(side, 2))
        print(graph, 'one unmarked', total)
