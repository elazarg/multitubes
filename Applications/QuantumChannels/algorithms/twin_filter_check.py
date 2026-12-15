"""Verify marked twin identities and the stronger even-mask comparison."""

from fractions import Fraction
from math import lcm
from squarefree import _subsets, _tables
from squarefree_check import blocks


def convolution(a, b):
    return [a[0]*b[s] + sum(a[x]*b[s ^ x] for x in _subsets(s)) for s in range(len(a))]


def data(graph, marks):
    odd, h, _ = _tables(graph)
    full = len(h)-1
    den = [h[s] if not s & (odd[s] ^ marks) else 0 for s in range(full+1)]
    inv, log = [1], [0]
    for s in range(1, full+1):
        inv.append(-sum(den[x]*inv[s ^ x] for x in _subsets(s)))
        log.append(-sum(den[x]*inv[s ^ x] for x in _subsets(s) if x & (s & -s)))
        assert min(inv[s], log[s]) >= 0
    return odd, den, inv, log


def parity(s, a):
    return (s & a).bit_count() % 2


def compare(den, inv, a):
    r = convolution([(-1)**parity(x, a)*v for x, v in enumerate(den)], inv)
    assert min(r) >= 0 and r[0] == 1
    odd = convolution([v*parity(x, a) for x, v in enumerate(r)], inv)
    return r, odd


def twin(graph, marks, a, background):
    """Sum partitions meeting both new sites, independently of the filter formula."""
    _, den, inv, log = background
    full = len(den)-1
    u, v = full+1, 2*(full+1)
    g = tuple(row | (u+v if a >> i & 1 else 0)
              for i, row in enumerate(graph)) + (a, a)
    _, big, total, connected = data(g, marks | u | v)
    joint = [big[x] if (x & (u+v)) in (0, u+v) else 0 for x in range(len(big))]
    reciprocal = [1]
    for x in range(1, len(big)):
        reciprocal.append(-sum(joint[y]*reciprocal[x ^ y] for y in _subsets(x)))
    r, _ = compare(den, inv, a)
    ell = [w*parity(x, a) for x, w in enumerate(log)]
    two = convolution(ell, ell)
    small = not any(convolution(two, two))
    for s in range(full+1):
        o = parity(s, a)
        rest = full ^ s
        price = sum(r[x]*inv[rest ^ x] for x in _subsets(rest))
        assert price == 2*reciprocal[rest | u | v]
        assert joint[s | u | v] == o*den[s]
        if not den[s]:
            continue
        if parity(full, a):
            extra = sum(r[x]*inv[rest ^ x] for x in _subsets(rest) if not parity(x, a))
            assert price == 2*((1-o)*inv[rest]+extra)
        elif small:
            paid = sum(ell[x]*inv[rest ^ x] for x in _subsets(rest))
            assert not o or paid == inv[rest]
            assert price == 2*(2-o)*paid
    # Split into two groups of parts with the two roots on opposite sides.
    recombined = [0]*len(big)
    for left in (0, *_subsets(full)):
        low, high = left | u, (full ^ left) | v
        for first, second in ((low, high), (high, low)):
            for x in (0, *_subsets(first)):
                if big[x]:
                    recombined[x] += total[first ^ x]*connected[second]
    for x in range(len(big)):
        target = total[(len(big)-1) ^ x] if big[x] else 0
        paired = reciprocal[(len(big)-1) ^ x] if joint[x] else 0
        assert target == paired + recombined[x]
    return (parity(full, a), small)


def check_twins():
    seen = {}
    for n in range(2, 6):
        for k in range(1, n//2+1):
            left = (1 << k)-1
            for bits in range(1 << (k*(n-k))):
                cols = tuple((bits >> (j*k)) & left for j in range(n-k))
                graph = tuple(sum(1 << (j+k) for j, x in enumerate(cols) if x >> i & 1)
                              for i in range(k)) + cols
                for marks in range(1 << n):
                    if marks.bit_count() % 2:
                        continue
                    d = data(graph, marks)
                    for a in _subsets(((1 << n)-1) ^ left):
                        key = twin(graph, marks, a, d)
                        seen[key] = seen.get(key, 0)+1
    print('twin cases by odd mask and fourth power zero', seen)


def compare_products(graph):
    """Find signed subgroups numerically, then prove the full identity over the rationals."""
    from scipy.optimize import linprog
    from scipy.sparse import csc_matrix
    from mixed_colours_check import chars

    n = len(graph)
    odd, den, inv, _ = data(graph, 0)
    full = len(den)-1
    words = [x for x in range(1, full+1) if den[x]]
    index = {s: i for i, s in enumerate([0]+words)}
    groups = {tuple(x for x in words if x & m == x and not odd[x] & m)
              for m in range(full+1)}
    row, col, entries, terms = [], [], [], []
    for group in sorted(groups):
        for ch in chars(group):
            column = {0: 1}
            column.update({x: den[x]*v for x, v in zip(group, ch)})
            for x in column:
                for y in column:
                    assert not (x & odd[y] or y & odd[x])
                    assert column[x ^ y] == column[x]*column[y]
            row.extend(index[x] for x in column)
            col.extend([len(terms)]*len(column))
            entries.extend(column.values())
            terms.append(column)
    matrix = csc_matrix((entries, (row, col)), shape=(len(index), len(terms)))
    count = 0
    for a in range(1, full+1):
        if a.bit_count() % 2:
            continue
        if n >= 8 and any(a & graph[i] for i in range(n) if a >> i & 1):
            continue
        _, odd_sum = compare(den, inv, a)
        target = [odd_sum[full ^ x]-2*inv[full ^ x] for x in index]
        result = linprog([0]*len(terms), A_eq=matrix, b_eq=target)
        assert result.success
        costs = [(Fraction(float(w)).limit_denominator(1000000), terms[j])
                 for j, w in enumerate(result.x) if w > 1e-8]
        scale = lcm(*(w.denominator for w, _ in costs))
        residual = [v*scale for v in target]
        for w, column in costs:
            value = int(scale*w)
            assert value == scale*w > 0
            for x, sign in column.items():
                residual[index[x]] -= value*sign
        assert not any(residual)
        count += 1
    return count


def joint_sums(graph):
    """Compare the grouped denominator with the sign average, and check the spectra."""
    neighbours, h, _ = _tables(graph)
    full = len(h)-1
    count = 0
    for s in range(1, full+1):
        if s & neighbours[s]:
            continue
        u = full ^ s
        masks = (0, *_subsets(u))
        sets = (0, *_subsets(s))
        den = {t: h[t] if not t & neighbours[t] else 0 for t in masks}
        joint = {t: h[t] if not (s | t) & neighbours[s | t] else 0 for t in masks}
        inv, b, price = {}, {}, {}
        for t in sorted(masks):
            inv[t] = -sum(den[x]*inv[t ^ x] for x in _subsets(t)) if t else 1
            projected = h[t]*sum((-1)**parity(t, neighbours[d]) for d in sets)
            if t & (neighbours[t] ^ neighbours[s]):
                projected = 0
            assert projected == len(sets)*joint[t]
            b[t] = sum(joint[x]*inv[t ^ x] for x in (0, *_subsets(t)))
            price[t] = sum(b[x]*inv[t ^ x] for x in (0, *_subsets(t)))
        # Independently invert with all partial intersections with s deleted.
        active = sorted((*masks, *(s | x for x in masks)))
        grouped = {t: h[t] if not t & neighbours[t] else 0 for t in active}
        direct = {}
        for t in active:
            direct[t] = -sum(grouped[x]*direct[t ^ x] for x in active
                             if x and x & t == x) if t else 1
        for t in masks:
            assert -h[s]*direct[s | t] == price[t]
            assert -h[s]*bool(grouped[s | t])*direct[u ^ t] == -h[s]*abs(joint[t])*inv[u ^ t]
        for x in masks:
            left = sum((-1)**parity(t, x)*den[t]*price[u ^ t] for t in masks)
            right = sum((-1)**parity(t, x)*joint[t]*inv[u ^ t] for t in masks)
            assert left >= right >= 0
        count += 1
    return count


def check_products():
    for n in range(4, 9):
        print('order and masks', n, sum(compare_products(graph) for graph in blocks(n)))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    check_twins()
    check_products()
    print('joint sets', sum(joint_sums(g) for n in range(4, 9) for g in blocks(n)))
