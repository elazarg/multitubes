"""Rational margins and small instances for the dense parity bounds."""

from fractions import Fraction as Q
from math import factorial, prod

from squarefree import _bits, _subsets


def exp_bounds(x):
    """Taylor bounds with geometric control of the positive tail."""
    assert 0 <= x <= 2
    low = sum(x**k / factorial(k) for k in range(13))
    return low, low + x**13 / factorial(13) / (1 - x / 14)


def margins():
    q, d = Q(".694"), Q(".0001")
    low, high = exp_bounds(q)
    assert d * (q*q + (high - 1)**2) < Q(".0002")
    assert 2 / low - 1 + Q(".0008") < 0
    assert (high + exp_bounds(q*d)[1]) / 2 < Q("1.501")
    assert high**2 * q*q * d < Q(".0003")
    assert 2 < low and high < Q("2.002")
    # Single colour. Bound excess in (6) over twice the ideal cost.
    assert (high-2) * Q("1.501") + 2 * Q(".0014") < Q(".007")
    assert 1 / high > Q(".4992")
    assert q - Q(1, 2) - Q(1, 6) - Q(".008") > Q(".01")
    # Both colours. Compare P(W)(1+w(U)-s) to exp(s)(1+q-s).
    assert Q("1.501")**2 < Q("2.254")
    assert Q(".0003") * (1+q+d) + d * exp_bounds(q+d)[1] < Q(".001")
    assert exp_bounds(q+d)[0] * (1-d) - q - d > Q("1.305")
    assert 1 + Q("1.305") - Q("2.255") - Q(".0002") > Q(".04")
    assert (2*q)**7 / factorial(7) / (1 - 2*q/8) < Q(".0024")
    assert high**2 < 5


def columns(graph):
    """Component products without articulation splitting. Invert explicitly."""
    full = (1 << len(graph)) - 1
    odd, h, cols, inv = [0], [1], [{0: 1}], [{0: 1}]
    for s in range(1, full+1):
        b = s & -s
        odd.append(odd[s ^ b] ^ graph[b.bit_length()-1])
        h.append(h[s ^ b] if b & odd[s ^ b] else -h[s ^ b])
        component = todo = b
        while todo:
            i = todo & -todo
            new = odd[i] & s & ~component
            component |= new
            todo = (todo ^ i) | new
        if component != s:
            col = {x | y: a*b for x, a in cols[component].items()
                   for y, b in cols[s ^ component].items()}
        elif h[s] < 0:
            col = {0: 1, s: 1}
        else:
            x = next(x for x in _subsets(s)
                     if x != s and not (x & odd[s ^ x] or (s ^ x) & odd[x]))
            col = {0: 1, x: -h[x], s ^ x: -h[s ^ x], s: 1}
        cols.append(col)
        row = {s: 1}
        for x, c in col.items():
            if x != s:
                for y, v in inv[x].items():
                    row[y] = row.get(y, 0) - c*v
        assert row[0] == h[s]
        assert all(abs(v) <= 1 and not (v and y & odd[s ^ y]) for y, v in row.items())
        inv.append(row)
    return odd, h, cols, inv


def check(graph, left):
    """Check the cost bound before imposing any discrepancy hypothesis."""
    odd, h, cols, inv = columns(graph)
    n = len(graph)
    full = (1 << n) - 1
    lmask = (1 << left) - 1
    ts = [Q(i+1, 3*n) for i in range(n)]
    weight = [prod((ts[i.bit_length()-1] for i in _bits(s)), start=Q(1))
              for s in range(full+1)]
    recovered = [Q(0)] * (full+1)
    for s in range(full+1):
        c = sum(weight[d] * inv[d | s].get(s, 0) for d in range(full+1) if not s & d)
        for j, v in cols[s].items():
            recovered[j] += c * weight[s] * v
        if not s:
            continue
        neighbours = 0
        chosen = 0
        for i in _bits(s):
            neighbours |= graph[i.bit_length()-1]
        for side in (lmask, full ^ lmask):
            if s & side:
                chosen |= (s & side) & -(s & side)
        w = full & ~(s | neighbours)
        baseline = sum(weight[d]*h[d] for d in range(full+1) if not d & ~w)
        cost = sum(weight[d] for d in range(full+1)
                   if not (d & s or s & odd[d]) and d & neighbours)
        assert abs(c - baseline) <= cost
        # Relax to one test per represented colour and allow retained sites.
        u = full & ~odd[chosen]
        assert not w & ~u
        upper = sum(weight[d] for d in range(full+1) if not chosen & odd[d])
        if chosen.bit_count() == 1:
            side = lmask if chosen & lmask else full ^ lmask
            w |= side
        omit = prod(1 + ts[i.bit_length()-1] for i in _bits(w))
        omit *= 1 + sum(ts[i.bit_length()-1] for i in _bits(u & ~w))
        assert cost <= upper - omit
    assert weight == recovered


if __name__ == "__main__":
    margins()
    count = 0
    for a in range(1, 4):
        for b in range(1, 4):
            for edges in range(1 << (a*b)):
                graph = [0] * (a+b)
                for i in range(a):
                    for j in range(b):
                        if edges >> (i*b+j) & 1:
                            graph[i] |= 1 << (j+a)
                            graph[j+a] |= 1 << i
                check(graph, a)
                count += 1
    print("Rational margins and labelled graphs checked:", count)
