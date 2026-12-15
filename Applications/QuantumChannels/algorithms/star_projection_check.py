"""Expand the star projection and compare coefficients and trace with direct division."""

from collections import Counter

from squarefree import _tables
from squarefree_check import blocks, connected
from star_projection import component, isolate, requested


def check(graph):
    odd, h, b = _tables(graph)
    full = len(b)-1
    target = set()
    normalized = set()
    for s in range(full+1):
        out = [i for i in range(len(graph)) if not s >> i & 1]
        degree = {i: (graph[i] & ~s).bit_count() for i in out}
        ok = all(graph[i] & s for i in out) and all(
            sum(degree[j] >= 2 for j in out if (i == j or graph[i] >> j & 1)) <= 1
            for i in out)
        assert ok == requested(graph, s)
        if ok:
            target.add(s)
            if connected(graph, s) or max(degree.values(), default=0) <= 1:
                normalized.add(s)
    events = Counter(graphs=1, isolated=len(target), normalized=len(normalized))
    trace = 0
    for s in target:
        columns = isolate(graph, s, events)
        events["columns"] += len(columns)
        coeff = Counter()
        for p, a in columns:
            assert a and a != p and not (p | a) & ~s
            assert p & odd[a] == a & odd[p] and h[p ^ a] == h[p]*h[a]
            coeff[0] += 1
            coeff[a] -= 1
            if p:
                coeff[p] += 1
                coeff[p ^ a] -= 1
        assert sum(coeff.values()) == 0 and coeff[s] == h[s]
        assert all(t == s or t not in target or not v for t, v in coeff.items())
        if s in normalized:
            trace += len(columns) * b[full ^ s]
            if connected(graph, s):
                val = b[s]
                rest = full ^ s
                while rest:
                    part = component(graph, rest)
                    val *= 2 * 5**(part.bit_count()-1) + 1
                    rest ^= part
                assert b[full] >= val
                rank = sum((row & s).bit_count() for i, row in enumerate(graph)
                           if s >> i & 1)//2 - s.bit_count() + 1
                if rank <= 1:
                    assert len(columns) <= 3
                if rank >= 2:
                    assert b[s] * 243 >= 601 * 3**(s.bit_count()-1)
    assert trace <= b[full] and 1 not in target
    return events


if __name__ == "__main__":
    total = Counter()
    for n in range(4, 11):
        for g in blocks(n):
            total.update(check(g))
        print(n, dict(total), flush=True)
    assert total["graphs"] == 1159
