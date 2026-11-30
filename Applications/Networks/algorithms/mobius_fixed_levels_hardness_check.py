#!/usr/bin/env python3
"""The bounded hardness gadget of mobius-fixed-levels.md, checked with the exact solver.

Each element of a random poset gets a vertex with floor 0 and a self-loop h(y) = 2y/(1+y), and
each cover relation j > i the arc j -> i with the same map. Every fixed point is a 0/1 vector,
and its support runs exactly over the downsets of the poset.
"""
import itertools
import sys
from fractions import Fraction as F
from random import Random

from max_coupled_networks import INF, Edge, Mobius, Surd
from mobius_fixed_levels import Frame, Network, analyze

H = Mobius.make(2, 0, 1, 1)          # h(x) = 2x / (1 + x)

def random_poset(rng, n):
    # a random DAG on 0..n-1 (i < j may relate), closed transitively; covers drive the edges
    rel = {(i, j) for i in range(n) for j in range(i + 1, n) if rng.random() < 0.35}
    changed = True
    while changed:
        changed = False
        for (a, b), (c, d) in itertools.product(list(rel), list(rel)):
            if b == c and (a, d) not in rel:
                rel.add((a, d)); changed = True
    covers = {(a, b) for (a, b) in rel if not any((a, m) in rel and (m, b) in rel for m in range(n))}
    return rel, covers           # (a, b) means a < b

def downsets(n, rel):
    out = []
    for mask in range(1 << n):
        s = {i for i in range(n) if mask >> i & 1}
        if all(a in s for (a, b) in rel if b in s):
            out.append(s)
    return out

def main():
    rng, bad, total = Random(3), 0, 0
    for trial in range(300):
        n = rng.randint(1, 7)
        rel, covers = random_poset(rng, n)
        edges = [Edge(i, i, H, f"loop{i}") for i in range(n)]
        edges += [Edge(b, a, H, f"{b}>{a}") for (a, b) in covers]   # larger -> smaller
        net = Network([str(i) for i in range(n)], edges, [Surd(F(0))] * n,
                      [Frame(F(0), None) for _ in range(n)])
        st = analyze(net)
        assert st.finite
        points = [st.point_of(d) for d in st.downsets()]
        want = downsets(n, rel)
        got = []
        for p in points:
            if any(v is INF or v not in (Surd(F(0)), Surd(F(1))) for v in p):
                bad += 1; print("non-binary equilibrium", n, covers, p); break
            got.append({i for i, v in enumerate(p) if v == Surd(F(1))})
        if sorted(map(sorted, got)) != sorted(map(sorted, want)):
            bad += 1; print("mismatch", n, covers, len(got), len(want))
        total += len(want)
    print(f"300 random posets, {total} downsets in all: the fixed points are exactly the downsets, all 0/1." if not bad else f"FAILURES: {bad}")
    return bad

sys.exit(1 if main() else 0)
