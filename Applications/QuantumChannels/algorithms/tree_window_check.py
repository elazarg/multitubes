"""Check the directed certificate, all connected-set sums and interval examples."""

from fractions import Fraction as Q
from itertools import combinations
from math import prod
from random import Random

from graph_ppt import ppt
from tree_window import certificate, interval


def components(g, mask):
    while mask:
        reached = pending = mask & -mask
        while pending:
            bit = pending & -pending
            new = g[bit.bit_length()-1] & mask & ~reached
            reached |= new
            pending = (pending ^ bit) | new
        yield reached
        mask ^= reached


def check(g, levels, depth, answer):
    safe, messages = answer
    assert all(Q(0) <= v < 1 for v in messages.values())
    for (i, j), x in messages.items():
        assert safe[i] * prod((1+y)/(1-y) for (k, u), y in messages.items()
                              if u == i and k != j) <= x
    assert all(0 <= a <= b <= a + Q(36, depth**2) for a, b in zip(safe, levels, strict=True))
    n = len(g)
    full = (1 << n) - 1
    weights = [prod((safe[i] for i in range(n) if s >> i & 1), start=Q(1))
               for s in range(full + 1)]
    parts = [list(components(g, s)) for s in range(full + 1)]
    sums = [(-1)**len(parts[s]) * w for s, w in enumerate(weights)]
    for i in range(n):
        for s in range(full + 1):
            if s >> i & 1:
                sums[s] += sums[s ^ (1 << i)]
    assert min(sums) > 0
    recovered = [Q(0)] * (full + 1)
    for s, blocks in enumerate(parts):
        free = full ^ s
        for i in range(n):
            if s >> i & 1:
                free &= ~g[i]
        coeff = weights[s] * sums[free]
        terms = [0]
        for c in blocks:
            terms += [u | c for u in terms]
        for u in terms:
            recovered[u] += coeff
    assert recovered == weights


def main():
    rng = Random(7852)
    count = 0
    for n in range(2, 9):
        for _ in range(20):
            edges = [(i, j) for i, j in combinations(range(n), 2) if rng.random() < 0.35]
            g = [0] * n
            for i, j in edges:
                g[i] |= 1 << j
                g[j] |= 1 << i
            p = [Q(rng.randrange(9), 80) for i in range(n)]
            result = certificate(p, edges, 2)
            if result is not None:
                check(g, p, 2, result)
                count += 1
    print("Verified complete product expansions and directed bounds:", count)
    assert count >= 100
    for h in (8, 16, 32):
        n = 2*h + 2
        edges = [(i, (i+1) % n) for i in range(n)]
        a, b = interval(n, edges, h, bits=12)
        # Round outwards for an independent exact PPT check.
        small = Q((a * 10**6).__floor__(), 10**6)
        assert ppt([small]*n, edges) and not ppt([b]*n, edges)
        assert b - a <= Q(36, h*h) + Q(1, 4096)
        print(f"C{n}: [{float(a):.10f}, {float(b):.10f}]")
        try:
            interval(n, edges, h+1)
        except ValueError:
            pass
        else:
            raise AssertionError("A ball containing a cycle was accepted.")


if __name__ == "__main__":
    main()
