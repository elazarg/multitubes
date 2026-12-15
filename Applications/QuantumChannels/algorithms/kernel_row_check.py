"""Check simultaneous elimination with arbitrary exterior parity constraints."""

from math import prod

from mixed_colours_check import chars, tables
from squarefree import _bits, _subsets
from squarefree_check import blocks


def verify(graph):
    full = (1 << len(graph))-1
    left = (graph[0] & -graph[0])-1
    odd, h, c = tables(graph)
    rows = bounds = coupled = circuits = 0
    for side in (left, full ^ left):
        for x in _subsets(side):
            if x.bit_count() % 2 == 0:
                continue
            other = full ^ side
            allowed = [y for y in _subsets(other) if h[x | y]]
            parts = [s for s in allowed if s.bit_count() % 2 and
                     all((s & y) in (0, s) for y in allowed)]
            if not parts:
                continue
            free = [s for s in parts if s.bit_count() == 1]
            choices = {sum(parts), *parts}
            if free:
                choices.add(sum(free))
            for j in choices:
                kernel = [y for y in allowed if not y & j]
                base = full ^ x ^ j
                rows += 1
                coupled += int(any(odd[i] & x for y in kernel for i in _bits(y)))
                words = [0, *kernel]
                sites = [0, *(f for f in allowed if not f & ~j)]
                factors = {s: prod(1+(graph[i.bit_length()-1] & ~x).bit_count()
                                   for i in _bits(s))-2 for s in parts if s & j}
                circuits += int(any(s.bit_count() > 1 for s in factors))
                assert len(sites)*len(words) == len(allowed)+1
                den = len(sites)*len(words)
                total = {(f, y): 0 for f in sites for y in words}
                for beta in [(1,)*len(kernel), *chars(kernel)]:
                    signs = dict(zip(words, (1, *beta), strict=True))
                    m = sum(signs[y]*h[y]*c[base ^ y] for y in words)
                    assert m >= 0
                    for t in sites[1:]:
                        neg = [f for f in sites if (f & t).bit_count() % 2]
                        amount = sum(signs[y]*h[x | f | y]*c[full ^ x ^ f ^ y]
                                     for f in neg for y in words)
                        cost = 0
                        if min(factors.values()) >= 0:
                            cost = sum(prod(v for s, v in factors.items() if not s & f)
                                       for f in neg)
                        assert amount >= m*cost
                        bounds += 1
                        for f, y in total:
                            total[f, y] -= 2*amount*signs[y]*(-1)**(t & f).bit_count()
                for f, y in total:
                    if f:
                        assert total[f, y] == den*h[x | f | y]*c[full ^ x ^ f ^ y]
                    else:
                        mass = sum(h[u]*c[full ^ x ^ y ^ u] for u in sites)
                        assert mass >= 0
                        assert total[f, y] == den*h[x | y]*(c[full ^ x ^ y]-mass)
    return rows, bounds, coupled, circuits


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for n in range(4, 11):
        results = [verify(g) for g in blocks(n)]
        print(n, *(sum(col) for col in zip(*results)), flush=True)
