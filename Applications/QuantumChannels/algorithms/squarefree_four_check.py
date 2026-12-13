"""Check coverage and reconstruct four-terminal certificates directly from Pauli columns.

Pipe the output of squarefree_four --audit into this program. The verifier uses
the supplied cuts, but neither the compressed inverse nor the Newton recurrence.
"""

from functools import cache
from itertools import permutations
import sys

from squarefree import _tables
from squarefree_check import verify
from squarefree_rank3 import bits, subsets


def direct(right, rules, scaled):
    adj = tuple(sum(1 << (i+4) for i, r in enumerate(right) if r >> j & 1)
                for j in range(4)) + right
    _, h, b = _tables(adj)

    @cache
    def column(t):
        if not t:
            return {0: 1}
        component = t & -t
        while True:
            old = component
            for i in bits(component):
                component |= adj[i] & t
            if component == old:
                break
        if component != t:
            return {u | v: a*z for u, a in column(component).items()
                    for v, z in column(t ^ component).items()}
        result = {0: 1, t: 1}
        active = classes = odd = 0
        for i in bits(t & ~15):
            r = adj[i] & t
            if r.bit_count() >= 2:
                active |= r
                classes |= 1 << r
                odd ^= 1 << r
        if not active:
            return result
        for x, y, multiplier in rules[active, classes, odd]:
            side = x
            for i in bits(t & ~15):
                r = adj[i] & t
                selected = x & r if r.bit_count() == 1 else y >> r & 1
                if selected:
                    side |= 1 << i
            assert side not in result
            result[side] = -h[t]*h[side]*multiplier
        return result

    residual = b[::-1]
    terms = []
    for t in range(len(b)-1, 0, -1):
        group = column(t)
        value = residual[t]
        assert value >= 0
        if value:
            terms.append((value, group))
        for u, sign in group.items():
            if u != t:
                residual[u] -= sign*value
    assert residual[0] == 0
    assert [v << len(set(right)) for v in residual] == scaled
    verify(adj, terms)
    return len(residual)


def coverage(templates):
    covered = set()
    for p in permutations(range(4)):
        images = [sum(1 << p[i] for i in bits(r)) for r in range(16)]
        for types in templates:
            covered.update(subsets(sum(1 << images[r] for r in types)))
    counts = [sum(mask.bit_count() == d for mask in covered) for d in range(12)]
    assert counts == [1, 11, 55, 165, 330, 462, 324, 28, 3, 0, 0, 0]
    print("Covered labelled neighbourhood sets by size", counts)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    templates = []
    total = 0
    for line in sys.stdin:
        tag, *data = line.split()
        values = tuple(map(int, data))
        if tag == "G":
            right = values
            rules = {}
        elif tag == "R":
            assert len(values) % 3 == 0
            rules[values[:3]] = [values[i:i+3] for i in range(3, len(values), 3)]
        else:
            assert tag == "C"
            total += direct(right, rules, list(values))
            templates.append(set(right))
    print(f"Matched {total:,} coordinates on {len(templates)} graphs.")
    coverage(templates)


if __name__ == "__main__":
    main()
