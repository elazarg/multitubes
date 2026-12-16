"""Check all three-hub masks on labelled subgraphs of K(2,3) exactly."""

from fractions import Fraction as F
from itertools import product
from math import prod

from hubsyndrome_check import components, deletion, passes, subs


def check(edges):
    full = 31
    masks = sorted(set(subs(3)) | set(subs(28)))
    terms = [(-1)**(x.bit_count()+sum(x & e == e for e in edges)) *
             prod(23+i for i in range(5) if not x & (1 << i)) for x in range(full+1)]

    def signed(vertices, flip=0):
        return sum(terms[x]*(-1)**((x & flip).bit_count()) for x in subs(vertices))

    def cost(base, contacts):
        # Direct squarefree reciprocal by convolution over contact subsets.
        poly = {j: sum(terms[j | x] for x in subs(base)) for j in subs(contacts)}
        b = {0: F(1)}
        for j in sorted(poly)[1:]:
            b[j] = -sum(b[j ^ k]*poly[k] for k in subs(j) if k)/poly[0]
        assert min(b.values()) >= 0
        return sum(b.values())*poly[0]/sum(poly.values())

    parts = {v: list(components(edges, v)) for v in range(full+1)}
    connected = [v for v in parts if len(parts[v]) == 1]
    price = {(v, j): cost(v ^ j, j) for v in parts for j in subs(v)}
    assert all(signed(full, s) > 0 for s in parts)
    ratio = {(v, j): F(signed(v, j), signed(v)) for v in parts for j in subs(v)}
    passed = extra = failed = tight = 0
    for a, b, c in product(masks, repeat=3):
        chosen = (a, b, c)
        keep = full
        while remove := deletion(edges, keep, chosen):
            keep ^= remove
        old = passes(connected, keep, a ^ b ^ c, chosen)
        base = full ^ (a | b | c)
        allowance = prod(ratio[full, j] for j in chosen)
        bound = price[full, full ^ base]
        ok = True
        for p in (a & ~(b | c), b & ~(a | c), c & ~(a | b)):
            local = price[base | p, p]/ratio[base | p, p]
            allowance *= local
            for f in parts[base | p]:
                offending = f & p
                if offending.bit_count() > 1:
                    ok = False
                    # Keep just this pair of exclusive contacts.
                    pair = next(x for x in subs(offending) if x.bit_count() == 2
                                and any(y & x == x for y in parts[base | x]))
                    assert price[base | pair, pair] > ratio[base | pair, pair]
        assert bound <= allowance and (ok or not old)
        if ok:
            passed += 1
            extra += int(not old)
            equal = all(sum((j & f).bit_count() for j in chosen) <= 1 for f in parts[full])
            assert (bound == allowance) == equal
            tight += int(equal)
        else:
            failed += 1
    return passed, extra, failed, tight


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    results = [check([e for e, bit in zip((5, 6, 9, 10, 17, 18), bits) if bit])
               for bits in product(range(2), repeat=6)]
    print(*(sum(col) for col in zip(*results)), 'passes, new passes, failures, tight cases')
