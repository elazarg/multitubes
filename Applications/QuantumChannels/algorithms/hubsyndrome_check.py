"""Exact one-copy scalar bounds after binary-mask deletions."""

from fractions import Fraction as F
from itertools import product
from math import prod

from hubxor_check import ratios


def subs(mask):
    x = mask
    while True:
        yield x
        if not x:
            break
        x = (x-1) & mask


def components(edges, keep):
    while keep:
        part = keep & -keep
        old = 0
        while part != old:
            old = part
            for e in edges:
                if e & part and e & keep == e:
                    part |= e
        yield part
        keep ^= part


def squarefree_cost(edges, t):
    pol = {j: 0 for j in subs(t)}
    for x in range(16):
        p = x.bit_count()+sum(x & e == e for e in edges)
        pol[x & t] += (-1)**p * prod(23+i for i in range(4) if not (1 << i) & x)
    b = {0: F(1)}
    for j in sorted(pol)[1:]:
        b[j] = -sum(b[j ^ k]*pol[k] for k in subs(j) if k)/pol[0]
    assert min(b.values()) >= 0
    return sum(b.values()), F(sum(pol.values()), pol[0])


def passes(connected, keep, t, masks):
    for w in connected:
        j = w & t
        if not j or w & keep != w:
            continue
        for s in subs(w ^ j):
            if all(((j | s) & m).bit_count() % 2 == 0 for m in masks):
                return False
    return True


def deletion(edges, keep, masks):
    for f in components(edges, keep):
        for i, m in enumerate(masks):
            if not m & f:
                continue
            space = {0}
            for j, d in enumerate(masks):
                if i != j:
                    space |= {x ^ (f & d) for x in space}
            if m & f in space:
                return m & f
    return 0


def check(edges):
    tab = [ratios(edges, keep) for keep in range(16)]
    cost = [squarefree_cost(edges, t) for t in range(16)]
    connected = [w for w in range(1, 16) if len(list(components(edges, w))) == 1]
    direct = extra = reductions = 0
    for masks in product((0, 1, 2, 3, 4, 8, 12), repeat=3):
        t = masks[0] ^ masks[1] ^ masks[2]
        keep = 15
        initial = passes(connected, keep, t, masks)
        while remove := deletion(edges, keep, masks):
            keep ^= remove
            reductions += 1
        if not passes(connected, keep, t, masks):
            continue
        direct += int(initial)
        extra += int(not initial)
        q, a = cost[t]
        # Square both sides to handle the half power in the common factor.
        lhs = (q/a)**2 * prod(tab[15 ^ t][m] for m in masks)
        rhs = prod(tab[15][m] for m in masks)**2
        assert lhs <= rhs
        tight = all(sum((f & m).bit_count() for m in masks) <= 1
                    for f in components(edges, 15))
        assert (lhs == rhs) == tight
    return direct, extra, reductions


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    counts = [check([e for e, taken in zip((5, 9, 6, 10), bits) if taken])
              for bits in product(range(2), repeat=4)]
    print(*(sum(col) for col in zip(*counts)), 'direct passes, additional passes, deletions')
