"""Check compressed PPT profiles against exact tables and large low-rank examples."""

from fractions import Fraction
from itertools import combinations
from random import Random

from graph_ppt import ppt
from parity_profile import profile
from ppt_boundary import profile as dense_profile


def _support(k, interior, edges, forced):
    """Compute the union of the projected incidence spans directly."""
    positive = {k + i for i, level in enumerate(interior) if level}
    neighbors = [set() for _ in range(k + len(interior))]
    for i, j in edges:
        neighbors[i].add(j)
        neighbors[j].add(i)
    support = set()
    remaining = positive.copy()
    while remaining:
        component = [remaining.pop()]
        span = {0}
        for vertex in component:
            new = neighbors[vertex] & remaining
            component.extend(new)
            remaining -= new
            row = sum(1 << terminal for terminal in neighbors[vertex]
                      if terminal < k and not forced & (1 << terminal))
            span |= {mask ^ row for mask in span}
        support |= span
    return support - {0}


def check_small():
    """Compare compressed tables, decompositions, gluing and witnesses on small inputs."""
    rng = Random(82941)
    values = (0, Fraction(1, 8), Fraction(1, 5), Fraction(1, 3), Fraction(1, 2), 1)
    full = 0
    for _ in range(250):
        k, a, b = (rng.randrange(5) for _ in range(3))
        split = k + a
        color = [rng.randrange(2) for _ in range(split + b)]
        left_edges, right_edges, edges = [], [], []
        for i, j in combinations(range(split + b), 2):
            if color[i] == color[j] or rng.randrange(2) or k <= i < split <= j:
                continue
            edges.append((i, j))
            if j < split:
                left_edges.append((i, j))
            if j < k or j >= split:
                right_edges.append((i if i < k else i - a, j if j < k else j - a))
        interior = [rng.choice(values) for _ in range(a + b)]
        dense = dense_profile(k, interior, edges)
        compact = profile(k, interior, edges)
        assert (dense is None) == (compact is None)
        if compact is None:
            continue
        mask = (1 << k) - 1
        assert compact.restrict(mask) == dense
        assert tuple(compact.ratio(subset) for subset in range(mask + 1)) == dense.ratios
        support = _support(k, interior, edges, compact.forced_zero)
        assert {s for s, _ in compact.factors} == support
        assert all(base > 1 for _, base in compact.factors)
        left = profile(k, interior[:a], left_edges)
        right = profile(k, interior[a:], right_edges)
        assert left is not None and right is not None
        glued = left * right
        assert glued.restrict(mask) == dense
        assert glued.distinguish(compact) is None
        probe = left.distinguish(right)
        if probe is not None:
            assert left.accepts(probe) != right.accepts(probe)
            witness = left.distinguishing_mask(right)
            for bit in range(k):
                if witness & (1 << bit):
                    child = witness ^ (1 << bit)
                    assert left.restrict(child) == right.restrict(child)
        else:
            assert left.restrict(mask) == right.restrict(mask)
        for _ in range(3):
            settings = [rng.choice(values) for _ in range(k)]
            assert compact.accepts(settings) == dense.accepts(settings)
        full += 1
    print(f"Compared 250 small inputs, including {full} passing profiles and their gluings.")


def check_large():
    """Exercise a 72-port rank-two interior and witnesses supported on few terminals."""
    k = 72
    rows = tuple(sum(1 << j for j in range(parity, k, 2)) for parity in range(2))
    edges = [(i, k + i % 2) for i in range(k)] + [(k, k + 1)]
    levels = (Fraction(1, 5),) * 2
    compact = profile(k, levels, edges)
    assert compact is not None and compact.power == 2
    assert {s for s, _ in compact.factors} == {*rows, rows[0] | rows[1]}
    for t in (Fraction(1, 1000), Fraction(1, 10), Fraction(1, 2)):
        assert compact.accepts([t] * k) == ppt((*([t] * k), *levels), edges)

    # A long interior needs a two-dimensional boundary even with 72 terminals.
    path = [(i, i + 1) for i in range(k, k + 199)]
    path += [(j, k if j % 2 else k + 199) for j in range(k)]
    chain = profile(k, [Fraction(1, 10)] * 200, path)
    assert chain is not None and len(chain.factors) == 3
    for t in (Fraction(1, 1000), Fraction(1, 2)):
        assert chain.accepts([t] * k) == ppt([t] * k + [Fraction(1, 10)] * 200, path)
    small = dense_profile(2, levels, ((0, 2), (1, 3), (2, 3)))
    assert compact.restrict((1 << 70) | (1 << 71)) == small
    assert compact.ratio((1 << 23) | (1 << 61) | (1 << 62)) == small.ratios[1]

    forced = profile(k, (1,), ((70, k),))
    assert forced is not None
    glued = compact * forced
    direct = profile(k, (*levels, 1), (*edges, (70, k + 2)))
    assert direct is not None and glued.distinguish(direct) is None
    assert set(s for s, _ in glued.factors) == {
        rows[0] ^ (1 << 70), rows[1], (rows[0] | rows[1]) ^ (1 << 70)
    }
    probe = compact.distinguish(glued)
    assert probe is not None and sum(t > 0 for t in probe) == 1
    assert compact.accepts(probe) and not glued.accepts(probe)

    small_edges = ((0, 2), (1, 3), (2, 3))
    rank_two = profile(2, levels, small_edges)
    singular = profile(2, (1,), ((0, 2),))
    assert rank_two is not None and singular is not None
    rank_one = profile(2, (*levels, 1), (*small_edges, (0, 4)))
    assert rank_one is not None
    merged = rank_two * singular
    assert merged.power == 2 and len(rank_one.factors) == 1
    assert merged.distinguish(rank_one) is None
    # Replace the free singleton by its equivalent one-edge, rank-one interior.
    simple = profile(2, (1, Fraction(3, 10)), ((0, 2), (1, 3)))
    assert simple.power == 1 and simple.distinguish(merged) is None

    masks = range(1, 16)
    edges = [(j, k + s - 1) for s in masks for j in range(k) if s & (1 << (j % 4))]
    left = profile(k, [Fraction(3, 5)] * 15, edges)
    right = profile(k, [Fraction(1, 3) if s.bit_count() % 2 else Fraction(7, 9)
                        for s in masks], edges)
    assert left is not None and right is not None
    mask = left.distinguishing_mask(right)
    assert mask.bit_count() == 4
    probe = left.distinguish(right)
    assert probe is not None and left.accepts(probe) != right.accepts(probe)
    print("Verified 72-terminal examples with rank-two components and a four-terminal witness.")


if __name__ == "__main__":
    check_small()
    check_large()
