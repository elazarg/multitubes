"""Integer certificates for the three-hub column and inversion tests for zero patterns."""

from collections import Counter
from itertools import combinations

from reconnecting_paths_check import components, zero_pattern
from squarefree import _bits
from squarefree_check import blocks
from three_families_check import adj, column, multiply


# For each subgroup, give the generating masks and (character mask, weight times 8).
CERTIFICATES = (
    (
        ([1, 2, 4, 8, 32, 128], [
            (7, 1), (11, 1), (13, 1), (15, 1), (35, 1), (38, 1),
            (39, 1), (41, 1), (42, 1), (43, 2), (45, 1), (46, 1),
            (47, 1), (133, 1), (134, 1), (135, 1), (137, 1), (138, 1),
            (139, 1), (140, 1), (141, 2), (142, 1), (143, 2), (161, 1),
            (162, 1), (163, 1), (164, 1), (165, 1), (166, 2), (167, 2),
            (168, 1), (169, 2), (170, 2), (171, 3), (172, 2), (173, 2),
            (174, 2), (175, 3),
        ]),
        ([2, 8, 37, 64, 128], [
            (67, 2), (73, 2), (74, 2), (75, 2), (193, 2), (194, 2),
            (195, 2), (200, 2), (201, 2), (202, 2), (203, 4),
        ]),
        ([4, 8, 32, 131, 256], [
            (44, 2), (261, 2), (265, 2), (268, 2), (269, 2), (289, 2),
            (292, 2), (293, 2), (296, 2), (297, 2), (300, 4), (301, 4),
        ]),
        ([1, 14, 16, 32, 128], [
            (19, 2), (49, 2), (50, 2), (51, 2), (147, 2), (177, 2),
            (178, 2), (179, 2),
        ]),
        ([16, 64, 175, 256], [
            (81, 4), (273, 4), (321, 4), (336, 4), (337, 8),
        ]),
        ([16, 47, 64, 128], [
            (145, 4), (209, 4),
        ]),
    ),
    (
        ([2, 4, 8, 32, 128], [
            (38, 2), (42, 2), (44, 2), (46, 2), (134, 2), (138, 2),
            (140, 2), (142, 2), (162, 2), (164, 2), (166, 4), (168, 2),
            (170, 4), (172, 4), (174, 6),
        ]),
        ([1, 16, 64, 256], [
            (81, 4), (273, 4), (336, 4), (337, 4),
        ]),
        ([2, 8, 64, 128], [
            (194, 4), (202, 4),
        ]),
        ([8, 36, 65, 256], [
            (13, 4), (261, 4), (265, 4), (269, 4),
        ]),
        ([8, 64, 130, 257], [
            (67, 4), (75, 4),
        ]),
        ([4, 8, 32, 256], [
            (268, 4), (292, 4), (296, 4), (300, 4),
        ]),
        ([8, 36, 130, 321], [
            (7, 4), (11, 4),
        ]),
        ([14, 16, 32, 128], [
            (50, 4), (146, 4), (176, 4), (178, 4),
        ]),
        ([1, 8, 64, 256], [
            (73, 4), (321, 4), (329, 8),
        ]),
        ([16, 174, 321], [
            (19, 8),
        ]),
    ),
)


def check_certificate(mixed):
    """The two sides on each pair together give a sufficient commutation check."""
    target = Counter({0: 1, 511: -1})
    sides = []
    for i, x in enumerate((1, 2, 4)):
        pair = 7 ^ x
        u, v = 8 << (2*i), 16 << (2*i)
        left = u | (pair & (6 if mixed else 7))
        right = (pair | u | v) ^ left
        sides.append((left, right))
        target[x] -= 1
        target[pair | u | v] += 1
        for a in (u, v):
            for b in (x, 8 << (2*((i+1) % 3)), 16 << (2*((i+1) % 3))):
                target[0] += 1
                target[a] -= 1
                target[b] -= 1
                target[a | b] += 1
    total = Counter()
    count = 0
    for generators, terms in CERTIFICATES[mixed]:
        group = {0}
        for g in generators:
            assert 0 < g < 512 and g not in group
            group.update([s ^ g for s in group])
        for left, right in sides:
            combined = left | right
            labels = {s & combined for s in group}
            assert (all(not s & left for s in labels) or
                    all(not s & right for s in labels) or
                    labels <= {0, left, right, combined})
        for character, weight in terms:
            assert isinstance(weight, int) and weight > 0
            for s in group:
                total[s] += weight * (-1) ** (s & character).bit_count()
            count += 1
    assert all(total[s] == 8*target[s] for s in range(512))
    return count


def add_product(out, *factors):
    term = {0: 1}
    for factor in factors:
        term = multiply(term, factor)
    out.update(term)


def three_column(graph, s, hubs, kinds):
    """Evaluate the three-hub column including direct edges and attached cycles."""
    ordinary = {0: 1}
    constants = [{0: 1} for _ in hubs]
    selected = [{b: 1} for b in hubs]
    links = [0, 0, 0]
    mult = [int(bool(adj(graph, hubs[i-2]) & hubs[i-1])) for i in range(3)]
    for part in components(graph, s ^ sum(hubs)):
        ends = [i for i, h in enumerate(hubs) for _ in _bits(adj(graph, h) & part)]
        factor = {b: 1 for b in _bits(part)}
        if not ends:
            factor[0] = max(1, part.bit_count()-1)
            factor[part] = 1
            ordinary = multiply(ordinary, factor)
        elif ends[0] == ends[1]:
            i = ends[0]
            factor[0] = part.bit_count()
            constants[i] = multiply(constants[i], factor)
            selected[i] = multiply(selected[i], {0: 1, part: 1})
        else:
            i = 3 - sum(ends)
            links[i] |= part
            mult[i] += 1
    assert len({n % 2 for n in mult}) == 1
    kinds.add("odd" if mult[0] % 2 else f"even{sum(n > 0 for n in mult)}")
    out = Counter()
    sums = [{0: w.bit_count(), **{b: 1 for b in _bits(w)}} for w in links]
    add_product(out, *selected, {sum(links): 1})
    add_product(out, *constants, {0: 1 + mult[0] % 2})
    for i in range(3):
        j, k = i-2, i-1
        add_product(out, selected[i], constants[j], constants[k])
        add_product(out, *constants, sums[i])
        if not mult[0] % 2:
            add_product(out, selected[j], selected[k], constants[i], {links[i]: 1})
            add_product(out, selected[i], constants[j], constants[k], sums[i])
            add_product(out, *constants, sums[i], sums[j])
    return multiply(out, ordinary)


def check(graph, hubs):
    poly, c, _ = zero_pattern(graph)
    full = len(poly)-1
    row = {t: c[full ^ t] for t in poly if poly[t]}
    kinds = set()
    for s in reversed(row):
        inside = [b for b in hubs if s & b]
        weight = row[s]
        assert weight >= 0, (graph, hubs, s, weight)
        if weight:
            col = (three_column(graph, s, hubs, kinds) if len(inside) == 3
                   else column(graph, s, inside))
            for t, v in col.items():
                row[t] -= weight*v
    assert not any(row.values())
    return kinds


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    print("Terms", check_certificate(False), check_certificate(True))
    for n in range(6, 11):
        counts = Counter()
        for graph in blocks(n):
            high = [1 << i for i, v in enumerate(graph) if v.bit_count() > 3]
            if len(high) == 3:
                counts["three"] += 1
                counts.update(check(graph, high))
            elif n <= 8 and len(high) < 3:
                rest = [1 << i for i, v in enumerate(graph) if v.bit_count() <= 3]
                for extra in combinations(rest, 3-len(high)):
                    counts["extra"] += 1
                    counts.update(check(graph, high + list(extra)))
        print(n, counts, flush=True)


if __name__ == "__main__":
    main()
