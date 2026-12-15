"""Invert the two-unit columns on four-mark replicas and zero patterns with two hubs."""

from collections import Counter
from functools import cache
from itertools import combinations

from reconnecting_paths_check import components
from squarefree import _bits, _subsets, _tables
from squarefree_check import blocks


def adj(graph, bit):
    return graph[bit.bit_length()-1]


def classify(graph, s, marks, kinds):
    """Remove cycles on individual marks, then suppress unmarked chains."""
    if not s & marks:
        return ()
    if (s & marks).bit_count() == 2:
        parts = [next(t for t in components(graph, s) if t & marks)]
    else:
        parts = [t for t in components(graph, s) if t & marks]
    out = []
    for t in parts:
        for i in _bits(t & marks):
            for x in components(graph, t ^ i):
                if not x & marks:
                    t ^= x
        ends = list(_bits(t & marks))
        forks = [i for i in ends if (adj(graph, i) & t).bit_count() == 3]
        if len(ends) == 2 or len(forks) in (1, 3):
            out.append(t)
            continue

        # Record the chains between marks by their ends, multiplicity and parity.
        chains = {i | j: [0] for i, j in combinations(ends, 2) if adj(graph, i) & j}
        for x in components(graph, t & ~marks):
            pair = sum(i for i in ends if adj(graph, i) & x)
            assert pair.bit_count() == 2
            chains.setdefault(pair, []).append(x)
        if len(forks) == 2 or len(chains) == 4:
            kinds.add("two forks" if len(forks) == 2 else "double")
            out.extend(pair | xs[0] for pair, xs in chains.items() if len(xs) == 1)
            assert len(out) == 2
        else:
            assert len(chains) == 6
            even = [pair for pair, (x,) in chains.items() if x.bit_count() % 2]
            matching = next(((a, b) for a, b in combinations(even, 2) if not a & b), None)
            if matching is None:
                kinds.add("triangle")
                center = t & marks
                for pair in even:
                    center &= ~pair
                assert center.bit_count() == 1
                out.append((t & marks) | sum(x for pair, (x,) in chains.items() if pair & center))
            else:
                kinds.add("matching")
                out.extend(pair | chains[pair][0] for pair in matching)
    return tuple(sorted(out))


def multiply(a, b):
    return {x | y: v*w for x, v in a.items() for y, w in b.items()}


def column(graph, s, units):
    """Build the joined column directly in the stabilizer basis."""
    rest = s
    data = []
    for unit in units:
        rest ^= unit
        data.append(({0: 1}, {unit: 1}))
    ordinary = {0: 1}
    links = 0
    for part in components(graph, rest):
        ends = [i for i, unit in enumerate(units) for b in _bits(unit)
                for _ in _bits(adj(graph, b) & part)]
        factor = {b: 1 for b in _bits(part)}
        if not ends:
            factor[0] = max(1, part.bit_count()-1)
            factor[part] = 1
            ordinary = multiply(ordinary, factor)
            continue
        assert len(ends) == 2
        if ends[0] != ends[1]:
            links |= part
            continue
        i = ends[0]
        if len(units) == 1 and sum(bool(adj(graph, b) & part) for b in _bits(units[0])) == 2:
            links |= part
            continue
        factor[0] = part.bit_count()
        a, b = data[i]
        data[i] = multiply(a, factor), multiply(b, {0: 1, part: 1})

    if not units:
        return ordinary
    a, b = data[0]
    factor = {x: 1 for x in _bits(links)}
    if len(data) == 1:
        if links:
            factor[0] = links.bit_count()
            a = multiply(a, factor)
            b = multiply(b, {0: 1, links: 1})
        return multiply(ordinary, a | b)
    c, d = data[1]
    factor[0] = 1 + links.bit_count()
    top = multiply(multiply(b, d), {links: 1})
    return multiply(ordinary, multiply(multiply(a, c), factor) |
                    multiply(a, d) | multiply(b, c) | top)


def check(graph, odd, signs, marks, hubs):
    full = len(signs) - 1
    kinds = set()
    assigned = {}
    for s in range(full + 1):
        if s & (odd[s] ^ marks):
            continue
        if marks:
            assigned[s] = classify(graph, s, marks, kinds)
        else:
            assigned[s] = tuple(bit for bit in hubs if bit & s)
    if marks:
        pairs = {key[0] for key in assigned.values() if key and
                 (key[0] & marks).bit_count() == 2}
        groups = {(a, b) for a, b in combinations(sorted(pairs), 2) if not a & b}
        groups.update(key for key in assigned.values() if len(key) == 1 and
                      key[0] & marks == marks)
    else:
        groups = {hubs}

    def row(inputs):
        @cache
        def inverse(v):
            if not v:
                return 1
            return -sum(signs[t]*inverse(v ^ t) for t in _subsets(v) if t in inputs)
        return {s: inverse(full ^ s) for s in inputs}

    target = row(assigned)
    for group in groups:
        support = sum(group)
        inputs = {s for s, key in assigned.items() if s & support == sum(key)
                  and all(b in group for b in key)}
        values = row(inputs)
        for s, v in values.items():
            target[s] -= v
        for s in sorted(values, reverse=True):
            weight = values[s]
            assert weight >= 0, (graph, marks, group, s, weight)
            if weight:
                for t, v in column(graph, s, assigned[s]).items():
                    values[t] -= weight*v
        assert not any(values.values())
    assert not any(target.values()), (graph, marks, target)
    return len(groups), kinds


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for n in range(6, 11):
        counts = Counter()
        for graph in blocks(n):
            hubs = tuple(1 << i for i, v in enumerate(graph) if v.bit_count() > 3)
            if len(hubs) == 2:
                check(graph, *_tables(graph)[:2], 0, hubs)
                counts["hubs"] += 1
            if hubs:
                continue
            cubic = [1 << i for i, v in enumerate(graph) if v.bit_count() == 3]
            odd, signs, _ = _tables(graph)
            for marks in combinations(cubic, 4):
                size, kinds = check(graph, odd, signs, sum(marks), hubs)
                counts["marks"] += 1
                counts["groups"] += size
                counts.update(kinds)
        print(n, counts, flush=True)


if __name__ == "__main__":
    main()
