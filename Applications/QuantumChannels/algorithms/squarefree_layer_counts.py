"""Independent orbit counts for the five-terminal certificate search."""

from collections import Counter
from itertools import permutations


def cycles(p):
    """Partition a permutation written in image order into cycles."""
    unseen = set(range(len(p)))
    while unseen:
        cur = min(unseen)
        cycle = []
        while cur in unseen:
            unseen.remove(cur)
            cycle.append(cur)
            cur = p[cur]
        yield cycle


def fixed(p, pair_cap=2):
    """Count fixed families by right sites and types, requiring terminal degree >= 2."""
    masks = [m for m in range(32) if m.bit_count() >= 2]
    images = [masks.index(sum(1 << p[i] for i in range(5) if m >> i & 1)) for m in masks]
    table = Counter({(0, 0, (0,)*5): 1})
    for cycle in cycles(images):
        inc = [sum(masks[r] >> i & 1 for r in cycle) for i in range(5)]
        nxt = table.copy()
        for (k, s, degree), count in table.items():
            for j in range(1, 1 + (pair_cap if masks[cycle[0]].bit_count() == 2 else 2)):
                d = tuple(min(2, a+j*b) for a, b in zip(degree, inc))
                nxt[k+j*len(cycle), s+len(cycle), d] += count
        table = nxt
    return Counter({(k, s): v for (k, s, d), v in table.items() if min(d) == 2})


def counts(pair_cap=2):
    """Average over the seven conjugacy classes of S5."""
    values = {}
    total = Counter()
    for p in permutations(range(5)):
        name = tuple(sorted(map(len, cycles(p))))
        if name not in values:
            values[name] = fixed(p, pair_cap)
        total.update(values[name])
    assert len(values) == 7 and all(v % 120 == 0 for v in total.values())
    return {key: v//120 for key, v in total.items()}


if __name__ == "__main__":
    values = counts()
    for k in range(8, 11):
        for s in range(6, k+1):
            print(k, s, values[k, s])
    print("All capped families with terminal degree >= 2:", sum(values.values()))
    print("Distinct types above ten:", sum(values[k, k] for k in range(11, 27)))
