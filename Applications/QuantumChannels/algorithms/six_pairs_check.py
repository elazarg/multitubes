"""Check induced blocks on six terminals with pairs and at most one larger site."""

from collections import Counter
from itertools import permutations
from subprocess import run
import sys


PAIRS = [x for x in range(64) if x.bit_count() == 2]


def connected(sites, deleted):
    """Test connectivity after deleting one terminal or one right site."""
    left = 63 & ~(1 << deleted)
    seen = left & -left
    # No surviving site loses all its neighbours after one deletion.
    while True:
        before = seen
        for j, mask in enumerate(sites, 6):
            if j != deleted and mask & seen:
                seen |= mask & left
        if before == seen:
            return seen == left


def representatives(extra):
    # Fix the large neighbourhood, if present. Act on the fifteen pair bits.
    maps = []
    for p in permutations(range(6)):
        def image(mask):
            return sum(1 << p[i] for i in range(6) if mask >> i & 1)

        if image(extra) == extra:
            maps.append([1 << PAIRS.index(image(x)) for x in PAIRS])
    seen = set()
    for mask in range(1 << 15):
        if mask in seen:
            continue
        indices = [i for i in range(15) if mask >> i & 1]
        orbit = {sum(m[i] for i in indices) for m in maps}
        assert min(orbit) == mask and seen.isdisjoint(orbit)
        seen.update(orbit)
        sites = [PAIRS[i] for i in indices] + ([extra] if extra else [])
        if len(sites) > 6 and all(connected(sites, i) for i in range(6 + len(sites))):
            yield sites
    assert len(seen) == 1 << 15


def graph6(sites):
    n = 6 + len(sites)
    bits = ''.join(str(int(i < 6 <= j and (sites[j-6] >> i) & 1))
                   for j in range(n) for i in range(j))
    return chr(n + 63) + ''.join(chr(63 + int(bits[i:i+6].ljust(6, '0'), 2))
                                 for i in range(0, len(bits), 6))


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 3:
        raise SystemExit("Run with assertions and paths to the six-terminal and block checkers.")
    graphs = [g for extra in (0, 7, 15, 31, 63) for g in representatives(extra)]
    data = ''.join(' '.join(map(str, [len(g), *g])) + '\n' for g in graphs)
    rows = run([sys.argv[1]], input=data, text=True, stdout=-1, check=True).stdout.split()
    assert len(rows) == len(graphs) and set(rows) <= {'0', '1'}
    rest = [g for g, ok in zip(graphs, rows) if ok == '0']
    totals, direct = Counter(map(len, graphs)), Counter(map(len, rest))
    print("right sites, blocks, grouped, direct")
    for k in sorted(totals):
        print(k, totals[k], totals[k] - direct[k], direct[k])
    print(len(graphs), "blocks,", len(rest), "for direct reconstruction", flush=True)
    if rest:
        data = ''.join(graph6(g) + '\n' for g in rest)
        result = run([sys.argv[2]], input=data, text=True, stdout=-1, check=True)
        assert int(result.stdout.split()[0]) == len(rest)
        print(result.stdout, end='')
