"""Count and verify the six-by-seven graphs for the thirteen-site theorem."""

from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import permutations
from math import factorial
import re
import subprocess

from squarefree_layer_counts import cycles


def partitions(mask):
    """Partitions in order of least member of each part."""
    if not mask:
        yield ()
        return
    rest = mask & (mask - 1)
    subset = rest
    while True:
        for parts in partitions(subset):
            yield (mask ^ subset,) + parts
        if not subset:
            break
        subset = (subset - 1) & rest


def fixed(p, distinct):
    """Connected fixed multisets with minimum degree two, by partition inversion."""
    masks = [x for x in range(64) if x.bit_count() >= 2]
    images = [masks.index(sum(1 << p[i] for i in range(6) if x >> i & 1)) for x in masks]
    orbits = [[masks[j] for j in orbit] for orbit in cycles(images) if len(orbit) <= 7]
    total = 0
    for parts in partitions(63):
        if min(part.bit_count() for part in parts) < 2:
            continue
        table = Counter({(0, 0, 0): 1})
        for orbit in orbits:
            if not all(any(x & part == x for part in parts) for x in orbit):
                continue
            once = twice = 0
            for x in orbit:
                twice |= once & x
                once |= x
            nxt = table.copy()
            for (size, seen, repeated), count in table.items():
                for j in range(1, (7 - size) // len(orbit) + 1):
                    high = repeated | (seen & once) | (twice if j == 1 else once)
                    nxt[size + j * len(orbit), seen | once, high] += count
                    if distinct:
                        break
            table = nxt
        k = len(parts) - 1
        total += (-1)**k * factorial(k) * table[7, 63, 63]
    return total


def count(distinct):
    """Average the connected fixed counts over the eleven cycle types of S6."""
    cache = {}
    total = 0
    for p in permutations(range(6)):
        key = tuple(sorted(map(len, cycles(p))))
        if key not in cache:
            cache[key] = fixed(p, distinct)
        total += cache[key]
    assert len(cache) == 11 and total % factorial(6) == 0
    return total // factorial(6)


def verify(binary, rows, audit=False):
    option = '--audit-six' if audit else '--six'
    result = subprocess.run([binary, option], input=b''.join(rows), stdout=subprocess.PIPE,
                            check=True)
    match = re.fullmatch(rb'(\d+) certificates, (\d+) with additional columns, 0 reordered\n',
                         result.stdout)
    assert match and int(match[1]) == len(rows)
    return int(match[2])


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('binary', nargs='?', help='squarefree_blocks compiled with -DSIX_TERMINALS')
    parser.add_argument('--jobs', type=int, default=1)
    parser.add_argument('--genbg', default='nauty-genbg')
    args = parser.parse_args()
    n, d = count(False), count(True)
    assert (n, d) == (706201, 354375)
    print(f'{n} connected families, {d} with distinct neighbourhoods', flush=True)
    if not args.binary:
        return

    def generate(flags):
        return subprocess.check_output([args.genbg, flags, '6', '7']).splitlines(keepends=True)

    distinct = generate('-qcd2z')
    seen = set(distinct)
    assert len(distinct) == len(seen) == d
    all_rows = generate('-qcd2')
    assert len(all_rows) == len(set(all_rows)) == n and seen <= set(all_rows)
    repeated = [row for row in all_rows if row not in seen]
    for rows in (distinct, repeated):
        verify(args.binary, rows[:64], audit=True)
        batches = (rows[i:i+5000] for i in range(0, len(rows), 5000))
        with ThreadPoolExecutor(args.jobs) as pool:
            extra = sum(pool.map(lambda batch: verify(args.binary, batch), batches))
        print(f'{len(rows)} verified, {extra} with additional columns', flush=True)


if __name__ == '__main__':
    main()
