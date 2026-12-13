"""Enumerate capped right families on five terminals and check their certificates."""

from array import array
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations, permutations
from math import comb
from subprocess import run
import sys

from squarefree_layer_counts import counts
from squarefree_triples import incidence


def images(types):
    """Tabulate the action of S5 on the two halves of a type mask."""
    for p in permutations(range(5)):
        bits = []
        for m in types:
            mapped = sum(1 << p[i] for i in range(5) if m >> i & 1)
            bits.append(1 << types.index(mapped))

        def table(b):
            out = array("I", [0])
            for x in b:
                out.extend([y | x for y in out])
            return out

        yield table(bits[:13]), table(bits[13:])


def representatives(k, size, maps):
    """First minimize the type set, then the doubled types under its stabilizer."""
    types = [m for m in range(32) if m.bit_count() >= 2]
    total = 0
    for chosen in combinations(range(26), size):
        mask = sum(1 << j for j in chosen)
        low, high = mask & 8191, mask >> 13
        stabilizer = []
        for a, b in maps:
            other = a[low] | b[high]
            if other < mask:
                break
            if other == mask:
                stabilizer.append((a, b))
        else:
            for twice in combinations(chosen, k-size):
                extra = sum(1 << j for j in twice)
                orbit = {a[extra & 8191] | b[extra >> 13] for a, b in stabilizer}
                if min(orbit) != extra:
                    continue
                total += (120 // len(stabilizer)) * len(orbit)
                family = sorted(types[i] for i in chosen + twice)
                if any(sum(m >> i & 1 for m in family) < 2 for i in range(5)):
                    continue
                yield family
    assert total == comb(26, size) * comb(size, k-size)


def audit(families):
    """Repeat the group checks and use direct convolution for 64 adjacent graphs."""
    data = b"".join(incidence(f) for f in families[:64])
    result = run([sys.argv[1], "--audit-five"], input=data, stdout=-1, check=True)
    assert int(result.stdout.split()[0]) == 64


def verify(batch):
    """Verify a batch in a fresh process. All assertions in the checker must hold."""
    data = b"".join(incidence(f) for f in batch)
    result = run([sys.argv[1], "--five"], input=data, stdout=-1, check=True)
    count = int(result.stdout.split()[0])
    assert count == len(batch)
    return count


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) not in (2, 3):
        raise SystemExit("Run with assertions and the path to the C++ verifier.")
    orders = [int(sys.argv[2])] if len(sys.argv) == 3 else [8, 9, 10]
    expected = counts()
    maps = list(images([m for m in range(32) if m.bit_count() >= 2]))
    with ProcessPoolExecutor(max_workers=4) as pool:
        for k in orders:
            for size in (10,) if k == 10 else range(6, k+1):
                families = sorted(representatives(k, size, maps))
                assert len(families) == expected[k, size]
                audit(families)
                batches = [families[i:i+250] for i in range(0, len(families), 250)]
                print(k, size, sum(pool.map(verify, batches)), "certificates", flush=True)
