"""Check five-terminal families with bounded numbers of neighbourhoods."""

from concurrent.futures import ProcessPoolExecutor
from itertools import combinations, permutations
from math import comb
from subprocess import run
import sys

from squarefree_nauty_check import graph6


def incidence(classes):
    """Five terminals followed by the sites of the chosen types."""
    adj = [0] * 5 + list(classes)
    for j, mask in enumerate(classes, 5):
        for i in range(5):
            if mask >> i & 1:
                adj[i] |= 1 << j
    return graph6(adj)


def families(k, mode):
    """List multisets of cardinality k with multiplicities at most two."""
    types = [m for m in range(32) if m.bit_count() in (2, 3)]
    if mode == "all":
        types = [m for m in range(32) if m.bit_count() >= 2]
    if mode == "distinct":
        yield from combinations(types, k)
        return
    if mode == "triples":
        types = [m for m in types if m.bit_count() == 3]
    for size in range((k + 1) // 2, k):
        if (size <= 5) != (mode in ("mixed", "all")):
            continue
        for chosen in combinations(types, size):
            for twice in combinations(chosen, k - size):
                if mode != "all" or any(m.bit_count() > 3 for m in chosen):
                    yield tuple(sorted(chosen + twice))


def representatives(k, mode):
    """Partition the labelled families into orbits under all terminal permutations."""
    types = [m for m in range(32) if m.bit_count() in (2, 3)]
    if mode == "all":
        types = [m for m in range(32) if m.bit_count() >= 2]
    images = [{m: sum(1 << p[i] for i in range(5) if m >> i & 1)
               for m in types} for p in permutations(range(5))]
    seen = set()
    for family in families(k, mode):
        if family in seen:
            continue
        seen.update(tuple(sorted(p[m] for m in family)) for p in images)
        if any(sum(m >> i & 1 for m in family) < 2 for i in range(5)):
            continue
        yield incidence(family)
    sizes = {"distinct": [k], "mixed": range((k + 1) // 2, 6), "triples": range(6, k)}
    if mode == "all":
        assert len(seen) == sum((comb(26, s)-comb(20, s))*comb(s, k-s) for s in sizes["mixed"])
        return
    n = 10 if mode == "triples" else 20
    assert len(seen) == sum(comb(n, s)*comb(s, k-s) for s in sizes[mode])


def verify(rows):
    """Verify one batch and return the number accepted."""
    result = run([sys.argv[1]], input=b"".join(rows), stdout=-1, check=True)
    count = int(result.stdout.split()[0])
    assert count == len(rows)
    return count


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) not in (2, 3):
        raise SystemExit("Run with assertions and the path to the C++ verifier.")
    with ProcessPoolExecutor(max_workers=4) as pool:
        modes = sys.argv[2:] or ["distinct", "mixed", "triples", "all"]
        for mode, k in ((m, k) for m in modes for k in (8, 9, 10)):
            reps = list(representatives(k, mode))
            batches = [reps[i:i+20] for i in range(0, len(reps), 20)]
            print(mode, k, sum(pool.map(verify, batches)), "certificates", flush=True)
