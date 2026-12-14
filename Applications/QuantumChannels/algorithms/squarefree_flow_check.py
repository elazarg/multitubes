"""Check distinct right neighbourhoods on five terminals against independent counts."""

from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from subprocess import run
import sys

from squarefree_layer_counts import counts


def check(batch):
    data = "".join(f"{m}\n" for m in batch)
    result = run([sys.argv[1]], input=data, text=True, stdout=-1)
    if result.returncode:
        print(result.stdout, file=sys.stderr, flush=True)
        result.check_returncode()
    row = result.stdout.split()
    assert int(row[0]) == len(batch) and int(row[7]) == 0
    return tuple(int(row[i]) for i in (0, 2, 4))


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) < 3:
        raise SystemExit("Run with assertions, the checker path and the desired sizes.")
    masks = defaultdict(list)
    reps = run([sys.argv[1], "--list"], check=True, text=True, stdout=-1)
    for s in map(int, reps.stdout.split()):
        masks[s.bit_count()].append(s)
    expected = counts()
    for k in range(27):
        assert len(masks[k]) == len(set(masks[k])) == expected.get((k, k), 0)
    if sys.argv[2] == "--audit":
        sizes = [(11, 64), (12, 16), (13, 4), (14, 2), (15, 1)]
        sample = [masks[k][i * len(masks[k]) // n] for k, n in sizes for i in range(n)]
        run([sys.argv[3]], input="".join(f"{m}\n" for m in sample), text=True, check=True)
        sys.exit(0)
    for k in map(int, sys.argv[2:]):
        with ThreadPoolExecutor(max_workers=1 if k >= 25 else 2 if k >= 24 else 4) as pool:
            items = masks[k]
            size = max(1, 1 << max(0, 21 - k))
            batches = [items[i:i + size] for i in range(0, len(items), size)]
            total, changed, diagonal = map(sum, zip(*pool.map(check, batches)))
            assert total == len(items)
            print(k, total, "certificates", changed, "reordered", diagonal, "diagonal", flush=True)
