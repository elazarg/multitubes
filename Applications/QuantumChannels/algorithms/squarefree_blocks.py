"""Cross-check the two nauty enumerations and feed each block once to the C++ proof.

Run with the verifier executable as the only argument. Without an argument
this checks the enumeration alone. Both methods use uncoloured canonical labels.
"""

from subprocess import run
import sys

from squarefree_check import connected
from squarefree_nauty_check import executable


def twoconnected(row):
    n = row[0] - 63
    adj = [0] * n
    k = 0
    for j in range(n):
        for i in range(j):
            if (row[1 + k // 6] - 63) >> (5 - k % 6) & 1:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
            k += 1
    return all(connected(adj, ((1 << n) - 1) ^ (1 << i)) for i in range(n))


def blocks(n, count):
    def generate(name, *args, data=None):
        cmd = [executable(name), *map(str, args)]
        return run(cmd, input=data, capture_output=True, check=True).stdout.splitlines()

    def labels(rows):
        data = b"".join(row + b"\n" for row in rows)
        return set(generate("labelg", "-qg", data=data))

    graphs = generate("geng", "-qbC", n)
    reference = labels(graphs)
    assert len(reference) == len(graphs) == count
    # The known colour sizes let the second generator use a different search.
    # Equal sides may appear twice when the two colourings are inequivalent.
    other = set()
    for k in range(2, n // 2 + 1):
        candidates = generate("genbg", "-qcd2", k, n-k)
        group = labels(row for row in candidates if twoconnected(row))
        assert not group & other
        other.update(group)
        print(f"{k} by {n-k}: {len(group):,} blocks.", flush=True)
    assert other == reference
    print(f"Order {n}: {count:,} matching classes.", flush=True)
    return graphs


def main():
    if not __debug__ or len(sys.argv) > 2:
        raise SystemExit("Run python3 squarefree_blocks.py [path-to-verifier] with assertions.")
    for n, count in [(11, 6643), (12, 65921)]:
        graphs = blocks(n, count)
        if len(sys.argv) == 2:
            run([sys.argv[1]], input=b"".join(row + b"\n" for row in graphs), check=True)


if __name__ == "__main__":
    main()
