"""Search for obstructions among symmetric crossing matrices using exact columns."""

from itertools import combinations
from subprocess import run
import sys

from squarefree_nauty_check import graph6


def induced(size, masks):
    """Only colour sizes >= 6 and total size >= 13 need the extra verifier."""
    for a in range(6, size + 1):
        for b in range(max(6, 13-a), len(masks) + 1):
            for left in combinations(range(size), a):
                for right in combinations(masks, b):
                    columns = [sum(1 << j for j, i in enumerate(left) if d >> i & 1)
                               for d in right]
                    rows = [sum(1 << (a+j) for j, d in enumerate(columns) if d >> i & 1)
                            for i in range(a)]
                    yield graph6(rows + columns)


def main():
    rows = set()
    # All 7 by 7 circulants, including the incidence matrix of the Fano plane.
    for seed in range(128):
        ds = [((seed << j) | (seed >> (7-j))) & 127 for j in range(7)]
        rows.update(induced(7, ds))
    # The four-dimensional cube with one vertex removed from one colour.
    ds = [sum(1 << i for i in range(7) if (i ^ j).bit_count() <= 1) for j in range(8)]
    rows.update(induced(7, ds))
    run([sys.argv[1]], input=b"".join(sorted(rows)), check=True)


if __name__ == "__main__":
    main()
