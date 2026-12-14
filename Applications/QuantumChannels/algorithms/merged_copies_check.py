"""Direct squarefree extraction on labelled copies and an exact edge check."""

from itertools import product

from merged_copies import edge, merged, signs
from squarefree import _tables
from squarefree_check import connected


def direct(rows, counts):
    """Group masks of the full labelled graph by class parity."""
    groups = []
    clones = []
    for i, m in enumerate(counts):
        groups.append(((1 << m)-1) << len(clones))
        clones.extend([i]*m)
    expansion = tuple(sum(g for j, g in enumerate(groups) if rows[i] >> j & 1)
                      for i in clones)
    _, _, b = _tables(expansion)
    out = [0] * (1 << len(rows))
    for mask in range(len(b)):
        a = sum(1 << j for j, g in enumerate(groups) if (g & mask).bit_count() % 2)
        out[a] += b[~mask]
    return out


def check():
    cases = entries = singles = 0
    for rows in [(2, 1), (6, 1, 1), (2, 5, 10, 4), (12, 12, 3, 3),
                 (6, 1, 1, 0), (10, 5, 10, 5, 0), (20, 24, 1, 2, 3)]:
        h = signs(rows)
        for counts in product((1, 2, 3), repeat=len(rows)):
            if sum(counts) > 9:
                continue
            a = merged(rows, counts)
            assert a == direct(rows, counts)
            for i in range(len(a)):
                assert sum(sign*a[i+j] for j, sign in enumerate(h) if not i & j) >= 0
            assert sum(x*y for x, y in zip(h, a)) == 0
            if connected(rows, len(a)-1):
                for j, m in enumerate(counts):
                    if m != 1:
                        continue
                    # The functional (v_j-x)(A_j-x B_j)+x Z at x=0
                    # vanishes, and its derivative there must be negative.
                    bit = 1 << j
                    assert sum(h[i]*a[i+bit] for i in range(len(a)) if not i & bit) == 0
                    assert sum(h[i]*a[i] for i in range(len(a)) if not i & bit) > 0
                    singles += 1
            cases += 1
            entries += len(a)
    print(cases, "labelled graphs,", entries, "simplex weights")
    print(singles, "one-copy separations from the independent hull")
    for k in range(1, 13):
        a, b, c = edge(k)
        assert [a, b, b, c] == merged((2, 1), (k, k))
    for k in [16, 32, 64, 128, 256, 512]:
        a, b, c = edge(k)
        assert a == 2*b+c
        # Bracket 2k(sqrt(2)-1-b/a) by integer comparisons.
        d = 2*k*a*100000
        p = 2*k*(a+b)*100000
        lower = 12344 if k < 512 else 12503
        upper = 12507 if k < 512 else 12504
        assert (p+lower*a)**2 < 2*d*d < (p+upper*a)**2
    print("Edge correction at 512 copies per class in (0.12503, 0.12504)")


if __name__ == "__main__":
    check()
