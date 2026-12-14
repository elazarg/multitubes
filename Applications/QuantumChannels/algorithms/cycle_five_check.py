"""Enumerate the residual blocks of cycle rank five and verify all their certificates."""

from collections import Counter
from itertools import combinations_with_replacement, permutations
from subprocess import run
import sys

from path_reduction_check import block, graph6


def generate(left=(3,)*8):
    """All cubic loopless multigraphs on four plus four sites with simple crossing edges."""
    if not any(left):
        yield ()
        return
    i = next(j for j, v in enumerate(left) if v)
    for ends in combinations_with_replacement([j for j in range(i+1, 8) if left[j]], left[i]):
        crossing = [x for x in ends if i < 4 <= x]
        if len(crossing) != len(set(crossing)):
            continue
        deg = list(left)
        deg[i] = 0
        for j in ends:
            deg[j] -= 1
        if min(deg) >= 0:
            for rest in generate(tuple(deg)):
                yield tuple((i, j) for j in ends) + rest


def residual():
    group = [a+b for a in permutations(range(4)) for b in permutations(range(4, 8))]
    group += [tuple(x ^ 4 for x in p) for p in group]
    seen = set()
    labelled = Counter()
    for links in generate():
        cross = sum(i < 4 <= j for i, j in links)
        if not 2 <= cross <= 6 or not block(8, links):
            continue
        labelled[cross] += 1
        if links in seen:
            continue
        orbit = {tuple(sorted((min(p[i], p[j]), max(p[i], p[j])) for i, j in links))
                 for p in group}
        assert links in orbit and seen.isdisjoint(orbit)
        seen.update(orbit)
        edges = set()
        n = 8
        for i, j in links:
            if i < 4 <= j:
                edges.add((i, j))
            else:
                edges.update([(i, n), (j, n)])
                n += 1
        assert n == 20-cross and len(edges) == n+4 and block(n, edges)
        yield graph6(n, edges)
    assert len(seen) == sum(labelled.values())
    print('Labelled by direct edges:', sorted(labelled.items()))


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit('Enable assertions and supply the block checker built with -DRANK_FIVE.')
    rows = list(residual())
    counts = Counter(ord(g[0])-63 for g in rows)
    assert counts == {14: 35, 16: 26, 18: 6}
    print('Representatives by order:', sorted(counts.items()), flush=True)
    result = run([sys.argv[1]], input=''.join(g+'\n' for g in rows),
                 text=True, stdout=-1, check=True)
    assert int(result.stdout.split()[0]) == len(rows)
    print(result.stdout, end='')
