"""Four individual controls. Run with OPENBLAS_NUM_THREADS=1 and assertions on."""

from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
import json
from pathlib import Path
import numpy as np

from three_controls_check import check_triangle


PATH = ((0, 1), (1, 2), (2, 3))
GRAPHS = {
    'path': (4, PATH),
    'star': (4, ((0, 1), (0, 2), (0, 3))),
    'cycle': (4, PATH + ((0, 3),)),
    'short': (3, PATH[:2]),
    'edge': (3, PATH[:1]),
    'empty': (3, ()),
    'line': (2, PATH[:1]),
    'pair': (2, ()),
}


def families(m, edges):
    """Auxiliary neighbourhoods after deleting 4-m controls."""
    types = [x for x in range(1 << m) if x.bit_count() >= 2]
    if m < 4:
        for counts in product(range(1+(1 << (4-m))), repeat=len(types)):
            yield tuple(t for t, c in zip(types, counts) for _ in range(c))
        return
    maps = []
    for p in permutations(range(m)):
        if {tuple(sorted((p[i], p[j]))) for i, j in edges} == set(edges):
            maps.append([sum(1 << p[j] for j in range(m) if x >> j & 1)
                         for x in range(1 << m)])
    for size in range(len(types)+1):
        for h in combinations(types, size):
            if all(h <= tuple(sorted(f[x] for x in h)) for f in maps):
                yield h


def graph(m, edges, h):
    adj = [0]*m + list(h)
    for i, j in edges:
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    for i, d in enumerate(h, m):
        for j in range(m):
            if d >> j & 1:
                adj[j] |= 1 << i
    return adj


def target(adj):
    """Signed squarefree spectrum by reciprocal convolution in unbounded integers."""
    n = 1 << len(adj)
    b, h = [1]*n, [1]*n
    for s in range(1, n):
        bit = s & -s
        h[s] = -h[s ^ bit] * (-1)**(s & adj[bit.bit_length()-1]).bit_count()
        t = s
        val = 0
        while t:
            val -= b[s ^ t]*h[t]
            t = (t-1) & s
        b[s] = val
    w = [x*y for x, y in zip(h, reversed(b))]
    step = 1
    while step < n:
        for i in range(0, n, 2*step):
            for j in range(i, i+step):
                w[j], w[j+step] = w[j]+w[j+step], w[j]-w[j+step]
        step *= 2
    assert min(w) >= 0 and all(x % n == 0 for x in w)
    return [x//n for x in w]


def check_small(m, adj, f, certificate):
    den, terms, tilted = certificate
    assert den > 0 and len(terms) % 2 == 0
    supports = set()
    for shifts in product(*[(1 << j, d, d ^ (1 << j)) for j, d in enumerate(adj[:m])]):
        space = {0}
        for t in shifts:
            space |= {s ^ t for s in space}
        seen = space.copy()
        for x in range(len(f)):
            if x not in seen:
                col = tuple(sorted(x ^ s for s in space))
                supports.add(col)
                seen.update(col)
    supports = sorted(supports)
    w = [0]*len(f)
    for j, weight in zip(terms[::2], terms[1::2]):
        assert weight > 0 and j in range(len(supports))
        for x in supports[j]:
            w[x] += weight
    for weight, moves, tri in tilted:
        assert weight > 0 and len(tri) == len(set(tri)) == 3
        a = adj[:]
        labels = list(range(len(f)))
        for i in moves:
            assert i in range(len(a))
            mask = a[i]
            for j in range(len(a)):
                if mask >> j & 1:
                    a[j] ^= mask ^ (1 << j)
            labels = [x ^ mask if x >> i & 1 else x for x in labels]
        assert all(i in range(len(a)) for i in tri)
        assert all(a[i] >> j & 1 for i, j in combinations(tri, 2))
        mask = sum(1 << i for i in tri)
        for x, y in enumerate(labels):
            w[x] += weight*[0, 1, 3, 4][(mask & y).bit_count()]
    assert w == [den*x for x in f]


def lifts(adj, m):
    """One table per joint-party coset, with all preimages retained."""
    width = 1 << m
    shifts = [0]
    for mask in adj[:m]:
        shifts += [x ^ mask for x in shifts]
    covered = set()
    for x in range(0, 1 << len(adj), width):
        if x not in covered:
            covered.update((x ^ a) & -width for a in shifts)
            yield [x ^ a ^ v for a in shifts for v in range(width)]
    assert len(covered)*width == 1 << len(adj)


@lru_cache(maxsize=None)
def boxes(m):
    """Row (u,v) has local letter 2*u_i+v_i. A box chooses two letters per site."""
    indices = []
    for pairs in product(combinations(range(4), 2), repeat=m):
        indices.append([sum(((x >> 1)*(1 << m)+(x & 1)) << i for i, x in enumerate(word))
                        for word in product(*pairs)])
    return np.array(indices, dtype=np.int64)


@lru_cache(maxsize=5)
def search_matrix(m, zeros):
    idx = boxes(m)
    incidence = np.zeros((4**m, 6**m))
    incidence[idx, np.arange(len(idx))[:, None]] = 1
    allowed = np.ones(len(idx))
    for i in zeros:
        allowed[incidence[i] > 0] = 0
    incidence *= allowed
    gram = incidence @ incidence.T
    for i in zeros:
        gram[i, i] = 1
    return incidence.T @ np.linalg.inv(gram), allowed


def check_boxes(m, values):
    # Verify integer bounds before converting the target to int64. The two-zero
    # test guarantees a 3-letter subgrid through every positive entry.
    zeros = tuple(i for i, a in enumerate(values) if a == 0)
    assert len(zeros) <= 2
    if len(zeros) == 2:
        diff = zeros[0] ^ zeros[1]
        assert ((diff | (diff >> m)) & ((1 << m)-1)).bit_count() >= 2
    peak = max(values)
    assert 0 < peak < 10**14
    scale = 10**14 // peak
    goal = np.array(values, dtype=np.int64) * scale
    idx = boxes(m)
    proj, allowed = search_matrix(m, zeros)
    floor = allowed * (10**-6 * peak / 3**m)
    x = y = np.zeros(len(idx))
    for attempt in range(512):
        current = np.bincount(idx.ravel(), np.repeat(y, 2**m), minlength=len(values))
        z = y + proj @ (values-current)
        if np.all(z >= floor*.01 - 1e-12):
            # From this point verification is exact. Even the sum of all
            # 1296 weights of size 10^14 fits in signed 64-bit arithmetic.
            assert np.all(np.isfinite(z)) and np.max(np.abs(z))*scale <= 10**14
            weights = np.rint(z*scale).astype(np.int64)
            assert np.min(weights) >= 0
            total = np.zeros(len(goal), dtype=np.int64)
            np.add.at(total, idx, weights[:, None])
            assert all(total[i] == 0 for i in zeros)
            error = sum(abs(int(a)-int(b)) for a, b in zip(goal, total))
            good = ~np.isin(idx, zeros).any(axis=1)
            if error <= (1 << m)*int(min(weights[good])):
                return attempt
        nxt = np.maximum(z, floor)
        y = nxt + (nxt-x)*attempt/(attempt+3)
        x = nxt
    raise AssertionError('No exact box certificate found')


def verify(name):
    small = {}
    for line in Path(__file__).with_name('four_controls_small.jsonl').read_text().splitlines():
        key, h, *data = json.loads(line)
        if name == key:
            small[tuple(h)] = data
    m, edges = GRAPHS[name]
    stats = Counter()
    longest = 0
    for h in families(m, edges):
        adj = graph(m, edges, h)
        if min(a.bit_count() for a in adj) < 2:
            continue
        stats['graphs'] += 1
        f = target(adj)
        if h in small:
            cert = small.pop(h)
            check_small(m, adj, f, cert)
            stats['small'] += 1
            stats['tilted'] += bool(cert[-1])
        else:
            for labels in lifts(adj, m):
                steps = check_boxes(m, [f[i] for i in labels])
                longest = max(steps, longest)
                stats['tables'] += 1
    assert not small
    print(name, dict(stats), 'max iterations', longest, flush=True)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('names', nargs='*', help='optional graph families')
    check_triangle()
    for family in parser.parse_args().names or GRAPHS:
        verify(family)
