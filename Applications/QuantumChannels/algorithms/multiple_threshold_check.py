"""Check the limiting coefficient identity and strict coverage in multiple-thresholds.md."""

from itertools import product

from squarefree import _bits, _subsets, _tables


def subsets(mask):
    yield 0
    yield from _subsets(mask)


def components(mask, edges):
    while mask:
        part = mask & -mask
        while True:
            old = part
            for bit in _bits(old):
                part |= mask & edges[bit.bit_length() - 1]
            if part == old:
                break
        yield part
        mask ^= part


def check(graph, contact, cores):
    """One full coefficient, with one or more old components and a connected union."""
    n = len(graph)
    full = (1 << n) - 1
    joint = list(graph)
    banned = [0] * (cores + 1)
    for i, c in enumerate(contact):
        for f in range(cores + 1):
            if c & f:
                banned[f] |= 1 << i
    if any(not banned[b] for b in _bits(cores)):
        return 0, 0
    for i, c in enumerate(contact):
        joint[i] |= banned[c] & ~(1 << i)
    if next(components(full, joint)) != full:
        return 0, 0

    _, h, ordinary = _tables(graph)
    allowed = [all((s & banned[b]).bit_count() <= 1 for b in _bits(cores))
               for s in range(full + 1)]
    mixed = [1]
    for s in range(1, full + 1):
        mixed.append(-sum(h[a] * mixed[s ^ a] for a in _subsets(s) if allowed[a]))
    count = covered = 0
    for f in range(cores + 1):
        target = {s: mixed[full ^ s] for s in subsets(full ^ banned[f]) if allowed[s]}
        weights = {}
        seen = set()
        for d in sorted(target, reverse=True):
            # Eliminate ordinary squarefree operators, then check the predicted weight.
            q = target[d] - sum(w * ordinary[a ^ d] for a, w in weights.items() if d & a == d)
            cut = banned[f]
            for i in _bits(d):
                cut |= banned[contact[i.bit_length() - 1]]
            expected = sum(h[a] * mixed[full ^ d ^ a]
                           for a in subsets(full & ~(d | cut)) if allowed[a])
            assert q == expected and q >= 0
            assert (q > 0) == all(c & cut for c in components(full ^ d, joint))
            if q:
                weights[d] = q
                pieces = tuple(components(d, graph))
                seen.update(s for s in subsets(d) if all(s & c for c in pieces))
        assert seen == {s for s in target if f or s}
        count += len(target)
        covered += len(seen)
    return count, covered


def check_branches():
    """Verify both endpoints and the dimension of the combined span over the rationals."""
    from fractions import Fraction

    def rank(rows):
        pivots = {}
        for row in rows:
            while any(row):
                i = next(j for j, x in enumerate(row) if x)
                if i not in pivots:
                    pivots[i] = [Fraction(x, row[i]) for x in row]
                    break
                row = [x - row[i] * y for x, y in zip(row, pivots[i])]
        return len(pivots)

    n, full = 4, 15
    pairs = [(i, j) for i in range(n) for j in range(i)]
    cases = splits = 0
    for factors in product((1, 0, -1), repeat=len(pairs)):
        joint = [0] * n
        for (i, j), q in zip(pairs, factors):
            if q != 1:
                joint[i] |= 1 << j
                joint[j] |= 1 << i
        if next(components(full, joint)) != full or 0 not in factors:
            continue
        h = {}
        for s in range(full + 1):
            sign = (-1)**s.bit_count()
            for (i, j), q in zip(pairs, factors):
                if s >> i & 1 and s >> j & 1:
                    sign *= q
            if sign:
                h[s] = sign

        def monomials(y):
            out = {0: Fraction(1)}
            for s in h:
                if s:
                    out[s] = out[s & (s - 1)] * y[(s & -s).bit_length() - 1]
            return out

        def value(table, mask):
            return sum(v * h[s] for s, v in table.items() if s & mask == s)

        y = [Fraction(i + 1, 64) for i in range(n)]
        table = monomials(y)
        a = value(table, full ^ 1)
        y[0] *= a / (a - value(table, full))
        table = monomials(y)
        assert value(table, full) == 0
        assert all(value(table, s) > 0 for s in range(full))
        cases += 1
        for (i, j), q in zip(pairs, factors):
            if q:
                continue
            bi, cj = (value(table, full ^ (1 << k)) for k in (i, j))
            rows = []
            average = dict.fromkeys(h, 0)
            for u, v, weight in ((i, j, bi), (j, i, cj)):
                p = weight / (bi + cj)
                z = y.copy()
                z[u] /= p
                z[v] = 0
                branch = monomials(z)
                left = full ^ (1 << v)
                root = next(c for c in components(left, joint) if c >> u & 1)
                for s in subsets(left):
                    total = value(branch, s)
                    assert total >= 0 and (total == 0) == (s & root == root)
                for s in h:
                    average[s] += p * branch[s]
                    if s & root and not s >> v & 1:
                        # A basis direction of the root hyperplane times one exterior mask.
                        rows.append([int(t == s) - h[s & root] * (t == s & ~root) for t in h])
            assert average == table
            assert rank(rows) == len(h) - 1
            splits += 1
    print(cases, 'mixed graphs,', splits, 'conflict splits')


def run():
    examples = terms = covered = 0
    for n, k in ((3, 3), (4, 2), (5, 2)):
        edges = [(i, j) for i in range(n // 2) for j in range(n // 2, n)]
        for mask in range(1 << len(edges)):
            graph = [0] * n
            for b in _bits(mask):
                i, j = edges[b.bit_length() - 1]
                graph[i] |= 1 << j
                graph[j] |= 1 << i
            for contact in product(range(1 << k), repeat=n):
                a, b = check(graph, contact, (1 << k) - 1)
                terms += a
                covered += b
                examples += bool(a)
    print(examples, 'connected cases,', terms, 'weights,', covered, 'covered coordinates')


if __name__ == '__main__':
    run()
    check_branches()
