"""Isolate one stabilizer among dominating selections missing star forests."""

from collections import Counter
from itertools import combinations

from matching_projection import _bits, _solve, cost_bound


def component(graph, mask):
    seen = todo = mask & -mask
    while todo:
        i = todo & -todo
        new = graph[i.bit_length()-1] & mask & ~seen
        todo = (todo ^ i) | new
        seen |= new
    return seen


def requested(graph, mask):
    out = ((1 << len(graph))-1) ^ mask
    centres = 0
    for i in _bits(out):
        row = graph[i.bit_length()-1]
        if not row & mask:
            return False
        if (row & out).bit_count() > 1:
            if row & centres:
                return False
            centres |= i
    return True


def isolate(graph, selection, counts=None):
    """Return (p,a) columns (I+W_p)(I-W_a), omitting the first factor for p=0."""
    if counts is None:
        counts = Counter()
    columns = []

    def row(i):
        return graph[i.bit_length()-1]

    def wanted(s):
        return requested(graph, s)

    def positive(s):
        twice = sum((row(i) & s).bit_count() for i in _bits(s))
        return (s.bit_count() + twice // 2) % 2 == 0

    def kernel(t):
        rows = []
        for i in _bits(t):
            r = row(i) & t
            rows.append((r | (i if r.bit_count() % 2 else 0), 0))
        sol, free = _solve(rows)
        # Zero rows correspond to isolated sites.
        free |= sum(i for i in _bits(t) if not row(i) & t)
        return [sol(i) for i in _bits(free)]

    def easy(t):
        if wanted(t):
            a = component(graph, t)
            assert a != t and not wanted(a) and not wanted(t ^ a)
            columns.append((t, a))

    def step(s):
        assert positive(s) and wanted(s)
        d = component(graph, s)
        if d != s:
            columns.append((s, d))
            counts["disconnected"] += 1
            return
        d = kernel(s)[0]
        assert d and d != s
        t = s ^ d
        if wanted(d):
            t, d = d, t
        columns.append((s, d))
        if not wanted(t):
            counts["direct"] += 1
            return
        if component(graph, t) != t:
            counts["easy"] += 1
            easy(t)
            easy(d)
            return
        assert not wanted(d) and d.bit_count() >= 2
        if positive(t):
            counts["recurse"] += 1
            return t

        # A basis of the positive half of the even cuts, possibly redundant.
        basis = [e if positive(e) else t ^ e for e in kernel(t)]
        basis = [e for e in basis if e]
        for e in basis + [a ^ b for a, b in combinations(basis, 2)]:
            f = t ^ e
            if not e or (wanted(f) and component(graph, f) == f):
                continue
            columns.append((t, e))
            easy(f)
            counts["kernel"] += 1
            return e if wanted(e) else None

        # Find a proper nonempty union of components with solvable right side.
        start = d & -d
        left, right, todo = start, 0, start
        while todo:
            i = todo & -todo
            new = row(i) & s & ~(left | right)
            if left & i:
                right |= new
            else:
                left |= new
            todo = (todo ^ i) | new
        z = left & d
        if z != d and (z.bit_count() % 2 or (d ^ z).bit_count() % 2):
            if not z.bit_count() % 2:
                z ^= d
            counts["odd colour"] += 1
        elif z == d:
            rows = []
            for e in basis:
                r = 0
                for i in _bits(e):
                    r ^= row(i) & d
                rows.append((r, 0))
            sol, free = _solve(rows)
            seen = 0
            for r, _ in rows:
                seen |= r
            free |= d ^ seen
            z = sol(free & -free)
            counts["independent"] += 1
        else:
            i = next(i for i in _bits(d) if row(i) & d)
            # The first nonisolated site starts the first nontrivial component.
            z = component(graph, d & -i)
            counts["star"] += 1
        assert z and z != d
        rows = []
        for i in _bits(t):
            r = row(i) & t
            rows.append((r | (i if r.bit_count() % 2 else 0), (row(i) & z).bit_count() % 2))
        sol, _ = _solve(rows)
        x = sol(0)
        for j in (z, d ^ z):
            a, b = x | j, (t ^ x) | j
            if not positive(a):
                a, b = b, a
            assert positive(a) and not positive(b)
            if wanted(b) and component(graph, b) == b:
                continue
            counts["alternate"] += j != z
            columns.append((t, a))
            easy(b)
            return a if wanted(a) else None
        raise AssertionError("Both negative sides are connected and requested")

    assert wanted(selection)
    if positive(selection):
        s = selection
        while s:
            smaller = step(s)
            assert not smaller or smaller.bit_count() <= s.bit_count() - 2
            s = smaller
    else:
        columns.append((0, selection))
    assert len(columns) <= cost_bound(selection.bit_count())
    return columns
