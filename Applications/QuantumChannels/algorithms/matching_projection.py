"""Pauli columns isolating a stabilizer whose omitted vertices induce a matching."""

from collections import Counter


def _bits(mask):
    while mask:
        yield mask & -mask
        mask &= mask - 1


def _solve(rows):
    """Return one solution and the free bits of a consistent binary system."""
    basis = {}
    variables = 0
    for row, value in rows:
        variables |= row
        while row:
            pivot = row & -row
            if pivot not in basis:
                basis[pivot] = row, value
                break
            other, bit = basis[pivot]
            row ^= other
            value ^= bit
        else:
            assert not value
    free = variables ^ sum(basis)

    def solution(initial):
        x = initial
        for pivot in sorted(basis, reverse=True):
            row, value = basis[pivot]
            if ((row & x).bit_count() ^ value) & 1:
                x |= pivot
        return x

    return solution, free


def cost_bound(size):
    """Bound the number of unit columns for a single requested coefficient."""
    return max(1, 3 * (size // 2 - 1))


def isolate(graph, selection, counts=None):
    """Produce signed columns in W coordinates, each a pair (s,d).

    Assume a simple bipartite graph of minimum degree two. A pair stands for
    (I+W_s)(I-W_d), with the first factor omitted when s is zero. Selection
    must miss a matching. No other selection missing a matching is changed.
    """
    if counts is None:
        counts = Counter()
    full = (1 << len(graph)) - 1
    columns = []

    def neighbours(bit):
        return graph[bit.bit_length() - 1]

    def matching(mask):
        return all((neighbours(i) & mask).bit_count() <= 1 for i in _bits(mask))

    def requested(mask):
        return matching(full ^ mask)

    def positive(mask):
        twice = sum((neighbours(i) & mask).bit_count() for i in _bits(mask))
        return (mask.bit_count() + twice // 2) % 2 == 0

    def laplacian(mask, rhs=0):
        for i in _bits(mask):
            row = neighbours(i) & mask
            if row.bit_count() % 2:
                row |= i
            yield row, (neighbours(i) & rhs).bit_count() % 2

    def cut(mask):
        # Include isolated vertices, which have zero row and column.
        rows = list(laplacian(mask))
        sol, free = _solve(rows)
        seen = 0
        for row, _ in rows:
            seen |= row
        free |= mask ^ seen
        return sol(free & -free) if free.bit_count() > 1 else 0

    def component(mask):
        i = mask & -mask
        return i | (neighbours(i) & mask)

    def easy(mask):
        if requested(mask):
            assert matching(mask) and component(mask) != mask
            x = component(mask)
            assert not requested(x) and not requested(mask ^ x)
            columns.append((mask, x))
            counts["matching split"] += 1

    def step(s):
        assert requested(s) and positive(s)
        d = cut(s)
        assert d and d != s
        t = s ^ d
        if requested(d):
            t, d = d, t
        if not requested(t):
            columns.append((s, d))
            counts["direct"] += 1
            return
        assert matching(d) and d.bit_count() >= 2 and t.bit_count() >= 2
        if requested(d):
            columns.append((s, d))
            easy(t)
            easy(d)
            counts["both"] += 1
            return
        if positive(t):
            columns.append((s, d))
            counts["positive side"] += 1
            return t
        e = cut(t)
        if e:
            f = t ^ e
            if requested(e):
                f, e = e, f
            if not requested(f):
                columns.extend(((s, d), (t, e)))
                counts["second split"] += 1
                return
            if positive(f):
                columns.extend(((s, d), (t, e)))
                easy(e)
                counts["smaller"] += 1
                return f
            assert matching(e | d) and positive(e) and positive(f | d)
            columns.append((s, e))
            easy(e)
            counts["regroup"] += 1
            return f | d

        z = component(d)
        assert z != d
        sol, _ = _solve(laplacian(t, z))
        x = sol(0)
        for part in (z, d ^ z):
            a, b = x | part, (t ^ x) | part
            if positive(b):
                a, b = b, a
            assert positive(a) and not positive(b)
            if requested(b) and not (matching(b) and component(b) != b):
                continue
            counts["overlap"] += 1
            counts["second choice"] += int(part != z)
            columns.extend(((s, d), (t, a)))
            easy(b)
            if requested(a):
                assert a.bit_count() <= s.bit_count() - 2
                return a
            return
        raise AssertionError("Neither split supplied its negative side")

    assert requested(selection)
    if positive(selection):
        current = selection
        while current:
            smaller = step(current)
            assert not smaller or smaller.bit_count() <= current.bit_count() - 2
            current = smaller
    else:
        columns.append((0, selection))
    assert len(columns) <= cost_bound(selection.bit_count())
    return columns
