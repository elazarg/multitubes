"""Check the simultaneous component expansion in squarefree coefficients."""

from math import prod

from component_price_check import Costs, subsets
from reconnecting_paths_check import series
from squarefree_check import blocks


def verify(g, pattern, mode):
    data = Costs(g, pattern)
    full = data.full
    parts = data.parts
    allowed = [s for s in parts if data.poly[s]]
    # Include overlapping candidates, fixed positive components and zero radii.
    choose = (lambda c: True, lambda c: c.bit_count() > 1,
              lambda c: c & 5, lambda c: (c * 13) % 7 < 3)[mode]
    free = {c for c in data.connected if choose(c)}
    w = {c: (c + mode) % 3 for c in free}
    t = {c: (-1) ** c * w[c] if c % 5 else 0 for c in free}
    fixed = {s: data.poly[s] if free.isdisjoint(parts[s]) else 0 for s in parts}
    base, _ = series(fixed)
    worst = {s: prod(-w[c] if c in free else data.h[c] for c in parts[s])
             if data.poly[s] else 0 for s in parts}

    # Keys are the variable support and the stabilizer selection.
    got = {}
    for a in allowed:
        if any(c not in free for c in parts[a]):
            continue
        b = full & ~data.closed[a]
        for u in subsets(full ^ a):
            for x in subsets(u):
                if not fixed[x]:
                    continue
                terms = {x: base[u ^ x]} if base[u ^ x] else {}
                for c in parts[a]:
                    new = {}
                    for k, val in terms.items():
                        if w[c]:
                            new[k] = val * w[c]
                        if not data.closed[c] & u and t[c]:
                            assert not data.closed[c] & k
                            new[k | c] = val * t[c]
                    terms = new
                for y in subsets(b & ~u):
                    if worst[y]:
                        for k, val in terms.items():
                            key = a | u | y, k
                            got[key] = got.get(key, 0) + val * worst[y]
    expected = {(s, s): prod(t[c] for c in parts[s] if c in free) for s in allowed}
    assert {k: v for k, v in got.items() if v} == {k: v for k, v in expected.items() if v}

    # Independently compute the all-minus test via direct stabilizer signs.
    for s in allowed:
        assert worst[s] == data.h[s] * prod(-data.h[c] * w[c] for c in parts[s] if c in free)
    return len(got)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    runs = entries = 0
    for n in range(4, 8):
        for graph in blocks(n):
            for pattern in [None, *range(1 << n)]:
                for mode in range(4):
                    entries += verify(graph, pattern, mode)
                    runs += 1
    print(f"{runs} expansions, {entries} entries before cancellations")
