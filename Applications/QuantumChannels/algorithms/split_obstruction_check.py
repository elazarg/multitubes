"""Exhaust the two partitions and check an integer Pauli separation certificate."""

from functools import cache

from reconnecting_paths_check import series
from squarefree import _bits, _subsets, _tables, certificate
from squarefree_check import connected, verify

# Vertex order a,b,c0,c1,r0,r1,y,u0,v0,u1,v1.
EDGES = ([(i, 4+j) for i in range(2) for j in range(3)]
         + [(2, 4), (3, 5), (0, 7), (1, 8), (2, 7), (2, 8),
            (0, 9), (1, 10), (3, 9), (3, 10)])
GRAPH = tuple(sum(1 << (i ^ a ^ b) for a, b in EDGES if i in (a, b)) for i in range(11))
ODD, SIGN, _ = _tables(GRAPH)
PARTS = ((23, 40, 64, 128, 256, 512, 1024), (43, 20, 64, 512, 1024, 128, 256))

# Coefficients indexed by generator mask, prior to adding the all-minus functional.
WITNESS = {
    0: 3, 20: -2, 23: -2, 40: -2, 43: -1, 60: 1, 64: -1, 124: 1, 127: 1, 128: -2, 168: 1, 232: 1,
    256: -2, 296: 1, 360: 1, 384: 1, 447: -1, 448: 1, 471: -2, 488: -2, 512: -2, 532: 1,
    596: 1, 640: 1, 704: 1, 768: 1, 832: 1, 960: -2, 1024: -2, 1044: 1, 1108: 1, 1152: 1,
    1216: 1, 1280: 1, 1344: 1, 1472: -2, 1536: 1, 1599: -1, 1600: 1, 1620: -2, 1643: -3, 1728: -2,
    1856: -2, 1920: -1, 1984: 3, 2047: -3
}


@cache
def leaves(s):
    """All decompositions by even cuts, allowing any negative connected node to stop."""
    choices = {frozenset([s])} if SIGN[s] < 0 and connected(GRAPH, s) else set()
    for x in _subsets(s):
        y = s ^ x
        if x < y and not (x & ODD[y] or y & ODD[x]):
            choices.update(a | b for a in leaves(x) for b in leaves(y))
    assert choices
    return choices


def original(parts, mask):
    return sum(a for i, a in enumerate(parts) if mask >> i & 1)


def check_choices(parts):
    assert all(leaves(a) == {frozenset([a])} for a in parts)
    possible, forced = set(), set()
    for b in range(1, 128):
        c = original(parts, b)
        if not connected(GRAPH, c):
            continue
        pieces = frozenset(parts[i.bit_length()-1] for i in _bits(b))
        if pieces in leaves(c):
            possible.add(b)
            if len(leaves(c)) == 1:
                forced.add(b)
    assert forced == set(_bits(127)) | {27, 29}
    assert possible == forced | {7, 127}
    assert all(SIGN[original(parts, b)] == (-1)**b.bit_count() for b in possible)


def table(parts, core, whole):
    """Full quotient in K coordinates, with the two optional unions switched on or off."""
    h = {s: (-1)**s.bit_count() if not s & 1 and (not s & 2 or not s & 96) else 0
         for s in range(128)}
    h.update({1: -1, 27: 1, 29: 1, 7: -core, 127: -whole})
    inv, _ = series(h)
    return {original(parts, s): abs(h[s])*inv[s ^ 127] for s in h if h[s]}


def value(t, label):
    return sum(v*SIGN[s]*(-1)**(s & label).bit_count() for s, v in t.items())


def witness(t):
    return sum((WITNESS.get(s, 0) + 100*SIGN[s])*v for s, v in t.items() if not s & (ODD[s] ^ 63))


def verify_witness():
    assert all(not s & (ODD[s] ^ 63) for s in WITNESS)
    spaces = {tuple(s for s in range(2048) if not s & ~m and not (ODD[s] ^ (s & 63)) & m)
              for m in range(2048)}
    count = 0
    for space in spaces:
        span = {0}
        signs = [{0: 1}]
        for s in space:
            if s not in span:
                signs = [row | {s ^ a: k*v for a, v in row.items()}
                         for k in (-1, 1) for row in signs]
                span.update({s ^ a for a in span})
        assert span == set(space)
        assert all(witness(t) >= 0 for t in signs)
        count += len(signs)
    return len(spaces), count


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for parts in PARTS:
        check_choices(parts)
        for core in (0, 1):
            for whole in (0, 1):
                t = table(parts, core, whole)
                assert value(t, 1 | parts[5]) == 4*(core-1)
                assert witness(t) == 8*(core-1)
    combined = [table(p, h, h) for h in (0, 1) for p in PARTS]
    spectrum = [sum(value(t, x) for t in combined) for x in range(2048)]
    assert min(spectrum) == 0
    assert all(not s & (ODD[s] ^ 63) for t in combined for s in t)
    print('spaces and signs', verify_witness(), 'nullity', spectrum.count(0))
    terms = certificate(GRAPH)
    verify(GRAPH, terms)
    print('original table', len(terms))
