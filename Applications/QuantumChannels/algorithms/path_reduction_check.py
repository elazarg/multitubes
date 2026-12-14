"""Check the two-site path reduction and residual blocks at cycle rank four."""

from collections import Counter
from itertools import combinations_with_replacement, permutations
from subprocess import run
import sys

from squarefree import _subsets, _tables


def sign(mask):
    return (-1)**mask.bit_count()


def check_reduction(edges, a, d):
    # B consists of two sites in each colour. Index v,a,b by bits 16,32,64.
    adj = [0]*7
    for i in range(2):
        for j in range(2):
            if edges >> (2*i+j) & 1:
                adj[i] |= 4 << j
                adj[2+j] |= 1 << i
    _, h, b = _tables(tuple(adj[:4]))
    adj[4:] = [96, 16+a, 16+d]
    for i in range(2):
        adj[i] |= (32 if a >> i & 1 else 0) | (64 if d >> i & 1 else 0)
    _, _, target = _tables(tuple(adj))

    def mul(x, y):
        return [sum(x[t]*y[m ^ t] for t in (0, *_subsets(m))) for m in range(16)]

    def ratio(mask):
        return mul([sign(m & mask)*h[m] for m in range(16)], b)

    r, s, c = map(ratio, (a, d, a ^ d))
    rs, cr = mul(r, s), mul(c, r)
    if a.bit_count() <= 1 or (a ^ d).bit_count() <= 1:
        assert all(2*x >= y for x, y in zip(rs, cr))
    rb, sb, cb, rsb = (mul(y, b) for y in (r, s, c, rs))
    for m in range(16):
        # m is the set of omitted vertices in B. Local selections, in
        # order, are I, P, U, PU, V, PV, UV, PUV.
        w, f = rsb[m], b[m]
        q = 2*w - cb[m]
        hpart = [2*q, 0, 2*sb[m], 0, 2*rb[m], 0, 2*f, 0]
        single = [4*w, 0, sb[m], sb[m], rb[m], rb[m], 0, 0]
        last = [q+2*cb[m], q, 0, 0, 0, 0, -f, f]
        for i in range(8):
            assert hpart[i]+single[i]+last[i] == target[m + 16*(7-i)]
        # Compare both parity blocks on each input ab, including the
        # signs from a selection on B and the logical flip.
        selected = 15 ^ m
        for ab in range(4):
            mask = (a if ab & 1 else 0) ^ (d if ab & 2 else 0)
            phase = sign(mask & selected)
            for x in (-1, 1):
                p = x*sign(ab)
                diag = (last[0]+p*last[1])*phase
                flip = (last[6]+p*last[7])*phase
                if p == -1:
                    assert (diag, flip) == (2*cb[m]*phase, -2*f*phase)
                else:
                    copied = 2*cb[m]*sign((mask ^ a) & selected)
                    assert diag-copied == 2*(2*w-cb[m]*sign(a & selected))*phase
                    assert flip == 0


def check_lift():
    # Twice a transverse projector, completed by diagonal entries in
    # the opposite parity. Check its expansion in two Pauli axes.
    for offset in (0, 1):
        for phase in (1, -1, 1j, -1j):
            for ab in range(4):
                a, b = ab & 1, ab >> 1
                flip = phase if b == 0 else phase.conjugate()
                target = flip if a ^ b == offset else 0
                # X or Y on b, with matrix element flip, and X on a.
                # The second string is the first times signed ZZ.
                first = flip
                second = (-1)**offset * (1j*(-1)**a) * (1j*(-1)**b*flip)
                assert (first-second)/2 == target


def cubic(degrees=(3,)*6):
    """All labelled loopless cubic multigraphs. Exhaust the first live vertex."""
    if not any(degrees):
        yield ()
        return
    i = next(i for i, d in enumerate(degrees) if d)
    for ends in combinations_with_replacement(range(i+1, 6), degrees[i]):
        left = list(degrees)
        left[i] = 0
        for j in ends:
            left[j] -= 1
        if min(left) >= 0:
            for rest in cubic(tuple(left)):
                yield tuple((i, j) for j in ends) + rest


def block(n, edges):
    for v in range(n):
        seen = {int(v == 0)}
        while True:
            old = len(seen)
            for i, j in edges:
                if i != v and j != v and (i in seen or j in seen):
                    seen.update((i, j))
            if old == len(seen):
                break
        if len(seen) < n-1:
            return False
    return True


def graph6(n, edges):
    bits = ''.join(str(int((i, j) in edges)) for j in range(n) for i in range(j))
    return chr(n + 63) + ''.join(chr(63 + int(bits[i:i+6].ljust(6, '0'), 2))
                                 for i in range(0, len(bits), 6))


def residual():
    # At most two cross-colour edges. A split 1:5 or 3:3 is impossible
    # by cubic parity and the absence of bridges. Put the minority first.
    for minority in (0, 2):
        group = [p for p in permutations(range(6)) if max(p[:minority], default=-1) < minority]
        seen = set()
        for links in cubic():
            if links in seen:
                continue
            orbit = {tuple(sorted((min(p[i], p[j]), max(p[i], p[j])) for i, j in links))
                     for p in group}
            assert links in orbit and seen.isdisjoint(orbit)
            seen.update(orbit)
            n, edges = 6, set()
            for i, j in links:
                if i < minority <= j:
                    edges.add((i, j))
                else:
                    edges.update([(i, n), (j, n)])
                    n += 1
            if n >= 13 and len(edges) == n+3 and block(n, edges):
                yield graph6(n, edges)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit("Enable assertions and supply the block checker.")
    check_lift()
    for edges in range(16):
        for a in range(4):
            for d in range(4):
                check_reduction(edges, a, d)
    print("256 labelled graphs, 32768 stabilizer coefficients")
    rows = list(residual())
    print(Counter(ord(g[0])-63 for g in rows), flush=True)
    result = run([sys.argv[1]], input=''.join(g+'\n' for g in rows),
                 text=True, stdout=-1, check=True)
    assert int(result.stdout.split()[0]) == len(rows)
    print(result.stdout, end='')
