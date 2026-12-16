"""Classify full X/Y projections and construct local preparations over Gaussian rationals.

A coefficient dictionary represents the *bra* of the forbidden vector.
Site 0 is the low bit. Missing entries are zero.
"""

from dataclasses import dataclass
from fractions import Fraction as Q


@dataclass(frozen=True)
class G:
    """A Gaussian rational."""

    re: Q | int = 0
    im: Q | int = 0

    def __neg__(self):
        return G(-self.re, -self.im)

    def __add__(self, other):
        return G(self.re+other.re, self.im+other.im)

    def __mul__(self, other):
        return G(self.re*other.re-self.im*other.im, self.re*other.im+self.im*other.re)

    def bar(self):
        return G(self.re, -self.im)

    def norm2(self):
        return self.re**2+self.im**2


ONE = G(1)
I = G(0, 1)


def classify(n, coeff):
    """Return the cone type, bit reversal and blocks of tied coordinates."""
    words = [w for w, a in coeff.items() if a.norm2()]
    if not words or n < 1 or min(words) < 0 or max(words) >= 1 << n:
        raise ValueError("Need a nonzero bra on n >= 1 qubits")
    origin = words[0]
    columns = {}
    for i in range(n):
        col = bytes(((w ^ origin) >> i) & 1 for w in words)
        if any(col):
            columns[col] = columns.get(col, 0) | (1 << i)
    blocks = tuple(columns.values())
    m = len(blocks)
    full = sum(blocks) == (1 << n)-1
    if m == 0:
        return 'zero', origin, blocks
    if m == 1 and full:
        return 'slice', origin, blocks
    if m == 2 and full and len(words) == 3:
        return 'half', origin, blocks
    if len(words) == 1 << m:
        a = coeff[origin]
        for w in words:
            wdiff = w ^ origin
            if not wdiff:
                continue
            b = next(block for block in blocks if wdiff & block)
            if a*coeff[w] != coeff[origin ^ b]*coeff[w ^ b]:
                if m == 2 and full:
                    cross = a*coeff[origin ^ sum(blocks)]
                    cross = cross*(coeff[origin ^ blocks[0]]*coeff[origin ^ blocks[1]]).bar()
                    if not cross.im:
                        return 'half', origin, blocks
                return 'all', origin, blocks
        return 'subspace', origin, blocks
    return 'all', origin, blocks


def inverse(rows):
    """Rational elimination, returning None on singular input."""
    n = len(rows)
    a = [list(map(Q, row))+[Q(i == j) for j in range(n)] for i, row in enumerate(rows)]
    for j in range(n):
        k = next((k for k in range(j, n) if a[k][j]), None)
        if k is None:
            return None
        a[j], a[k] = a[k], a[j]
        a[j] = [x/a[j][j] for x in a[j]]
        for k in range(n):
            if k != j:
                a[k] = [x-a[k][j]*y for x, y in zip(a[k], a[j], strict=True)]
    return [row[n:] for row in a]


def pair_signal(x, lo, hi):
    """Four unnormalized correlations for (1,x) times (lo,hi), in low-bit order."""
    y = lo.bar()*hi
    return [4*x.re*y.re, 4*x.im*y.re, 4*x.re*y.im, 4*x.im*y.im]


def block(n, coeff, axes):
    """Give eight orthogonal products and a certified l1 radius in a four-entry block.

    Sites 0 and 1 must have a nonsingular face at the all-zero outside word,
    with nonzero entries 00, 10 and 01. The outside axis bits are X=0 and Y=1.
    Each product is a tuple of local amplitude pairs, to be normalized separately.
    """
    if n < 3 or not 0 <= axes < 1 << (n-2):
        raise ValueError("Need n >= 3 and an outside axis word")
    a, b, c, d = (coeff.get(j, G()) for j in range(4))
    if not (a*b*c).norm2() or a*d == b*c:
        raise ValueError("Reorder sites and bits to expose a nonsingular face")
    rays = [z for z in (ONE, I, ONE+I)
            if ((b*c+(-(a*d)))*z*(a*c).bar()).im]
    for r in range(1, 6):
        xs = [G(t*r)*z for z in rays[:2] for t in (1, 2)]
        base = [pair_signal(x, c+d*x, -(a+b*x)) for x in xs]
        if inverse(base) is not None:
            break
    else:
        raise AssertionError("No independent limiting directions")

    def prepare(x, sign, t):
        rest = [G(t*(sign if not i else 1))*(I if axes >> i & 1 else ONE)
                for i in range(n-2)]
        coeffs = [G(), G()]
        for w, value in coeff.items():
            term = value*x if w & 1 else value
            for i, u in enumerate(rest):
                if w >> (i+2) & 1:
                    term = term*u
            coeffs[w >> 1 & 1] = coeffs[w >> 1 & 1]+term
        lo, hi = coeffs[1], -coeffs[0]
        state = ((ONE, x), (lo, hi))+tuple((ONE, u) for u in rest)
        norm = (1+x.norm2())*(lo.norm2()+hi.norm2())*(1+t*t)**(n-2)
        if not norm:
            return None, None
        scale = sign*(2*t)**(n-2)/norm
        return [scale*q for q in pair_signal(x, lo, hi)], state

    t = Q(1)
    while True:
        items = [prepare(x, s, t) for s in (1, -1) for x in xs]
        rows, states = zip(*items, strict=True)
        inv = None if None in rows else inverse(rows[:4])
        if inv is not None:
            # Barycentre coefficients on the first four rows when the last
            # four each have weight one. Perturb these to fit each signed axis.
            bary = [-sum(row[i]*inv[i][j] for row in rows[4:] for i in range(4))
                    for j in range(4)]
            if min(bary) > 0:
                step = min(bary[j]/abs(row[j]) for row in inv for j in range(4) if row[j])
                bound = 4+sum(bary)+step*max(sum(map(abs, row)) for row in inv)
                return step/bound, states
        t /= 2


def _multiply(a, b):
    """Multiply multilinear spectator polynomials. Keys encode repeated and used bits."""
    out = {}
    for j, u in a.items():
        for k, v in b.items():
            key = j & k, j | k
            out[key] = out.get(key, G())+u*v
    return {k: v for k, v in out.items() if v.norm2()}


def _depends(a, b):
    """Spectators on which the rational function b/a depends."""
    active = 0
    for j in (*a, *b):
        active |= j
    deps = 0
    while active:
        bit = active & -active
        active ^= bit
        a0, a1, b0, b1 = ({j & ~bit: v for j, v in p.items() if bool(j & bit) == flag}
                          for p in (a, b) for flag in (False, True))
        if _multiply(a0, b1) != _multiply(a1, b0):
            deps |= bit
    return deps


def surjective(n, coeff, measured):
    """Test whether the full X/Y tensor with arbitrary spectator operators is onto."""
    if not 0 < measured < 1 << n:
        raise ValueError("Need a nonempty measured mask")
    sites = [1 << i for i in range(n) if measured >> i & 1]
    polys = {}
    for w, value in coeff.items():
        if not 0 <= w < 1 << n:
            raise ValueError("Out-of-range amplitude")
        if value.norm2():
            label = sum(1 << j for j, bit in enumerate(sites) if w & bit)
            polys.setdefault(label, {})[w & ~measured] = value
    kind, origin, blocks = classify(len(sites), {w: ONE for w in polys})
    if kind == 'all':
        return True
    if len(blocks) < 2:
        return False
    if len(polys) == 1 << len(blocks):
        a = polys[origin]
        for w in polys:
            if w == origin:
                continue
            b = next(block for block in blocks if (w ^ origin) & block)
            if _multiply(a, polys[w]) != _multiply(polys[origin ^ b], polys[w ^ b]):
                break
        else:
            return False
    if len(blocks) != 2 or sum(blocks) != (1 << len(sites))-1:
        return True
    u, v = blocks
    corner = next(w for w in polys if w ^ u in polys and w ^ v in polys)
    a, b, c = (polys[w] for w in (corner, corner ^ u, corner ^ v))
    if corner ^ u ^ v in polys:
        ad = _multiply(a, polys[corner ^ u ^ v])
        bc = _multiply(b, c)
        if ad.keys() != bc.keys():
            return True
        key = next(iter(ad))
        if (ad[key]*bc[key].bar()).im or any(ad[j]*bc[key] != bc[j]*ad[key] for j in ad):
            return True
    return bool(_depends(a, b) & _depends(a, c))
