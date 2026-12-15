"""Thermal three-edge paths with independent internal coherences.

In a local stabilizer column the low two bits select internal sites i,j
and bits 4,8 select f,g, respectively, in the path f,i,j,g.
"""

from fractions import Fraction as F
from itertools import product
from math import prod

from attenuated_paths import column


def ratios(u, v):
    """Interior all-minus sum, two contact ratios, and the joint ratio."""
    u, v = F(u), F(v)
    a = 1-u-v-u*v
    if min(u, v, a) <= 0:
        raise ValueError("Need positive internal coherences with u + v + uv < 1")
    return a, (1+u-v+u*v)/a, (1-u+v+u*v)/a, (1+u+v-u*v)/a


def bounds(u, v, h1=1):
    """Largest feasible h0 for a given h1, and largest h1 allowing h0 = 1."""
    u, v, h1 = F(u), F(v), F(h1)
    a, r, s, c = ratios(u, v)
    limit = min(4, 2*s*(1+v), 2*r*(1+u))/a
    if not 1 <= h1 <= limit:
        raise ValueError("Infeasible multiplier on the closing column")
    return min(r*s/c, (s*(1-v)-h1*u*v)/(1+v), (r*(1-u)-h1*u*v)/(1+u)), limit


def common_weight(u, v):
    """Smallest possible common weight for the two local edge choices."""
    u, v = F(u), F(v)
    _, r, s, c = ratios(u, v)
    return max(c/(r*s), (1+v+u*v)/(s*(1-v)), (1+u+u*v)/(r*(1-u)))


def effective(direct, factors):
    """Largest weight on an exterior shortcut, allowing the two signs separately.

    Each factor is (h0, h1) for one branch. The maximum over an empty
    set of choices is zero. No paths and a direct edge gives weight one.
    """
    even, odd = F(1), F(0)
    for h0, h1 in factors:
        d0, d1 = 1/F(h0), 1/F(h1)
        even, odd = max(even*d0, odd*d1), max(even*d1, odd*d0)
    return even if direct else odd


def terms(u, v, h0, h1):
    """Yield (edge bit, weight, column, second column), bit None for a pair."""
    u, v, h0, h1 = map(F, (u, v, h0, h1))
    _, r, s, c = ratios(u, v)
    if not 1 <= h0 <= bounds(u, v, h1)[0]:
        raise ValueError("Infeasible pair of multipliers")
    i, j, f, g = 1, 2, 4, 8
    yield 0, h0, column(f, g), None
    yield 0, h0*u, column(f+i, g), None
    yield 0, h0*v, column(f, g+j), None
    yield 1, h1*u*v, column(-(f+j), -(g+i)), None

    t = r*s
    for mask, scale, end, need in ((j, v, f, s*v+h1*u*v),
                                   (i, u, g, r*u+h1*u*v), (i+j, u*v, 0, 0)):
        for b, p in enumerate(((c+t/h1)/(1/h0+1/h1), (t/h0-c)/(1/h0+1/h1))):
            if p*need:
                yield b, p*need/t, column(mask, end), None
            if p*(scale-need/t):
                yield b, p*(scale-need/t), column(mask), None

    left = [[s*(1-v)-h0*(1+v)-h1*u*v, f], [(s-h0)*u, f+i], [s*u*v, f+i+j]]
    right = [[r*(1-u)-h0*(1+u)-h1*u*v, g], [(r-h0)*v, g+j], [r*u*v, g+i+j]]
    yield from pair(left, right)


def pair(left, right):
    while left and right:
        w = min(left[-1][0], right[-1][0])
        if w:
            yield None, w, column(left[-1][1]), column(right[-1][1])
        for stack in left, right:
            stack[-1][0] -= w
            if not stack[-1][0]:
                stack.pop()
    assert not any(w for w, _ in left+right)


def parity(vectors):
    even, odd = F(1), F(0)
    for a, b in vectors:
        even, odd = a*even+b*odd, a*odd+b*even
    return even, odd


def joint_weight(paths):
    """Sufficient shortcut weight for a bundle with the direct edge present."""
    def side(data):
        even, odd = parity((1+v, u*v) for u, v in data)
        upper = prod(ratios(u, v)[2]*(1-v) for u, v in data)
        return even/(upper-odd)

    data = [(F(u), F(v)) for u, v in paths]
    return max(side(data), side([(v, u) for u, v in data]))


def joint_terms(paths):
    """Construct the two edge choices and pairs for a whole bundle at once."""
    data = [(F(u), F(v)) for u, v in paths]
    k = len(data)
    f, g = 4**k, 2*4**k
    h = 1/joint_weight(data)
    weights = [ratios(u, v) for u, v in data]
    ratio = prod(c/(r*s) for a, r, s, c in weights)
    plus = (1+ratio)/(1+1/h)
    assert 0 < plus <= 1

    def words():
        return product(range(4), repeat=k)

    for word in words():
        b = word.count(3) % 2
        w = prod((1, u, v, u*v)[d] for d, (u, v) in zip(word, data))
        x = f + sum((0, 1, 0, 2)[d]*4**i for i, d in enumerate(word))
        y = g + sum((0, 0, 2, 1)[d]*4**i for i, d in enumerate(word))
        yield b, w if b else h*w, column((-1)**b*x, (-1)**b*y), None

    def split(w, *generators):
        assert w >= 0
        for b, p in enumerate((plus, 1-plus)):
            if w*p:
                yield b, w*p, column(*generators), None

    budgets = {}
    for word in words():
        if any(word):
            key = tuple(d*4**i for i, d in enumerate(word) if d)
            budgets[key] = prod(r*s*(a, u, v, u*v)[d]
                                for d, (u, v), (a, r, s, c) in zip(word, data, weights))
    sides = [[], []]
    for flip, stack in enumerate(sides):
        near, far, end = (2, 1, g) if flip else (1, 2, f)
        rows = []
        for (u, v), (_, r, s, _) in zip(data, weights):
            if flip:
                u, v, s = v, u, r
            # Use I, K_near, K_both, I+K_far.
            rows.append(((s*(1-v), 1+v, u*v), (s*u, u, 0),
                         (s*u*v, 0, 0), (s*v, 0, -u*v)))
        for word in words():
            target, ordinary, closed = zip(*(row[d] for row, d in zip(rows, word)))
            even, odd = parity(zip(ordinary, closed))
            w = prod(target)-h*even-odd
            key = tuple(far*4**i for i, d in enumerate(word) if d == 3)
            x = end + sum((0, near, 3, 0)[d]*4**i for i, d in enumerate(word))
            if key:
                budgets[key] -= abs(w)
                yield from split(abs(w), *key, x if w > 0 else -x)
            else:
                assert w >= 0
                if w:
                    stack.append([w, x])
    for key, w in budgets.items():
        yield from split(w, *key)
    yield from pair(*sides)
