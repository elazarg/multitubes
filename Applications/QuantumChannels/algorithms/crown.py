"""Linear scans for thermal graph states on bicliques minus a matching.

Vertices are listed left first, then right. The first 'removed' indices
of one colour are paired with the same indices of the other colour.
"""

from collections.abc import Sequence
from fractions import Fraction
from functools import cache
from math import prod

if __package__:
    from .complete_bipartite import Flip, _coin, _levels
else:
    from complete_bipartite import Flip, _coin, _levels


def _sites(left, right, removed):
    if not 0 <= removed <= min(len(left), len(right)):
        raise ValueError("The missing pairs must fit both colours.")
    return ([(i, len(left) + i) for i in range(removed)]
            + [(i, None) for i in range(removed, len(left))]
            + [(None, len(left) + i) for i in range(removed, len(right))])


def _weights(levels, site):
    i, j = site
    yield 0, 1
    if i is not None:
        yield 1, levels[i]
    if j is not None:
        yield 2, levels[j]
    if i is not None and j is not None:
        yield 3, levels[i] * levels[j]


def _passes(levels, sites):
    active = [tuple(i if i is not None and levels[i] else None for i in pair)
              for pair in sites]
    left = [i for i, _ in active if i is not None]
    right = [j for _, j in active if j is not None]
    if not left or not right:
        return True
    pairs = [(i, j) for i, j in active if i is not None and j is not None]
    if min(len(left), len(right)) == 1 and pairs:
        # Drop the isolated opposite endpoint, leaving a star.
        i, j = pairs[0]
        if len(left) == 1:
            right.remove(j)
        else:
            left.remove(i)
        if not left or not right:
            return True
        active = [(i, None) for i in left] + [(None, j) for j in right]
    if len(left) == len(right) == len(pairs) == 2:
        return all(levels[i] + levels[j] + levels[i] * levels[j] <= 1
                   for i in left for j in right if (i, j) not in pairs)
    remaining = len(left) + len(right)
    # A prefix may include just the first member of a missing pair.
    dp = [1, 0, 0, 0]
    for site in active:
        if site == (None, None):
            continue
        for prefix in ([(site[0], None), site] if None not in site else [site]):
            new = [0] * 4
            for bits, mass in _weights(levels, prefix):
                for old, value in enumerate(dp):
                    new[old ^ bits] += (-1 if bits else 1) * mass * value
            remaining -= 1
            value = new[0] + new[1] + new[2] - new[3]
            if value < 0 or (remaining and not value):
                return False
        dp = new
    return True


def separable(left, right, removed):
    """Decide full separability for independent dephasing on this graph."""
    return _passes(_levels(left) + _levels(right), _sites(left, right, removed))


# Read a pair with a hidden selection S and visible column label T.
# The counters distinguish zero, odd, and positive even.
_MODES = ("empty", "top", "L", "R", "ld", "rd", "stripL", "stripR", "core",
          "crossL", "crossR", "firstL", "firstR")
_INITIAL = {(mode, 0, 0, 0, False): 1 for mode in _MODES}


@cache
def _steps(state, bits):
    mode, l, r, d, seen = state
    i = 1 + l % 2
    j = 1 + r % 2
    k = 1 + d % 2
    if bits == 1:
        l = i
    if bits == 2:
        r = j
    if bits == 3:
        d = k
    first = bits == 3 and state[3] == 0
    if mode in ("L", "R", "ld", "rd"):
        selected = {"L": 1, "R": 2, "ld": 3, "rd": 3}[mode]
        visible = 1 if mode in ("L", "ld") else 2
        out = [(0, (mode, l, r, d, seen), 1)]
        if bits == selected:
            out.append((visible, (mode, l, r, d, True), -1))
        return out
    options = {
        "empty": 0, "top": bits,
        "stripL": bits if bits != 1 else 0,
        "stripR": bits if bits != 2 else 0,
        "core": 3 if bits == 3 else 0,
        "crossL": (0, 0, 2, 1)[bits],
        "crossR": (0, 1, 0, 2)[bits],
        "firstL": (1 if first else 2) if bits == 3 else 0,
        "firstR": (2 if first else 1) if bits == 3 else 0,
    }
    return [(options[mode], (mode, l, r, d, seen), 1)]


def _finish(state):
    mode, l, r, d, seen = state
    a, b = l + d, r + d
    sign = (-1) ** (a + b + a * b - d)
    if mode == "empty":
        return sign
    if not a or not b:
        return sign if seen and mode == ("L" if a else "R") else 0
    if mode == "top":
        return 1
    if sign == -1:
        return 0
    strip_l = bool(l and not b % 2)
    strip_r = bool(r and not a % 2)
    if mode in ("L", "R"):
        return int(seen and (strip_l if mode == "L" else strip_r))
    if mode == "stripL":
        return int(strip_l and bool(d))
    if mode == "stripR":
        return int(strip_r and not strip_l and bool(d))
    if mode == "core":
        return int(strip_l and strip_r and bool(d))
    if not d:
        return 0
    if d % 2 == 0:
        return -int(mode in ("firstL", "firstR"))
    if mode == "ld":
        return int(seen and (not r or strip_r))
    if mode == "rd":
        return int(seen and (not l or strip_l))
    if mode == "crossL":
        return -int(bool(r) and not strip_r)
    if mode == "crossR":
        return -int(bool(l) and not strip_l)
    return 0


def _advance(vector, weights):
    out = [{} for _ in range(4)]
    for old, value in vector.items():
        for bits, factor in weights:
            for visible, new, sign in _steps(old, bits):
                row = out[visible]
                row[new] = row.get(new, 0) + sign * value * factor
    return out


def _suffix(weights):
    states = [set(_INITIAL)]
    for row in weights:
        states.append({new for old in states[-1] for bits, _ in row
                       for _, new, _ in _steps(old, bits)})
    tails = [{} for _ in states]
    tails[-1] = {s: _finish(s) for s in states[-1]}
    for i in reversed(range(len(weights))):
        tails[i] = {s: sum(sign * w * tails[i + 1][new] for b, w in weights[i]
                           for _, new, sign in _steps(s, b)) for s in states[i]}
    return tails


def _choose(levels, sites, flip):
    weights = [tuple(_weights(levels, s)) for s in sites]
    tails = _suffix(weights)
    vector = _INITIAL
    selection = []
    for i, row in enumerate(weights):
        options = _advance(vector, row)
        masses = [sum(v * tails[i + 1][s] for s, v in opt.items()) for opt in options]
        total = sum(masses)
        assert total > 0 and min(masses) >= 0
        for j, m in enumerate(masses):
            if m and (m == total or flip(Fraction(m, total))):
                vector = options[j]
                selection.append(j)
                break
            total -= m
    return selection


def _parts(sites, selection):
    l, r, dl, dr = [], [], [], []
    for (i, j), b in zip(sites, selection, strict=True):
        if b == 1:
            l.append(i)
        if b == 2:
            r.append(j)
        if b == 3:
            dl.append(i)
            dr.append(j)
    a, b = len(l) + len(dl), len(r) + len(dr)
    if not a or not b:
        return [[i] for i in l + r], False
    if (a + b + a * b - len(dl)) % 2:
        return [l + r + dl + dr], False
    if l and not b % 2:
        return [l, r + dl + dr], True
    if r and not a % 2:
        return [r, l + dl + dr], True
    if not len(dl) % 2:
        return [dl[:1] + dr[1:], dr[:1] + dl[1:]], True
    return [dl + r, dr + l], True


def _product(left, right, removed, parts, split, flip):
    n = left + right
    axes = ["Z"] * n
    signs = [1 if flip(Fraction(1, 2)) else -1 for _ in range(n)]
    outside = [1, 1]
    for group in parts:
        for i in group:
            axes[i] = "X"
    for i in range(n):
        if axes[i] == "Z":
            outside[i >= left] *= signs[i]
    for group in parts:
        members = set(group)
        a = sum(i < left for i in group)
        b = len(group) - a
        edges = a * b
        current = prod(signs[i] for i in group) * outside[0] ** (b % 2) * outside[1] ** (a % 2)
        odd = 0
        for i in group:
            mate = None
            if i < removed:
                mate = left + i
            if left <= i < left + removed:
                mate = i - left
            if mate is not None and axes[mate] == "Z":
                current *= signs[mate]
            if i < left and mate in members:
                edges -= 1
            if ((b if i < left else a) - (mate in members)) % 2:
                axes[i] = "Y"
                odd += 1
        target = (-1) ** (edges + odd // 2)
        if split:
            target *= -(-1) ** (edges + len(group))
        signs[group[0]] *= target * current
    return "".join(axes), tuple(signs)


def sample_product(left: Sequence[Fraction | int], right: Sequence[Fraction | int],
                   removed: int, *, flip: Flip = _coin) -> tuple[str, tuple[int, ...]]:
    """Draw axes and signs, left then right, or raise ValueError on entanglement."""
    levels = _levels(left) + _levels(right)
    sites = _sites(left, right, removed)
    if not _passes(levels, sites):
        raise ValueError("The state is entangled.")
    parts, split = _parts(sites, _choose(levels, sites, flip))
    return _product(len(left), len(right), removed, parts, split, flip)
