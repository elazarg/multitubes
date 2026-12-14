"""Product-state sampling on bipartite graphs of rank-width one.

An expression is an integer site, ("union", left, right) or ("join", left,
right). Union keeps both marked sets. Join adds every edge between the
marked sets and keeps the left one. Compile using positive rational levels.
See rank-one.md for the proof and for deleting zero sites.
"""

from dataclasses import dataclass
from fractions import Fraction as Q


@dataclass(frozen=True, slots=True, eq=False)
class Circuit:
    """A nonnegative combination of product projectors with trace weight."""

    weight: Q
    op: str
    args: tuple

    def draw(self, randrange):
        """Draw one product as a dictionary of (axis, sign) by site."""
        if not self.weight:
            raise ValueError("Cannot sample the zero operator.")
        state = {}
        stack = [self]
        while stack:
            node = stack.pop()
            if node.op == "site":
                i, axis, sign = node.args
                state[i] = (axis, sign)
            elif node.op == "product":
                stack.extend(node.args)
            else:
                # Choose branches in proportion to their traces.
                remaining = node.weight
                for coeff, child in node.args:
                    p = coeff*child.weight/remaining
                    if randrange(p.denominator) < p.numerator:
                        stack.append(child)
                        break
                    remaining -= coeff*child.weight
        return state


def _mix(*terms):
    return Circuit(sum(c*x.weight for c, x in terms), "sum", terms)


def _prod(x, y):
    return Circuit(x.weight*y.weight, "product", (x, y))


def _sum(*pairs):
    return tuple(_mix(*[(1, p[i]) for p in pairs]) for i in range(2))


def _pair(x):
    return x, x


def _cross(x, y):
    """Given C +/- X and D +/- Y return CD +/- XY."""
    return tuple(_mix((Q(1, 2), _prod(x[0], y[i])),
                      (Q(1, 2), _prod(x[1], y[1-i]))) for i in range(2))


@dataclass(slots=True)
class _Message:
    u: Q
    f: Circuit
    h: Circuit
    gap: Circuit  # k - h
    x: tuple  # P +/- X
    y: tuple  # Q +/- Y
    d: tuple  # R +/- D

    @property
    def k(self):
        return _mix((1, self.h), (1, self.gap))

    @property
    def state(self):
        return _mix((1-self.u, self.f), (1, self.d[0]))


def _leaf(i, u):
    def pauli(axis, c):
        return tuple(Circuit(2*c, "site", (i, axis, sign)) for sign in (1, -1))

    x = pauli("Z", Q(1))
    f = _mix((Q(1, 2), x[0]), (Q(1, 2), x[1]))
    zero = _mix((0, f))
    return _Message(u, f, zero, zero, x, pauli("Y", u), pauli("X", u))


def _union(a, b):
    u, v = a.u, b.u
    w = (u+v)/(1+u*v)
    f = _mix((1+u*v, _prod(a.f, b.f)))
    h = _mix((1-v, _prod(a.h, b.f)), (1-u, _prod(a.f, b.h)), (2, _prod(a.h, b.h)))
    # k' - h' using the positive difference RS - DE.
    r = _mix((Q(1, 2), a.d[0]), (Q(1, 2), a.d[1]))
    s = _mix((Q(1, 2), b.d[0]), (Q(1, 2), b.d[1]))
    gap = _mix((1, _cross(a.d, b.d)[1]),
               (1-v, _prod(a.gap, b.f)), (1-u, _prod(a.f, b.gap)),
               (2, _prod(a.gap, b.k)), (2, _prod(a.h, b.gap)),
               (2, _prod(a.k, s)), (2, _prod(r, b.k)))
    x = _sum(_cross(a.x, b.x), _cross(a.y, b.y)[::-1])
    y = _sum(_cross(a.y, b.x), _cross(a.x, b.y))
    d = tuple(_mix((1-v, _prod(a.d[i], b.f)), (1-u, _prod(a.f, b.d[i])),
                   (1, _prod(a.d[i], b.d[i]))) for i in range(2))
    return _Message(w, f, h, gap, x, y, d)


def _join(a, b):
    u, v = a.u, b.u
    if u+v+u*v > 1:
        return None
    w = u*(1+v)/(1-v)
    kph = _mix((2, a.h), (1, a.gap))
    s = _mix((Q(1, 2), b.d[0]), (Q(1, 2), b.d[1]))
    extra = _mix((1, _prod(kph, b.k)), (1, _cross(a.x, b.d)[0]))
    f = _mix((1-v, _prod(a.f, b.f)), (1, extra))
    h = _mix((1, _prod(kph, s)), (1-v, _prod(a.h, b.f)))
    gap = _mix((1-v, _prod(a.gap, b.f)), (1, _prod(kph, b.k)))
    x = tuple(_mix((1, _prod(a.x[i], _mix((1-v, b.f), (1, b.d[i])))),
                   (1, _prod(kph, _mix((1, b.d[1-i]), (1, b.k))))) for i in range(2))
    y = _sum(_cross(a.y, b.x), _cross(a.d, b.y)[::-1],
             _pair(_mix((w, extra), (1, _prod(a.gap, b.gap)), (2, _prod(a.h, b.k)))))
    d = _sum(_cross(a.d, b.x), _cross(a.y, b.y),
             _pair(_mix((w, extra), (1, _prod(a.gap, b.h)))))
    return _Message(w, f, h, gap, x, y, d)


def prepare(levels, tree):
    """Return a circuit of trace 2^n, or None exactly when the colour test fails."""
    levels = tuple(map(Q, levels))
    if not all(0 < t <= 1 for t in levels):
        raise ValueError("Use positive coherences at most one.")
    stack = [(tree, False)]
    seen = set()
    messages = []
    while stack:
        node, combine = stack.pop()
        if isinstance(node, int):
            if node in seen or not 0 <= node < len(levels):
                raise ValueError("Use each site once.")
            seen.add(node)
            messages.append(_leaf(node, levels[node]))
        else:
            operation, left, right = node
            if operation not in ("union", "join"):
                raise ValueError("Expected union or join.")
            if combine:
                b, a = messages.pop(), messages.pop()
                if a is None or b is None:
                    messages.append(None)
                else:
                    messages.append((_union if operation == "union" else _join)(a, b))
            else:
                stack.extend(((node, True), (right, False), (left, False)))
    if len(seen) != len(levels):
        raise ValueError("Missing sites.")
    result, = messages
    return None if result is None else result.state


def expression(n, edges):
    """Build an expression by removing isolated vertices, leaves and false twins."""
    if n < 1:
        raise ValueError("Use at least one site.")
    adj = {i: set() for i in range(n)}
    for i, j in edges:
        if i not in adj or j not in adj or i == j or j in adj[i]:
            raise ValueError("Give each edge of a simple graph once.")
        adj[i].add(j)
        adj[j].add(i)
    trees = {i: i for i in adj}
    components = []
    while adj:
        rows = {}
        for i, neighbours in adj.items():
            if not neighbours:
                components.append(trees[i])
                break
            if len(neighbours) == 1:
                parent, = neighbours
                trees[parent] = "join", trees[parent], trees[i]
                break
            key = frozenset(neighbours)
            if key in rows:
                parent = rows[key]
                trees[parent] = "union", trees[parent], trees[i]
                break
            rows[key] = i
        else:
            raise ValueError("The graph is outside the bipartite rank-width-one class.")
        for j in adj.pop(i):
            adj[j].remove(i)
    tree = components.pop()
    while components:
        tree = "union", tree, components.pop()
    return tree


def sampler(levels, edges):
    """Return a function of randrange for a product draw, or None on PPT failure.

    Only the induced active graph must be bipartite of rank-width at most one.
    The edge-list preprocessing here is separate from the linear circuit bound.
    """
    levels = tuple(map(Q, levels))
    if any(not 0 <= t <= 1 for t in levels):
        raise ValueError("Use coherences in [0,1].")
    sites = [i for i, t in enumerate(levels) if t]
    ids = {v: i for i, v in enumerate(sites)}
    flags = {i: [] for i, t in enumerate(levels) if not t}
    active, seen = [], set()
    for i, j in edges:
        if (not 0 <= i < len(levels) or not 0 <= j < len(levels)
                or i == j or (min(i, j), max(i, j)) in seen):
            raise ValueError("Give each edge of a simple graph once.")
        seen.add((min(i, j), max(i, j)))
        if i in ids and j in ids:
            active.append((ids[i], ids[j]))
        elif i in ids:
            flags[j].append(i)
        elif j in ids:
            flags[i].append(j)
    if sites:
        state = prepare([levels[i] for i in sites], expression(len(sites), active))
        if state is None:
            return None

    def draw(randrange):
        result = {sites[i]: v for i, v in state.draw(randrange).items()} if sites else {}
        for i, neighbours in flags.items():
            bit = randrange(2)
            result[i] = ("Z", 1 - 2*bit)
            if bit:
                for j in neighbours:
                    axis, sign = result[j]
                    if axis != "Z":
                        result[j] = axis, -sign
        return result

    return draw
