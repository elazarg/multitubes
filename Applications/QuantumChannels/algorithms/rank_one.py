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
    p: Circuit
    delta: Circuit  # uP - R
    x: tuple  # P +/- X
    y: tuple  # uP +/- Y
    d: tuple  # R +/- D

    @property
    def state(self):
        return _mix((1-self.u, self.p), (1-self.u, self.delta), (1, self.d[0]))

    def triples(self):
        """Write (P,A,D) as a positive combination of (1,a,d)."""
        u = self.u
        yield 1-u*u, 0, _mix((1/u, self.delta))
        for sign, node in zip((1, -1), self.d):
            yield 1, sign*u, _mix((1/(2*u), node))


def _leaf(i, u):
    def pauli(axis, c):
        return tuple(Circuit(2*c, "site", (i, axis, sign)) for sign in (1, -1))

    x = pauli("Z", Q(1))
    p = _mix((Q(1, 2), x[0]), (Q(1, 2), x[1]))
    zero = _mix((0, p))
    return _Message(u, p, zero, x, pauli("Y", u), pauli("X", u))


def _union(a, b):
    u, v = a.u, b.u
    w = (u+v)/(1+u*v)
    p = _mix((1+u*v, _prod(a.p, b.p)))
    x = _sum(_cross(a.x, b.x), _cross(a.y, b.y)[::-1])
    y = _sum(_cross(a.y, b.x), _cross(a.x, b.y))
    gap, plus, minus = [], [], []
    for h, d, c in a.triples():
        for k, e, f in b.triples():
            node = _prod(c, f)
            delta = (1+u*v-h*k-d*e)/w
            r = w*(1+u*v)-delta
            gap.append((delta, node))
            plus.append((r+d*k+h*e, node))
            minus.append((r-d*k-h*e, node))
    return _Message(w, p, _mix(*gap), x, y, (_mix(*plus), _mix(*minus)))


def _join(a, b):
    u, v = a.u, b.u
    if u+v+u*v > 1:
        return None
    w = u*(1+v)/(1-v)
    even = _mix((1-v, b.p), (1-v, b.delta), (Q(1, 2), b.d[0]), (Q(1, 2), b.d[1]))
    delta = _mix((1-v, _prod(a.delta, even)))
    extra = _mix((1-v, _prod(a.p, b.delta)), (1, _cross(a.x, b.d)[0]),
                 (u*v, _prod(a.delta, even)))
    p = _mix((1-v, _prod(a.p, b.p)), (1, extra))
    x = tuple(_mix((1, _prod(a.x[i], _mix((1-v, b.p), (1-v, b.delta), (1, b.d[i])))),
                   (u, _prod(a.delta, _mix((1-v*v, b.delta), (1, b.d[1-i]))))) for i in range(2))
    y = _sum(_cross(a.y, b.x), _cross(a.d, b.y)[::-1],
             _pair(_mix((w, extra), (v, _prod(a.delta, b.p)))))
    d = _sum(_cross(a.d, b.x), _cross(a.y, b.y),
             _pair(_mix((w, extra), (1, _prod(a.delta,
                        _mix((v, b.p), (v*(1-v), b.delta)))))))
    return _Message(w, p, delta, x, y, d)


def _compile(levels, tree):
    """Return the marked message, or None on failure."""
    levels = tuple(map(Q, levels))
    if not all(0 < t <= 1 for t in levels):
        raise ValueError("Use positive coherences at most one.")
    return _forest(levels, (tree,))[0]


def _forest(levels, trees):
    """Compile disjoint trees covering all sites with positive rational levels."""
    seen = set()
    messages = [_tree(levels, tree, seen) for tree in trees]
    if len(seen) != len(levels):
        raise ValueError("Missing sites.")
    return messages


def _tree(levels, tree, seen):
    stack = [(tree, False)]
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
    result, = messages
    return result


def prepare(levels, tree):
    """Return a circuit of trace 2^n, or None exactly when the colour test fails."""
    result = _compile(levels, tree)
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
