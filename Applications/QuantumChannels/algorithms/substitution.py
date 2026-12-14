"""Exact product certificates for the substitution theorem in substitution.md.

Graphs are tuples of neighbour masks as in squarefree.py. A certificate is
a rational combination of product words. Lower/upper case indicates +/-.
x, y and d mean p plus the indicated letter. r means p-b+d. The other
two symbols p and b stand for individual vectors. Both p and p +/- d
are nonnegative combinations of the seven local generators.

This reference implementation is exponential in the core size. It uses
squarefree.certificate for the base cases, which may fail to find an
existing certificate.
"""

from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product

from squarefree import certificate


def _bits(mask):
    return (i for i in range(mask.bit_length()) if mask >> i & 1)


def _parts(q):
    return product(*(range(a+1) for a in q))


def _minus(q, k):
    return tuple(a-b for a, b in zip(q, k))


def _drop(q, v):
    return q[:v] + q[v+1:]


def _omit(a, v):
    low = (1 << v)-1
    return (a & low) | ((a >> 1) & ~low)


def _delete(g, v):
    return tuple(_omit(a, v) for a in _drop(g, v))


def _support(q):
    return sum(1 << i for i, a in enumerate(q) if a)


def _add(out, terms, scale=1):
    if scale:
        for word, value in terms.items():
            out[word] += scale*value


def _flip(terms, mask):
    return {''.join(a.swapcase() if mask >> i & 1 and a.lower() in 'dyr' else a
                    for i, a in enumerate(word)): c for word, c in terms.items()}


def _even(terms, mask):
    out = Counter()
    _add(out, terms, Q(1, 2))
    _add(out, _flip(terms, mask), Q(1, 2))
    return out


def _sign(g, s):
    return (-1)**(s.bit_count()+sum((g[i] & s).bit_count() for i in _bits(s))//2)


@cache
def _ratio(g, mask, q):
    """Coefficient of Z with mask signs reversed, divided by Z."""
    s = _support(q)
    value = _sign(g, s)*(-1)**((s & mask).bit_count()) if max(q, default=0) <= 1 else 0
    while s:
        k = tuple(a-((s >> i) & 1) for i, a in enumerate(q))
        value -= _sign(g, s)*_ratio(g, mask, k)
        s = (s-1) & _support(q)
    return value


def _base(g, q):
    """Resolve signed stabilizer columns in product bases, including omitted sites."""
    active = list(_bits(_support(q)))
    h = tuple(sum(((g[i] >> j) & 1) << k for k, j in enumerate(active)) for i in active)
    columns = certificate(h)
    if columns is None:
        raise ValueError("No squarefree certificate found by the base solver.")
    out = Counter()
    for weight, column in columns:
        axes = ['d' if a else 'x' for a in q]
        rules = []
        for subset, sign in column.items():
            s = sum(1 << active[i] for i in _bits(subset))
            z = sum(((m & s).bit_count() % 2) << i for i, m in enumerate(g))
            for i in _bits(s | z):
                axes[i] = 'pxdy'[2*((s >> i) & 1)+((z >> i) & 1)]
            phase = _sign(g, s)*(-1)**(s.bit_count()+(s & z).bit_count()//2)
            rules.append((s | z, sign*phase))
        for signs in range(1 << len(g)):
            if all((-1)**((mask & signs).bit_count()) == sign for mask, sign in rules):
                word = ''.join(a.upper() if signs >> i & 1 else a for i, a in enumerate(axes))
                out[word] += Q(weight*len(column), 1 << len(g))
    return out


@cache
def _reserve(g, n, q):
    """Coefficient of R F_0 minus the even part of F at the neighbours n."""
    out = Counter()
    for i in _bits(n):
        if q[i] != 2:
            continue
        h, k = _delete(g, i), _drop(q, i)
        for a in _parts(k):
            scale = _ratio(h, _omit(g[i], i), a)
            j = _minus(k, a)
            _add(out, _reserve(g, n, j[:i]+(1,)+j[i:]), scale)
        extra = _even(_even(coefficient(h, k), _omit(n, i)), _omit(g[i], i))
        _add(out, {w[:i]+'b'+w[i:]: c for w, c in extra.items()})
        return out

    s = _support(q) & n
    size = s.bit_count()
    if not size:
        return out
    # At two sites, instead of r_i r_j + r_j r_i use c_ij + r_ij.
    for i in _bits(s):
        if size == 2:
            break
        part = s ^ (1 << i)
        for a in _parts(tuple(0 if n >> j & 1 else m for j, m in enumerate(q))):
            k = list(_minus(q, a))
            k[i] = 0
            scale = _ratio(g, g[i], a)
            if not scale:
                continue
            terms = coefficient(g, tuple(k))
            if part:
                # Two sites remain. Average the two odd sign choices.
                for j in _bits(part):
                    _add(out, _flip(terms, 1 << j), Q(scale, 2))
            else:
                _add(out, terms, scale)

    if size == 2:
        for i in _bits(s):
            _add(out, _flip(coefficient(g, q), 1 << i), Q(1, 2))
    if size >= 2:
        # Remaining positive terms r_U c_{S-U} F0, |U| >= 2.
        u = s
        while u:
            if u.bit_count() >= 2:
                mask = 0
                for i in _bits(u):
                    mask ^= g[i]
                base = tuple(0 if n >> i & 1 else m for i, m in enumerate(q))
                for a in _parts(base):
                    scale = _ratio(g, mask, a)*(2 if size == 2 else 1)
                    if not scale:
                        continue
                    k = list(_minus(q, a))
                    for i in _bits(u):
                        k[i] = 0
                    # Average all sign choices to retain only c_{S-U} F0.
                    terms = coefficient(g, tuple(k))
                    for i in _bits(s ^ u):
                        terms = _even(terms, 1 << i)
                    _add(out, terms, scale)
            u = (u-1) & s
    return out


@cache
def coefficient(g, q):
    """Return a product certificate for [z^q] L/Z. Treat the result as read-only."""
    if len(q) != len(g) or any(a not in (0, 1, 2) for a in q):
        raise ValueError("Use one exponent in {0,1,2} per site.")
    if 2 not in q:
        return _base(g, q)
    v = q.index(2)
    if g[v].bit_count() > 3:
        raise ValueError("Only expand sites of degree at most three.")
    h, k = _delete(g, v), _drop(q, v)
    n = _omit(g[v], v)
    out = Counter()
    for a in _parts(k):
        scale = _ratio(h, n, a)
        if not scale:
            continue
        j = _minus(k, a)
        terms = coefficient(g, j[:v]+(1,)+j[v:])
        for word, value in terms.items():
            if _support(j) & n:
                out[word] += scale*value
            else:
                # This coefficient factors through the d axis at v.
                assert word[v] in 'dD'
                letter = 'r' if word[v] == 'd' else 'R'
                out[word[:v]+letter+word[v+1:]] += scale*value
    for word, value in _reserve(h, n, k).items():
        out[word[:v]+'b'+word[v:]] += value
    return out


def prepare(levels, edges, trees):
    """Compile positive rational levels on a nonempty bipartite core.

    Number the core vertices in order of trees and the physical sites by
    their position in levels. Use each physical site once. Return None
    on PPT failure, or raise ValueError for unsupported inputs.
    """
    from rank_one import _forest, _mix, _prod

    levels = tuple(map(Q, levels))
    trees = tuple(trees)
    if not trees or any(not 0 < t <= 1 for t in levels):
        raise ValueError("Use a nonempty core and positive levels at most one.")
    n = len(trees)
    adj = [0]*n
    for i, j in edges:
        if not (0 <= i < n and 0 <= j < n) or i == j or adj[i] >> j & 1:
            raise ValueError("Give each edge of a simple core once.")
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    g = tuple(adj)
    colours = {}
    for i in range(n):
        if i in colours:
            continue
        colours[i] = 0
        stack = [i]
        while stack:
            v = stack.pop()
            for j in _bits(g[v]):
                if j not in colours:
                    colours[j] = 1-colours[v]
                    stack.append(j)
                elif colours[j] == colours[v]:
                    raise ValueError("Use a bipartite core.")
    messages = _forest(levels, trees)
    if None in messages:
        return None
    # Subset sums give every induced all-minus value at once.
    z = [Q(_sign(g, s)) for s in range(1 << n)]
    for i, m in enumerate(messages):
        for s in range(1 << n):
            if s >> i & 1:
                z[s] *= m.u
    for i in range(n):
        for s in range(1 << n):
            if s >> i & 1:
                z[s] += z[s ^ (1 << i)]
    if min(z) < 0:
        return None

    h = tuple(1 if isinstance(tree, int) else 2 for tree in trees)
    weights = Counter()
    for q in _parts(h):
        u = sum(1 << i for i in range(n) if q[i] < h[i])
        factor = z[u]
        for a, m in zip(q, messages):
            factor *= m.u**a
        if factor:
            _add(weights, coefficient(g, q), factor)

    tables = []
    for m in messages:
        table = {'b': _mix((1/m.u, m.delta)), 'p': m.p}
        for k in (0, 1):
            x, y, d, r = 'xydr' if k == 0 else 'XYDR'
            table[x] = m.x[k]
            table[y] = _mix((1/m.u, m.y[k]))
            table[r] = _mix((1/m.u, m.d[k]))
            table[d] = _mix((1, table[r]), (1, table['b']))
        tables.append(table)

    def physical(word):
        value = tables[0][word[0]]
        for i in range(1, n):
            value = _prod(value, tables[i][word[i]])
        return value
    return _mix(*[(c, physical(w)) for w, c in weights.items()])
