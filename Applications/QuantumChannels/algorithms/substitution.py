"""Exact product certificates for the degree-seven theorem in joint-substitution.md.

Graphs are tuples of neighbour masks as in squarefree.py. A certificate is
a rational combination of product words. Lower/upper case indicates +/-.
x, y and d mean p plus the indicated letter. r means p-b+d. The other
two symbols p and b stand for individual vectors. Both p and p +/- d
are nonnegative combinations of the seven local generators.

This reference implementation is exponential in the core size. It uses
squarefree.certificate for the base cases, which may fail to find an
existing certificate. The stronger block and ten-terminal variants need
different preparations and are not implemented here.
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


def _outside(n, q):
    return tuple(0 if n >> i & 1 else a for i, a in enumerate(q))


@cache
def _restricted_ratio(g, n, q):
    """Coefficient of Z_{H-N}/Z_H."""
    s = _support(q)
    value = 0 if s & n or max(q, default=0) > 1 else _sign(g, s)
    while s:
        k = tuple(a-((s >> i) & 1) for i, a in enumerate(q))
        value -= _sign(g, s)*_restricted_ratio(g, n, k)
        s = (s-1) & _support(q)
    return value


@cache
def _slack(g, n, q):
    """Scalar remaining after bounding even selections separately."""
    value = _ratio(g, n, q)
    for a in _parts(q):
        k = _minus(q, a)
        u = _support(a) & n
        if u.bit_count() == 1:
            i = u.bit_length()-1
            value += _ratio(g, g[i], _outside(n, a))*_ratio(g, n, k)
        if u.bit_count() % 2 == 0:
            value -= _restricted_ratio(g, n, a)*_restricted_ratio(g, n, k)
    if value < 0:
        raise ValueError("The joint scalar estimate failed on this core.")
    return value


@cache
def _reserve(g, n, q):
    """Coefficient of R (1 + sum_i z_i r_i) F_0 minus the even part of F."""
    out = Counter()
    base = _outside(n, q)
    for i in _bits(n):
        if q[i] != 2:
            continue
        h, k = _delete(g, i), _drop(q, i)
        adj, rest = _omit(g[i], i), _omit(n, i)
        for a in _parts(k):
            j = _minus(k, a)
            scale = _ratio(h, adj, a)
            _add(out, _reserve(g, n, j[:i]+(1,)+j[i:]), scale)
            # The numerator of R now has a linear term multiplying z_i r_i F0.
            if _support(j) & rest:
                continue
            scale = _ratio(h, adj ^ rest, a)
            if not scale:
                continue
            for c in _parts(j):
                d = _minus(j, c)
                _add(out, coefficient(g, d[:i]+(0,)+d[i:]), scale*_ratio(h, adj, c))
        extra = _even(_even(coefficient(h, k), rest), adj)
        _add(out, {w[:i]+'b'+w[i:]: c for w, c in extra.items()})
        return out

    for a in _parts(base):
        scale = _slack(g, n, _minus(q, a))
        if scale:
            _add(out, coefficient(g, a), scale)
    # Average odd sign changes on each nonempty even selection U.
    for a in _parts(q):
        u = _support(a) & n
        if not u or u.bit_count() % 2:
            continue
        scale = _restricted_ratio(g, n, _minus(q, a))
        if not scale:
            continue
        terms = coefficient(g, a)
        part = u
        weight = Q(scale, 1 << (u.bit_count()-1))
        while part:
            if part.bit_count() % 2:
                _add(out, _flip(terms, part), weight)
            part = (part-1) & u
    return out


def _sectors(word, n):
    """Dephase on n and resolve in the computational basis."""
    for i in _bits(n):
        if word[i] not in 'xX':
            assert word[i] in 'pdDyY'
            for letter in 'xX':
                for w, p in _sectors(word[:i]+letter+word[i+1:], n ^ (1 << i)):
                    yield w, p/2
            return
    yield word, Q(1)


@cache
def coefficient(g, q):
    """Return a product certificate for [z^q] L/Z. Treat the result as read-only."""
    if len(q) != len(g) or any(a not in (0, 1, 2) for a in q):
        raise ValueError("Use one exponent in {0,1,2} per site.")
    if 2 not in q:
        return _base(g, q)
    v = q.index(2)
    h, k = _delete(g, v), _drop(q, v)
    n = _omit(g[v], v)
    out = Counter()
    for a in _parts(k):
        scale = _ratio(h, n, a)
        if not scale:
            continue
        j = _minus(k, a)
        terms = coefficient(g, j[:v]+(1,)+j[v:])
        if sum(j[i] for i in _bits(n)) > 1:
            _add(out, terms, scale)
            continue
        # The d signal is diagonal at N for zero or one neighbour power.
        # Twirl by the paired sign flip on the active neighbour and v.
        # On the d axis move the signed computational parity into b.
        active = _support(j[:v]+(1,)+j[v:]) & g[v]
        for word, value in terms.items():
            if word[v] not in 'dD':
                for w, p in _sectors(word, g[v] ^ active):
                    weight = scale*value*p
                    if not active:
                        out[w] += weight
                        continue
                    i = active.bit_length()-1
                    flipped = list(w)
                    if w[i] in 'dDyY':
                        flipped[i] = w[i].swapcase()
                    if w[v] in 'xXyY':
                        flipped[v] = w[v].swapcase()
                    out[w] += weight/2
                    out[''.join(flipped)] += weight/2
                continue
            for w, p in _sectors(word, g[v]):
                weight = scale*value*p
                parity = sum(w[i] == 'X' for i in _bits(g[v])) % 2
                letter = 'r' if w[v] == 'd' else 'R'
                out[w[:v]+letter+w[v+1:]] += weight
                if parity != (w[v] == 'D'):
                    out[w[:v]+'b'+w[v+1:]] += 2*weight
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
