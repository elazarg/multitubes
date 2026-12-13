"""One-sided local tests for signed partition sums. See local-threshold.md.

Exact rational arithmetic. A True answer certifies strict positivity
after scaling the supplied levels by (1-delta)^3. False rules out
nonnegative corners at the original levels.
"""

from fractions import Fraction as Q
from math import prod


def _graph(n, interactions):
    g = [{} for _ in range(n)]
    for i, j, w in interactions:
        w = Q(w)
        if not (0 <= i < n and 0 <= j < n and i != j and -1 <= w < 1):
            raise ValueError("Use distinct valid endpoints and interaction in [-1,1).")
        if i in g[j]:
            raise ValueError("Duplicate edge.")
        g[i][j] = g[j][i] = w
    return g


def _bound(delta):
    if not 0 < delta < 1:
        raise ValueError("Expected 0 < delta < 1.")
    m = 1
    while (1 << m) * delta < 1:
        m += 1
    return m


def order(delta, degree):
    """Sufficient truncation order (also valid with nonuniform levels)."""
    delta = Q(delta)
    m = _bound(delta)
    if degree < 0:
        raise ValueError("Negative degree.")
    target = delta / (2 * 9**((degree + 1) * m))
    k = 1
    while (1 - delta)**k > target:
        k *= 2
    lo = k // 2
    while lo + 1 < k:
        mid = (lo + k) // 2
        if (1 - delta)**mid <= target:
            k = mid
        else:
            lo = mid
    return k


def _log_series(g, levels, sites, k):
    """Coefficients through order k of -log Z on one induced subgraph."""
    if not sites:
        return [Q(0)] * (k + 1)
    z = [Q(0)] * (min(k, len(sites)) + 1)

    def extend(start, chosen, weight):
        size = len(chosen)
        z[size] += weight
        if size == k:
            return
        for j in range(start, len(sites)):
            v = sites[j]
            edge = prod(g[v].get(u, 1) for u in chosen)
            if edge and levels[v]:
                extend(j + 1, chosen + (v,), -weight * levels[v] * edge)

    extend(0, (), Q(1))
    return _neglog(z + [Q(0)] * (k + 1 - len(z)))


def _connected(g, k):
    """Enumerate connected supports once, by increasing size."""
    layer = {frozenset((i,)) for i in range(len(g))}
    for size in range(1, k + 1):
        yield from layer
        if size == k or not layer:
            break
        layer = {s | {j} for s in layer for i in s for j in g[i] if j not in s}


def _rooted(g, levels, k):
    """Möbius inversion on connected supports, including repeated powers."""
    roots = [[Q(0)] * (k+1) for _ in g]
    mass = {}
    for support in _connected(g, k):
        vertices = tuple(support)
        value = _log_series(g, levels, vertices, k)
        for mask in range(1, (1 << len(vertices)) - 1):
            part = frozenset(v for i, v in enumerate(vertices) if mask >> i & 1)
            if part in mass:
                for j in range(len(part), k+1):
                    value[j] -= mass[part][j]
        mass[support] = value
        for v in support:
            for j in range(len(support), k+1):
                roots[v][j] += value[j]
    return roots


def rooted_masses(levels, interactions, k):
    """For each i return the truncated log mass of terms containing i."""
    if k < 1:
        raise ValueError("Use a positive truncation order.")
    g = _graph(len(levels), interactions)
    return [sum(row) for row in _rooted(g, tuple(map(Q, levels)), k)]


def _exp(a):
    """Exponential of a truncated series with zero constant term."""
    result = [Q(1)]
    for j in range(1, len(a)):
        result.append(sum(i * a[i] * result[j-i] for i in range(1, j+1)) / j)
    return result


def _neglog(z):
    """Minus log of a truncated series with constant term one."""
    a = [Q(0)]
    for j in range(1, len(z)):
        a.append(-z[j] - sum((i * a[i] * z[j-i] for i in range(1, j)), Q(0)) / j)
    return a


def _exp_upper(x, k):
    """Rational upper bound by Taylor summation and a geometric tail."""
    if x > 2 * k:
        return None
    total = term = Q(1)
    for i in range(1, 4 * k + 1):
        term *= x / i
        total += term
    return total + term


def _screen(levels, masses, delta, k):
    """A posteriori stopping criterion for -1 and 0 interactions."""
    ok = True
    for p, root in zip(levels, masses, strict=True):
        if not p:
            continue
        # 1 - exp(-L_i) = x p_i exp(A_i). One extra log coefficient
        # gives the exponent A_i through order k.
        msg = [-x for x in _exp([-x for x in root])[1:]]
        if sum(msg) >= 1:
            return False
        a = [-x for x in _neglog([x / p for x in msg])]
        bound = [a[j] + 2 * root[j] for j in range(k+1)]
        upper = _exp_upper(sum(bound), k)
        if upper is None or 2 * (upper - sum(_exp(bound[:k]))) > delta:
            ok = False
    return True if ok else None


def _small_test(g, levels):
    # The subset zeta transform gives all induced sums.
    values = [Q(1)]
    for i in range(len(g)):
        values.extend(-levels[i] * values[s] * prod(w for j, w in g[i].items() if s >> j & 1)
                      for s in range(1 << i))
    for i in range(len(g)):
        for s in range(1 << len(g)):
            if s >> i & 1:
                values[s] += values[s ^ (1 << i)]
    return min(values) > 0


def local_test(levels, interactions, delta):
    """Check the rooted log budgets on a graph of rational interactions.

    Edges are triples (i, j, w), with omitted pairs having w=1.
    For small inputs use full induced sums instead of a longer series.
    """
    levels = tuple(map(Q, levels))
    if any(p < 0 for p in levels):
        raise ValueError("Levels must be nonnegative.")
    if any(p > 1 for p in levels):
        return False
    g = _graph(len(levels), interactions)
    delta = Q(delta)
    m = _bound(delta)
    k = order(delta, max(map(len, g), default=0))
    q = tuple((1 - delta) * p for p in levels)
    if len(g) <= min(k, 14):
        return _small_test(g, q)
    if all(w in (-1, 0) for row in g for w in row.values()):
        j = 2
        while j < k:
            answer = _screen(q, _rooted(g, q, j+1), delta, j)
            if answer is not None:
                return answer
            j *= 2
    return all(sum(row) <= m for row in _rooted(g, q, k))


def ppt_interval(n, edges, error):
    """Bracket the uniform colour-PPT threshold to additive width error.

    Supply a simple bipartite graph. The worst-case dependence on
    inverse error is large. For small treewidth use graph_ppt.ppt.
    """
    eps = Q(error)
    if n < 1:
        raise ValueError("Expected a nonempty graph.")
    if not 0 < eps < 1:
        raise ValueError("Expected 0 < error < 1.")
    triples = [(i, j, -1) for i, j in edges]
    g = _graph(n, triples)
    colors = {}
    for i in range(n):
        if i in colors:
            continue
        colors[i] = 0
        queue = [i]
        for u in queue:
            for v in g[u]:
                if v not in colors:
                    colors[v] = colors[u] ^ 1
                    queue.append(v)
                elif colors[u] == colors[v]:
                    raise ValueError("The supplied graph is not bipartite.")
    degree = max(map(len, g), default=0)
    if degree == 0:
        return Q(1), Q(1)
    if eps * ((1 + eps) / (1 - eps))**degree >= 1:
        return Q(0), eps
    # For narrow graphs the exact elimination routine is much cheaper.
    # Bound the fill explicitly so this shortcut preserves the fixed-error bound.
    remaining = [set(row) for row in g]
    narrow = True
    for i, row in enumerate(remaining):
        if len(row) > 10:
            narrow = False
            break
        for j in row:
            remaining[j].remove(i)
            remaining[j].update(row - {j})
    if narrow:
        from graph_ppt import ppt

        low, high = Q(0), Q(1)
        while high - low > eps:
            p = (low + high) / 2
            if ppt([p] * n, [(i, j) for i, j, _ in triples]):
                low = p
            else:
                high = p
        return low, high
    delta = eps / 6
    low, high = Q(0), Q(1)
    while high - low > eps / 2:
        p = (low + high) / 2
        if local_test([p] * n, triples, delta):
            low = p
        else:
            high = p
    return low * (1 - delta)**3, high
