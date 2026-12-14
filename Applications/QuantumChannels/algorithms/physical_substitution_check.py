"""Check substitution from circuit outputs against direct stabilizer expansions."""

from collections import defaultdict
from fractions import Fraction as Q

from independent_split_check import moments, signed
from rank_one import _compile
from rank_one_check import expand, expected, graph, trees
from squarefree import _tables


def check(tree, n):
    levels = [Q(1, 15+i) for i in range(n)]
    msg = _compile(levels, tree)
    p = msg.u
    assert 0 < p < 1
    # The exterior is a path a-i-c-j-b on sites 0,...,4.
    path = [(i, i+1) for i in range(4)]
    bg = [Q(1, i) for i in (8, 10, 12)]
    vals = moments(bg)
    _, sign, _ = _tables((2, 5, 2))
    r, s, c = (signed(sign, vals, m)/signed(sign, vals) for m in (1, 4, 5))
    k = c/(r*s)
    u = (1-p)/(1+p)
    x = u/2
    y = (u-x)/(1-u*k*x)
    z = k*x*y
    assert 0 < x < 1 and 0 < y < 1 and 1-x-y+z == p*(1+x+y+z)
    assert p*(1+2*z)-p*p == p*(1+p)*(x+y+z)
    assert -p*z-p*p*z == -p*(1+p)*z
    # Bound the first root from below, also when x+y exceeds one.
    low = max(1, 1/(x+y))
    high = 1/max(x, y)
    assert low < high and 1-low*(x+y)+low**2*z > 0 > 1-high*(x+y)+high**2*z
    assert x+y+z > 1/low**2
    ext = [x/r, *bg, y/s]
    core = expected(ext+[p], path+[(0, 5), (4, 5)])
    marks, edges = graph(tree)
    edges = path+[(i+5, j+5) for i, j in edges]+[(i, j+5) for i in (0, 4) for j in marks]
    target = expected(ext+levels, edges)
    # Trace coordinates on the core have one extra factor two.
    # Recover signals as half-differences and the corrected even term from P,delta.
    replacements = {}
    for key, pair, scale in [((1, 0), msg.d, p), ((1, 1), msg.y, p), ((0, 1), msg.x, 1)]:
        a, b = map(expand, pair)
        replacements[key] = {j: (a.get(j, 0)-b.get(j, 0))/(2*scale) for j in a.keys() | b}
    a, b = expand(msg.p), expand(msg.delta)
    replacements[0, 0] = {j: a.get(j, 0)-p*b.get(j, 0) for j in a.keys() | b}
    out = defaultdict(Q)
    for (i, j), value in core.items():
        for (l, m), coef in replacements[i >> 5, j >> 5].items():
            if coef:
                out[(i & 31) | l << 5, (j & 31) | m << 5] += value*coef/2
    assert out == target
    assert sum((-1)**i.bit_count()*v*(-1)**((i & j).bit_count()//2)
               for (i, j), v in target.items()) == 0
    return len(out)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    entries = [check(tree, n) for n in range(1, 6) for tree in trees(0, n)]
    print(len(entries), 'expressions,', sum(entries), 'Pauli coefficients OK')
