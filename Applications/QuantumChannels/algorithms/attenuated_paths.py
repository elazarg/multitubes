"""Branch preparations for a three-edge path with weights in [0,1].

Rows of local columns are indexed by the endpoint bits f,g. The two low
selection bits are u,v in path order f,u,v,g. Values are coefficients of K.
"""

from fractions import Fraction


def column(*generators):
    out = {0: 1}
    for gen in generators:
        other = {s ^ abs(gen): a if gen > 0 else -a for s, a in out.items()}
        assert out.keys().isdisjoint(other)
        out.update(other)
    return out


def branch(a, b, c):
    """Return shortcut weight and the three lists of weighted local columns.

    The first list uses the shortcut, the second removes it, and each item
    of the last list has one column per strict order, with the same diagonal.
    """
    assert 0 <= min(a, b, c) <= max(a, b, c) <= 1
    a, b, c = map(Fraction, (a, b, c))
    t = 1 + min(a, c)
    u, v, f, g = 1, 2, 4, 8
    shortcut = [(t, column(-(f | v), -(g | u)))]
    deleted = [
        (b, column(u | v)),
        (2+b, column(f, g)),
        (a, column(f | u, g)),
        (c, column(f, g | v)),
    ]
    for tag, far, w in ((f, v, a), (g, u, c)):
        for sign in (1, -1):
            deleted.append(((2+w+sign*(1+t))/2, column(sign*tag, far)))

    def order(tag, near, far, x, y):
        return [(1+b+y+b*y-t, column(tag)),
                (x*(1+y), column(tag | near)),
                (b*x, column(tag | near | far))]

    one = order(f, u, v, a, c)
    two = order(g, v, u, c, a)
    total = sum(w for w, _ in one)
    assert total == sum(w for w, _ in two)
    strict = [(w*z/total, p, q) for w, p in one for z, q in two if w*z]
    return a*b*c/t, shortcut, deleted, strict
