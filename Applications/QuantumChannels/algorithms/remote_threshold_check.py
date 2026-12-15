"""Rational checks of propagation along the path at both fixed points."""

from fractions import Fraction as Q

from marked_capacity import ratio


def threshold(levels):
    """Independent transfer of the all-minus sum for a path ending at a free probe."""
    empty, chosen = Q(1), Q(0)
    for level in levels:
        empty, chosen = empty+chosen, level*(chosen-empty)
        assert empty+chosen > 0
    return (empty+chosen)/(empty-chosen)


def check(b):
    a = 1/ratio(b)
    t = a*b
    assert 0 < t < Q(1, 16)
    rate = (1-b)/(1-a)
    e = t*ratio(t)**2
    assert t*ratio(t) < a < e < b
    assert t*ratio(a) == a and t*ratio(b) == b
    target = 1/ratio(e)
    y = target
    count = 0
    initial = (Q(0), a, (a+b)/2, b)
    messages = list(initial)
    for n in range(33):
        for index, start in enumerate(initial):
            x = messages[index]
            p = threshold([start]+[t]*n)
            assert p == 1/ratio(x)
            assert (x-a)*(b-start) == rate**n*(start-a)*(b-x)
            if start == b:
                assert p == a
            elif start <= a:
                assert p >= b
            elif n >= 2:
                assert p > e
            messages[index] = t*ratio(x)
            count += 1
        assert a < y < b
        assert threshold([y]+[t]*n) == e
        assert (b-y)*(target-a) == rate**n*(b-target)*(y-a)
        y = (y-t)/(y+t)
        count += 1
    return count


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    print(sum(check(Q(k-1, k)) for k in range(8, 40)), 'path thresholds')
