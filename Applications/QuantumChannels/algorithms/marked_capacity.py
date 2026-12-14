"""Design uniform-coherence trees realizing nonuniform inputs from below."""

from fractions import Fraction


def ratio(t):
    """Leaf elimination multiplier at coherence t less than one."""
    return (1+t)/(1-t)


def tree(tau, target, depth):
    """Counts of side leaves along the new path, starting next to the old vertex.

    Use rational tau and target. Every new vertex and the original vertex
    start at tau. The error after elimination is at most 5*(8/15)**depth.
    """
    tau, target = Fraction(tau), Fraction(target)
    if not 0 < tau <= Fraction(1, 16) or not 2*tau <= target <= 1 or depth < 0:
        raise ValueError("Expected 0 < tau <= 1/16, 2*tau <= target <= 1, depth >= 0")
    factor = ratio(tau)
    first = tau*ratio(2*tau)
    y = (target-tau)/(target+tau)
    path = []
    for _ in range(depth+1):
        m = 0
        while first*factor <= y:
            m += 1
            y /= factor
        path.append(m)
        y = (y-tau)/(y+tau)
        assert 2*tau <= y <= 4*tau
    return path


def eliminate(tau, path):
    """Effective coherence at the original vertex of a uniform decorated path."""
    tau = Fraction(tau)
    x = Fraction(0)
    for m in reversed(path):
        x = tau*ratio(tau)**m*ratio(x)
        if not 0 <= x < 1:
            raise ValueError("Path has reached a pole before the original site")
    return tau*ratio(x)
