"""Test a failing triangular basis and a successful alternative on the same graph."""

from itertools import combinations

from squarefree import _bits, _subsets, _tables, certificate
from squarefree_check import verify


def example(half_length):
    # Two paths on each of the first two sides and one on the third.
    g = [0, 0, 0]
    left = 7
    paths = []
    for u, v in ((0, 1), (0, 1), (0, 2), (0, 2), (1, 2)):
        middle = 0
        for step in range(1, 2 * half_length + 1):
            w = v if step == 2 * half_length else len(g)
            if w != v:
                g.append(0)
                if step % 2:
                    middle |= 1 << w
                else:
                    left |= 1 << w
            g[u] |= 1 << w
            g[w] |= 1 << u
            u = w
        paths.append(middle)
    return tuple(g), left, paths


def triangular(g, left):
    """Eliminate exactly, using products on components and no block splitting."""
    odd, sign, b = _tables(g)
    values = b[::-1]

    def column(t):
        if not t:
            return {0: 1}
        seen = todo = t & -t
        while todo:
            bit = todo & -todo
            fresh = g[bit.bit_length()-1] & t & ~seen
            seen |= fresh
            todo = (todo ^ bit) | fresh
        if seen != t:
            return {a | b: x*y for a, x in column(seen).items()
                    for b, y in column(t ^ seen).items()}
        if sign[t] < 0:
            return {0: 1, t: 1}
        for a in _subsets(t):
            b = t ^ a
            if b and not (odd[a] & b or odd[b] & a):
                return {0: 1, t: 1, a: -sign[a], b: -sign[b]}
        raise AssertionError(t)

    for mask in range(len(values)-1, left, -1):
        if mask & left == left:
            for s, c in column(mask).items():
                if s != mask:
                    values[s] -= c * values[mask]
    return values[left]


def main():
    g, left, _ = example(1)
    assert triangular(g, left) == -1
    terms = certificate(g)
    verify(g, terms)
    print("Order eight: coordinate -1, but an alternative integer certificate passes.")
    for r in (1, 3, 5, 7):
        g, left, paths = example(r)
        allowed = []
        for k in range(6):
            for choice in combinations(paths, k):
                mask = sum(choice)
                if all((g[i.bit_length()-1] & mask).bit_count() % 2 == 0 for i in _bits(left)):
                    allowed.append(k)
        assert allowed == [0, 2, 2, 3, 3, 3, 3, 4]
        # The four-path option has even cycle rank. Simple cycles alternate.
        assert sum((-1)**(k*r) for k in allowed if k < 4) == -1
    print("Verified the eight parity patterns through girth 28.")


if __name__ == "__main__":
    main()
