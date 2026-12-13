"""Independent small checks of the odd-copy calculation in squarefree-twins.md."""

from squarefree import _subsets, _tables


def adjacency(rows):
    """The neighbourhoods of the right vertices on three left sites."""
    adj = [0] * 3 + list(rows)
    for i, row in enumerate(rows, 3):
        for j in range(3):
            if row >> j & 1:
                adj[j] |= 1 << i
    return adj


def multiply(a, b):
    """Product of two squarefree series."""
    return [sum(a[u] * b[s ^ u] for u in (0, *_subsets(s))) for s in range(len(a))]


def check(rows, neighbors):
    """Use direct reciprocal convolution, including an untouched copy for even sizes."""
    _, signs, reciprocal = _tables(adjacency(rows))
    n = len(signs)
    ratio = multiply(reciprocal, [h * (-1)**(m & neighbors).bit_count()
                                  for m, h in enumerate(signs)])
    assert min(ratio) >= 0
    # For each coefficient of Z*/Z times F0, pay for A by odd sign averaging.
    # Z_B/Z gives the price of one negated term in units of F0.
    price = multiply(reciprocal, [0 if m & neighbors else h for m, h in enumerate(signs)])
    assert min(price) >= 0
    for m in range(n):
        cost = sum(price[u] * price[m ^ u] for u in _subsets(m)
                   if (u & neighbors) and (u & neighbors).bit_count() % 2 == 0)
        assert ratio[m] >= price[m] + cost

    # For j copies, d[j] is the coefficient of the product of their variables in L.
    # Extract it independently from Z_H / Z_{H with j copies}.
    copies = 5
    _, _, expanded = _tables(adjacency(rows + (neighbors,) * copies))
    d = [multiply(signs, expanded[n*((1 << j)-1):n*(1 << j)]) for j in range(copies+1)]
    inverse = [x * (-1)**(m & neighbors).bit_count() for m, x in enumerate(ratio)]
    assert multiply(ratio, inverse) == [1] + [0]*(n-1)
    count = 0
    for k in range(1, copies + 1, 2):
        z = [0]*n
        y = [0]*n
        for mask in range(1 << k):
            j = mask.bit_count()
            row = d[k-j]
            assert min(row) >= 0
            if j % 2:
                y = [a+b for a, b in zip(y, row)]
            else:
                quotient = multiply(row, inverse)
                assert min(quotient) >= 0
                z = [a+b for a, b in zip(z, quotient)]
        assert y == z
        # Check each diagonal word using the signed subset sums, without
        # hyperbolic functions or the change of variables in the proof.
        for word in range(1 << k):
            c, j = [0]*n, [0]*n
            for mask in range(1 << k):
                target = j if mask.bit_count() % 2 else c
                sign = (-1)**(mask & word).bit_count()
                for m, x in enumerate(d[k-mask.bit_count()]):
                    target[m] += sign * x
            e = [x-y0 for x, y0 in zip(multiply(ratio, y), c)]
            assert min(e) >= 0
            for a, b, x in zip(y, multiply(ratio, e), j):
                assert a - b >= abs(x)
            count += n
    return count


def degree_four():
    """Subtract the separate payments using reciprocal tables for K_{4,2}."""
    neighbors = 15
    _, signs, reciprocal = _tables((48, 48, 48, 48, 15, 15))
    ratio = multiply(reciprocal, [h * (-1)**(m & neighbors).bit_count()
                                  for m, h in enumerate(signs)])
    price = multiply(reciprocal, [0 if m & neighbors else h for m, h in enumerate(signs)])
    cost = sum(price[u] * price[63 ^ u] for u in _subsets(63)
               if (u & neighbors) and (u & neighbors).bit_count() % 2 == 0)
    assert ratio[63] - price[63] - cost == -768


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    degree_four()
    total = 0
    for neighbors in (0, 1, 3, 7):
        for row in range(8):
            for retained in ((), (neighbors,)):
                total += check((row,) + retained, neighbors)
    print(total, "diagonal word coefficients checked")
