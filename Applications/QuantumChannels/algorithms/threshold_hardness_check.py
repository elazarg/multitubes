"""Exact small checks for threshold-hardness.md. Run with python3."""

from fractions import Fraction as Rat
from itertools import combinations, product


def subsets(full):
    mask = full
    while mask:
        yield mask
        mask = (mask - 1) & full


def check_core(rows, width):
    """Expand in the proposed columns directly, without the coefficient bounds."""
    n = len(rows) + width
    v = 1 << n
    right = (1 << width) - 1
    graph = [v + sum(1 << i for i, row in enumerate(rows, width) if row >> j & 1)
             for j in range(width)] + list(rows) + [right]

    def neighbors(mask):
        return graph[mask.bit_length() - 1]

    def odd(mask):
        return sum(1 << i for i, row in enumerate(graph) if (row & mask).bit_count() % 2)

    def sign(mask):
        edges = sum((row & mask).bit_count() for i, row in enumerate(graph) if mask >> i & 1)
        return (-1) ** (mask.bit_count() + edges // 2)

    def column(mask):
        first = mask & -mask
        todo = first
        while todo:
            bit = todo & -todo
            fresh = neighbors(bit) & mask & ~first
            todo = (todo ^ bit) | fresh
            first |= fresh
        if first != mask:
            return {a | b: c * d for a, c in basis[first].items()
                    for b, d in basis[first ^ mask].items()}
        if sign(mask) == -1:
            return {0: 1, mask: 1}
        for a in subsets(mask):
            b = mask ^ a
            if b and not (odd(a) & b or odd(b) & a):
                return {mask: 1, a: -sign(a), b: -sign(b), 0: 1}
        raise AssertionError(("missing cut", graph, mask))

    basis = [{0: 1}]
    for mask in range(1, 2 * v):
        basis.append(column(mask))
    # Clear a common denominator before triangular elimination.
    p = 100 * n**2
    t = [p ** (n - mask.bit_count()) for mask in range(v)]
    a = sum(sign(i) * w for i, w in enumerate(t))
    b = -sum(sign(i | v) * w for i, w in enumerate(t))
    assert 0 < a < b
    weights = [w * b for w in t] + [w * a for w in t]
    for i in range(2 * v - 1, 0, -1):
        assert weights[i] > 0
        for j, c in basis[i].items():
            if j != i:
                weights[j] -= c * weights[i]
    assert weights[0] == 0


def solve(rows):
    """Gauss-Jordan on a square rational system with appended right side."""
    for i in range(len(rows)):
        j = next(j for j in range(i, len(rows)) if rows[j][i])
        rows[i], rows[j] = rows[j], rows[i]
        rows[i] = [Rat(x, rows[i][i]) for x in rows[i]]
        for j, row in enumerate(rows):
            if i != j:
                rows[j] = [x - row[i] * y for x, y in zip(row, rows[i], strict=True)]
    return [row[-1] for row in rows]


def check_samples():
    """H is an edge. Use rounded powers and exact bisection of the threshold."""
    n, q = 2, Rat(1, 2**32)
    p = 100 * n**2
    j0 = p * (p.bit_length() + 2)
    d = 1024 * (j0 + 3 * n + 1)
    height = (q.denominator + 1)**n
    grid_height = (p + 2 * n + 1)**n
    bits = (8 * n + 20) * d.bit_length() + 2 * height.bit_length()
    delta = Rat(1, 1 << bits)

    def pair(t):
        return 1 - 2 * t - t**2, 1 + t**2

    def passes(k, scale, j):
        a, b = scale**2 - 2 * k * scale - k**2, scale**2 + k**2
        # Enclose r**j with directed rounding, falling back to full powers at ties.
        unit = 1 << (scale.bit_length() + 48)
        lo = (scale + k) * unit // (scale - k)
        hi = lo + 1
        lower = upper = unit
        power = j
        while power:
            if power & 1:
                lower = lower * lo // unit
                upper = -(-upper * hi // unit)
            lo = lo * lo // unit
            hi = -(-hi * hi // unit)
            power >>= 1
        if a * scale * unit >= b * k * upper:
            return True
        if a * scale * unit < b * k * lower:
            return False
        return a * scale * (scale - k)**j >= b * k * (scale + k)**j

    equations = []
    for j in range(j0, j0 + 2 * n + 1):
        k = 0
        for digit in range(1, bits + 1):
            k = 2 * k + int(passes(2 * k + 1, 1 << digit, j))
        z = k * delta
        scale = 1 << bits
        u = (k * (scale + k)**j // (scale - k)**j) * delta
        equations.append([z, z**2, -u * z, -u * z**2, u - 1])
    solution = solve([[sum(row[i] * row[j] for row in equations)
                       + ((d * delta)**2 if i == j else 0) for j in range(5)]
                      for i in range(4)])
    a1, a2, b1, b2 = solution
    estimate = (1 + a1 * q + a2 * q**2) / (1 + b1 * q + b2 * q**2)
    a, b = pair(q)
    assert estimate.limit_denominator(height) == a / b

    # Use lower precision on a grid. Constrain V(x)=1 by one Lagrange multiplier.
    grid_bits = (8 * n + 20) * d.bit_length() + 2 * grid_height.bit_length()
    step = Rat(1, 1 << grid_bits)
    assert step > delta
    samples = []
    for z, *_ in equations:
        # Re-evaluate u at the coarser node, rounding down as before.
        k = z // step
        scale = 1 << grid_bits
        j = j0 + len(samples)
        z = k * step
        u = (k * (scale + k)**j // (scale - k)**j) * step
        samples.append([1, z, z**2, -u, -u * z, -u * z**2])
    gram = [[sum(row[i] * row[j] for row in samples)
             + ((d * step)**2 if i == j else 0) for j in range(6)] for i in range(6)]
    grid = []
    for i in range(2 * n + 1):
        x = Rat(1, p + i)
        constraint = [0, 0, 0, 1, x, x**2]
        system = [row + [c, 0] for row, c in zip(gram, constraint, strict=True)]
        fit = solve(system + [constraint + [0, 1]])
        y = (fit[0] + x * fit[1] + x**2 * fit[2]).limit_denominator(grid_height)
        grid.append([1, x, x**2, -y, -y * x, -y * x**2, 0])
    fit = solve(grid + [[0, 0, 0, 1, q, q**2, 1]])
    assert fit[0] + q * fit[1] + q**2 * fit[2] == a / b


def check_counts(m, edges):
    """Generate exact A/B data by summing out right vertices one at a time."""
    pairs = [(1 << i) | (1 << j) for i, j in edges]
    private = [1 << i for i in range(m)
               for _ in range(m - 1 - sum(mask >> i & 1 for mask in pairs))]
    # Include fresh witnesses even for adjacent pairs. Their k(m-k) cut is known.
    witnesses = [(1 << i) | (1 << j) for i, j in combinations(range(m), 2)]
    base = pairs + witnesses + private
    assert max(mask.bit_count() + 1 for mask in base) <= 3
    n = m + len(base) + 2 * m**2
    q = Rat(1, 2**(n + 6))
    r = (1 + q) / (1 - q)
    rows = []
    for a in range(2 * m + 1):
        right = base + [1 << i for i in range(m)] * a
        sums = [0, 0]
        for s in range(1 << m):
            weight = (-q)**s.bit_count()
            for i in range(2):
                term = weight
                for mask in right:
                    term *= 1 - q * (-1)**(i + (s & mask).bit_count())
                sums[i] += term
        x = r**a
        y = sums[0] / sums[1] * r**len(right) / x**m
        rows.append([x**k for k in range(m + 1)] + [-y * x**k for k in range(m)]
                    + [y * x**m])
    coeff = solve(rows)
    p, d = r.numerator, r.denominator
    count = 0
    for k in range(m + 1):
        top = k * (m - k) + k * (m - 1)
        value = coeff[k] / (-q)**k * d**top
        assert value.denominator == 1
        recovered = int(value) * pow(p, -top, d) % d
        assert recovered == sum(all(s & edge != edge for edge in pairs)
                                for s in range(1 << m) if s.bit_count() == k)
        count += recovered
    assert count == sum(all(s & edge != edge for edge in pairs) for s in range(1 << m))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    cores = 0
    for w in range(1, 4):
        for size in range(1, 4):
            for neighborhoods in product(range(1, 1 << w), repeat=size):
                check_core(neighborhoods, w)
                cores += 1
    print(f"Positive triangular weights on {cores} cores")
    check_samples()
    print("Recovered the edge ratio from five uniform thresholds")
    cases = 0
    for size in range(2, 5):
        possible = list(combinations(range(size), 2))
        for mask in range(1 << len(possible)):
            edges = [e for i, e in enumerate(possible) if mask >> i & 1]
            check_counts(size, edges)
            cases += 1
    print(f"Recovered independent-set counts on {cases} graphs")
