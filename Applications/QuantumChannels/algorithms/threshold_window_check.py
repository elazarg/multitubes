"""A rational simplex certificate at an independent threshold on a path."""

from fractions import Fraction

from merged_copies import merged, signs


def barycentric(columns, point):
    """Solve using all but the last stabilizer, then check every coordinate."""
    size = len(columns)
    assert len(point) == size + 1
    rows = [[Fraction(c[i]) for c in columns] + [Fraction(point[i])] for i in range(size)]
    for i in range(size):
        pivot = next(j for j in range(i, size) if rows[j][i])
        rows[i], rows[pivot] = rows[pivot], rows[i]
        rows[i] = [x/rows[i][i] for x in rows[i]]
        for j in range(size):
            if i != j:
                rows[j] = [a-rows[j][i]*b for a, b in zip(rows[j], rows[i])]
    weights = [row[-1] for row in rows]
    assert all(v > 0 for v in weights)
    assert sum(weights) == 1
    for i, x in enumerate(point):
        assert sum(w*c[i] for w, c in zip(weights, columns)) == x
    return weights


def check():
    graph = (6, 1, 1)
    point = [Fraction(1, 4**(i & 1)*3**(i >> 1).bit_count()) for i in range(8)]
    assert sum(h*x for h, x in zip(signs(graph), point)) == 0
    columns = []
    for a, b in [(1, 1), (1, 4), (2, 1), (3, 5), (4, 1), (4, 3), (5, 3)]:
        c = merged(graph, (3, a, b))
        columns.append([Fraction(x, c[0]) for x in c])
    weights = barycentric(columns, point)
    assert min(weights) > Fraction(3, 100)
    print("Seven affinely independent tables, minimum weight", min(weights))


if __name__ == "__main__":
    check()
