"""Check the boundary of a token allocation against subset bounds and direct matching."""

from itertools import combinations, permutations
from random import Random

from pinned_equality import _assign
from token_boundary import profile


def check():
    rng = Random(43502)
    tested = 0
    for _ in range(500):
        k = rng.randrange(5)
        a, b = rng.randrange(5), rng.randrange(5)
        budgets = [rng.randrange(4) for _ in range(a + b)]
        edges = [(i, j, rng.randrange(1, 4)) for i, j in combinations(range(k + a + b), 2)
                 if not (k <= i < k + a <= j) and rng.randrange(4) == 0]
        first = profile(k, budgets[:a], [(i, j, d) for i, j, d in edges if j < k + a])
        second = profile(k, budgets[a:], [(i - a if i >= k else i, j - a, d)
                                          for i, j, d in edges if j >= k + a])
        direct = profile(k, budgets, edges)
        assert direct == (None if first is None or second is None else first + second)
        if first is not None and second is not None:
            probe = first.distinguish(second)
            if probe is None:
                assert first == second
            else:
                assert first.accepts(probe) != second.accepts(probe)

        def deficit(mask):
            demand = sum(d for i, j, d in edges if (mask >> i) & (mask >> j) & 1)
            return demand - sum(x for i, x in enumerate(budgets, k) if mask & (1 << i))

        required = tuple(max(deficit(s | (w << k)) for w in range(1 << (a + b)))
                         for s in range(1 << k))
        if required[0] > 0:
            assert direct is None
            continue
        assert direct is not None and direct.required == required
        pairs = tuple((i, j) for i, j, _ in edges)
        demands = [d for _, _, d in edges]

        def feasible(caps):
            return isinstance(_assign(pairs, demands, [*caps, *budgets]), list)

        for order in permutations(range(k)):
            allocation = direct.allocate(order)
            assert direct.accepts(allocation) and feasible(allocation)
            for n in range(k + 1):
                prefix = order[:n]
                assert sum(allocation[i] for i in prefix) == required[sum(1 << i for i in prefix)]
        for _ in range(10):
            caps = [rng.randrange(6) for _ in range(k)]
            assert direct.accepts(caps) == feasible(caps)
            tested += 1
    print(f"Verified 500 token profile compositions and {tested} matching decisions.")


if __name__ == "__main__":
    check()
