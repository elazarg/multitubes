"""Check small-subset recovery against direct token matching and large examples."""

from itertools import combinations
from math import comb
from random import Random

from local_profile import recover
from token_boundary import profile


def check():
    rng = Random(9135)
    for k in range(3, 8):
        for _ in range(16):
            budgets = []
            edges = []
            for i in range(4):
                budgets.append(rng.randrange(6))
                for j in rng.sample(range(k), 3):
                    edges.append((j, k + i, rng.randrange(1, 4)))
            graph = profile(k, budgets, edges)
            assert graph is not None
            learned = recover(k, 3, graph.required.__getitem__)
            assert tuple(learned.required(a) for a in range(1 << k)) == graph.required

    # A center with budget one makes a negative degree-three coefficient.
    center = recover(3, 3, lambda a: max(a.bit_count() - 1, 0))
    assert dict(center.coefficients)[7] == -1
    smaller = recover(3, 2, center.required)
    assert center.distinguish(smaller) == 7

    k = 72
    calls = 0
    hidden = {sum(1 << j for j in group): 1 for group in combinations(range(6), 2)}

    def payment(a):
        nonlocal calls
        calls += 1
        return sum(v for m, v in hidden.items() if a & m == m)

    learned = recover(k, 2, payment)
    assert calls == k + comb(k, 2)
    assert dict(learned.coefficients) == hidden
    assert learned.required((1 << k) - 1) == 15
    print(f"Verified 80 small graphs and recovered 72 terminal payments with {calls} queries.")


if __name__ == "__main__":
    check()
