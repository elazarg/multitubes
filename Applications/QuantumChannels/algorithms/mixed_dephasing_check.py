"""Compare glued complex edges and CZ blocks to dense partial transposes."""

from random import Random

import numpy as np

from domino_dephasing import EDGES
from forest_dephasing_check import partial_transpose
from ring_dephasing import separable_mixed


def check() -> None:
    """Place a ring or domino above and below a complex edge in the elimination tree."""
    rng = Random(381)
    tested = [0, 0]
    for domino in (False, True):
        sides = [0, 1, 1, 0, 1, 0] if domino else [0, 1, 0, 1]
        pairs = EDGES if domino else ((0, 1), (1, 2), (2, 3), (3, 0))
        n = len(sides)
        for trial in range(60):
            # Number the leaf first on alternate trials.
            shift = trial % 2
            vertices = tuple(range(shift, shift + n))
            leaf = 0 if shift else n
            port = rng.randrange(n)
            colors = sides.copy()
            colors.insert(leaf, 1 - sides[port])
            q = rng.choice((2, 1j, -1.1 + 0.7j, 0.8 - 0.6j))
            edge = (vertices[port], leaf, q)
            levels = [rng.uniform(0.03, 0.17 if domino else 0.22) for _ in vertices]
            levels.insert(leaf, rng.random())
            if trial % 10 == 0:
                levels[leaf] = 1
                if trial % 20 == 0:
                    levels[vertices[port]] = 0
            fields = [rng.choice((1, 1j, 0.9 + 0.2j)) for _ in levels]
            edges = [(vertices[i], vertices[j], -1) for i, j in pairs] + [edge]
            dense = partial_transpose(levels, edges, fields, colors)
            least = np.linalg.eigvalsh(dense)[0]
            answer = separable_mixed(levels, [] if domino else [vertices],
                                     [vertices] if domino else [], [edge])
            assert (least >= -1e-12 if answer else least < -1e-12), (levels, edge, least)
            tested[int(answer)] += 1
    assert all(tested)
    print(f"Compared {sum(tested)} mixed block trees with dense matrices, {tested[1]} PPT.")


if __name__ == "__main__":
    check()
