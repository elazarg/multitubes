"""Compare leaf elimination with a dense partial transpose. Requires NumPy."""

from itertools import product
from math import pi, prod, sqrt
from random import Random

import numpy as np

from forest_dephasing import capacity, first_entangled_path, path_threshold, separable


def partial_transpose(levels, edges, fields, sides):
    """Construct the full density matrix, then exchange indices on the first side."""
    n = len(levels)
    states = list(product((0, 1), repeat=n))
    amplitude = np.array([prod(z for bit, z in zip(state, fields) if bit)
                          * prod(q for i, j, q in edges if state[i] and state[j])
                          for state in states], dtype=complex)
    matrix = np.outer(amplitude, amplitude.conj())
    noise = np.array([[1.0]])
    for t in levels:
        noise = np.kron(noise, [[1, t], [t, 1]])
    matrix *= noise
    matrix /= np.trace(matrix)
    axes = list(range(2 * n))
    for i, side in enumerate(sides):
        if side:
            axes[i], axes[n + i] = axes[n + i], axes[i]
    return matrix.reshape((2,) * (2 * n)).transpose(axes).reshape(matrix.shape)


def check():
    # Equal probabilities at every display, different decisions at the same noise.
    assert separable([0.5, 0.5], [(0, 1, 2)])
    assert not separable([0.5, 0.5], [(0, 1, -2)])
    assert separable([0, 1], [(0, 1, 3)])
    assert not separable([1, 0.01], [(0, 1, 3)])
    assert abs(capacity(1 / sqrt(2), 2) - 1 / sqrt(2)) < 1e-14
    assert abs(capacity(0.5, -1) - 1 / 3) < 1e-14
    try:
        separable([0.5] * 4, [(i, (i + 1) % 4, 2) for i in range(4)])
    except ValueError:
        pass
    else:
        raise AssertionError("Cycle accepted.")

    # The critical value for all finite paths differs from the isolated edge threshold.
    assert abs(path_threshold(2) - 0.5) < 1e-14
    assert abs(path_threshold(-1) - (3 - 2 * sqrt(2))) < 1e-14
    for q in (2, -1, 1j, 1.2 - 0.4j):
        path = [(i, i + 1, q) for i in range(499)]
        threshold = path_threshold(q)
        assert separable([threshold - 0.001] * 500, path)
        assert not separable([threshold + 0.001] * 500, path)

        length = first_entangled_path(threshold + 1e-8, q)
        assert abs(length * 1e-4 - pi * sqrt(1 - threshold ** 2) / 2) < 0.001
    assert first_entangled_path(0.6, 2) == 4
    assert first_entangled_path(0.4, 2) is None
    assert [first_entangled_path(0.5 + e, 2) for e in (1e-4, 1e-6, 1e-8)] == [135, 1360, 13603]

    random = Random(3671)
    tested = [0, 0]
    interactions = [2, 0.5, 1j, 1.2 - 0.4j, -1, -1.1 + 0.7j]
    for n in range(2, 7):
        for trial in range(120):
            parents = [random.randrange(i) for i in range(1, n)]
            sides = [0]
            crossing = []
            for i, j in enumerate(parents, start=1):
                sides.append(1 - sides[j])
                crossing.append((i, j, random.choice(interactions)))
            # Arbitrary invertible filters internal to one side.
            internal = [(i, j, random.choice(interactions)) for i in range(n) for j in range(i)
                        if sides[i] == sides[j] and random.random() < 0.2]
            fields = [random.choice(interactions) for _ in range(n)]
            levels = [random.uniform(0.05, 0.93) for _ in range(n)]
            if trial % 6 == 0:
                levels[random.randrange(n)] = float(trial % 12 == 0)
            matrix = partial_transpose(levels, crossing + internal, fields, sides)
            least = np.linalg.eigvalsh(matrix)[0]
            predicted = separable(levels, crossing)
            assert (least >= -1e-12 if predicted else least < -1e-12), (predicted, least, levels)
            tested[int(predicted)] += 1
            positive = separable(levels, [(i, j, abs(q)) for i, j, q in crossing])
            negative = separable(levels, [(i, j, -abs(q)) for i, j, q in crossing])
            assert negative <= predicted <= positive
    assert all(tested)
    print(f"Dense cross-checks: {tested[0]} negative and {tested[1]} positive partial transposes.")


if __name__ == "__main__":
    check()
