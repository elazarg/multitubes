"""Numerical cross-checks of the Bloch caps and the one-vertex reduction."""

from itertools import product
from math import atanh, cos, cosh, exp, sin, sinh, sqrt, tanh

import numpy as np

from squarefree_check import blocks

I = np.eye(2)
X = np.array([[0, 1], [1, 0]])
Y = np.array([[0, -1j], [1j, 0]])
Z = np.diag([1, -1])


def close(a, b):
    assert np.max(np.abs(a - b)) < 2e-8


def word(alpha):
    x, y, z = alpha
    return I + x * X + y * Y + z * Z


def cap(v, p):
    close(np.dot(p, p), 1)
    assert abs(p[0]) >= v - 1e-10
    return word(p)


def output(state, parity, u, alpha):
    x, y, z = alpha
    even = (state + parity @ state @ parity) / 2
    odd = state - even
    return even + x / u * odd + z * parity @ even + 1j * y / u * odd @ parity


def union(u, v, p):
    w = (u + v) / (1 + u * v)
    x, y, z = p
    state = np.kron(I + u * X, I + v * X)
    a, b = atanh(u), atanh(v)
    k = cosh(a) * cosh(b)
    h = np.kron(X + Z, X + Z) / 2
    target = k * h @ output(state, np.kron(Z, Z), w, p) @ h
    if abs(x) == 1:
        close(target, np.diag(target.diagonal()))
        assert min(target.diagonal().real) >= -1e-10
        return
    length = a + b
    slope = atanh(x) / length
    c = sqrt(1 - x * x) * cosh(length)
    phases = []
    for s in (length, a - b):
        r = (z * cosh(s) + 1j * y * sinh(s) / w) / c
        assert abs(r) < 1 + 1e-10
        phases.append([(0.5 * (1 + t * abs(r)), np.angle(r) + (t < 0) * np.pi)
                       for t in (1, -1)])
    total = np.zeros((4, 4), dtype=complex)
    for (p1, f), (p2, g) in product(*phases):
        for j in (0, np.pi):
            def local(t, angle):
                r = slope * atanh(t)
                a = (tanh(r), sin(angle + j) / cosh(r), cos(angle + j) / cosh(r))
                return cosh(r) * cap(t, a)
            total += c * p1 * p2 / 2 * np.kron(local(u, (f + g) / 2), local(v, (f - g) / 2))
    remainder = target - h @ total @ h
    close(remainder, np.diag(remainder.diagonal()))
    for m, s in enumerate((a + b, a - b, b - a, -a - b)):
        close(remainder[m, m], cosh(s) + x / w * sinh(s) - c * exp(slope * s))
        assert remainder[m, m].real > -1e-10


def join(w, v, p):
    b = (1 - v) / (1 + v)
    u = b * w
    x, y, z = p
    cz = np.diag([1, 1, 1, -1])
    state = cz @ np.kron(I + u * X, I + v * X) @ cz
    target = output(state, np.kron(Z, I), w, p)
    c = b * b * (1 + v)
    a = (sqrt(1 - c + c * z * z) - c * z) / (1 + c * z * z)
    d = v / a
    result = np.zeros((4, 4), dtype=complex)
    for l, mass in ((a, d / (a + d)), (-d, a / (a + d))):
        # Unit disk chord for the doubled polar angle.
        t = (1 - v) / (1 + v)
        e = (x - 1j * y) ** 2 / (x * x + y * y)
        root = sqrt(1 - t * t * e.real ** 2)
        for sign in (-1, 1):
            angle = np.angle(e * (t * e.real + 1j * sign * root)) / 2
            prob = (1 - sign * t * e.imag / root) / 2
            for r in (-1, 1):
                f = r * sqrt(max(0, 1 - l * l)) * cos(angle)
                g = r * sqrt(max(0, 1 - l * l)) * sin(angle)
                norm = 1 + z * l
                pa = ((x * f - y * g) / norm, (y * f + x * g) / norm, (z + l) / norm)
                pb = (l, g, f)
                result += mass * prob * norm / 2 * np.kron(cap(u, pa), cap(v, pb))
    close(result, target)


def partial_transpose(table, mask):
    axis = np.arange(len(table))
    shift = (axis ^ axis[:, None]) & mask
    return table[axis[:, None] ^ shift, axis ^ shift]


def state(graph, ts):
    idx = np.arange(1 << len(graph))
    phase = np.ones(len(idx))
    out = np.ones((len(idx), len(idx)))
    for i, t in enumerate(ts):
        bit = 1 << i
        phase *= [(-1) ** ((x & graph[i] & (bit - 1)).bit_count() * bool(x & bit))
                  for x in range(len(idx))]
        out *= np.where((idx ^ idx[:, None]) & bit, t, 1)
    return out * phase * phase[:, None]


def threshold(graph):
    # Locate the threshold by a direct transpose eigenvalue on the smaller graph.
    m = len(graph) - 1
    colour = graph[0]
    for row in graph:
        if row & graph[0]:
            colour |= row
    colour &= (1 << m) - 1
    h = tuple(row & ((1 << m) - 1) for row in graph[:-1])
    ts = [(i + 1) / (2 * m * m) for i in range(m)]
    v = state(h, ts)
    phase = np.diag([(-1) ** (s & graph[-1]).bit_count() for s in range(1 << m)])
    pt = partial_transpose(v, colour)
    vec = np.linalg.eigvalsh(np.linalg.solve(phase @ pt @ phase, pt))
    t = min(vec)
    u = (1 - t) / (1 + t)
    result = np.zeros((2 << m, 2 << m), dtype=complex)
    for r, s, l in product((-1, 1), repeat=3):
        p = (r * sqrt(u), s * sqrt(u * t), l * sqrt(t))
        result += np.kron(cap(t, p[::-1]), output(v, phase, u, p)) / 8
    close(result, state(graph, ts + [t]))
    filtered = output(v, phase, u, p)
    for cut in range(1 << m):
        vals = np.linalg.eigvalsh(partial_transpose(filtered, cut))
        assert vals[0] >= -1e-9
        assert np.count_nonzero(vals < 1e-9) == (cut in (colour, colour ^ ((1 << m) - 1)))


if __name__ == "__main__":
    count = 0
    for w, v, s, r, j in product((0.07, 0.3, 0.8), (0.04, 0.4, 0.9),
                                 (0, 0.4, 1), (-1, 1), range(9)):
        for rule, t in ((union, (w + v) / (1 + w * v)), (join, w)):
            x = r * (s + (1 - s) * t)
            a = sqrt(1 - x * x)
            rule(w, v, (x, a * sin(j), a * cos(j)))
            count += 1
    print("Local decompositions", count)
    graphs = [g for n in range(4, 7) for g in blocks(n)]
    graphs.extend([(2, 1), (8, 8, 8, 7), (10, 1, 8, 5), (6, 1, 1)])
    for graph in graphs:
        threshold(graph)
    print("Thresholds", len(graphs))
