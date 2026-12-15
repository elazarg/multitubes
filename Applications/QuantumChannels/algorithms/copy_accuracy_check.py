"""Numerical checks for the relative accuracy theorem and its phase transformation."""

from itertools import product
from math import acosh, cos, cosh, exp, prod, sin, sinh, sqrt, tanh

import numpy as np

from twin_interpolation_check import close, graph_state, lift, tensor


def interpolation(rng, k, length):
    d = 2*length/k
    q = rng.random()
    u, v = rng.uniform(-4, 4, 2)
    lhs = (sinh((1-q)*d)*exp(u)+sinh(q*d)*exp(v))/sinh(d)
    rhs = exp((1-q)*u+q*v)/cosh(d/2)
    assert lhs+1e-11 >= rhs
    close(2*sinh(d/2)/sinh(d), 1/cosh(length/k))
    new = acosh(cosh(length)/cosh(length/k))
    assert tanh(new)+1e-11 >= sqrt(1-k**-2)*tanh(length)
    assert new+1e-11 >= length*(1-1/k)
    assert 1-1/cosh(length/k) <= (length/k)**2/2+1e-12


def phases(rng, k, size):
    length = rng.uniform(.1, 2)
    total = acosh(cosh(length)/cosh(length/k))
    c, b_star = cosh(total)/cosh(length), sinh(total)/sinh(length)
    a = rng.uniform(.001, .999)
    b, phi = 1-a, rng.uniform(-4, 4)

    def geom(s):
        alpha = (1+s/length)/2
        return a**alpha*b**(1-alpha)

    x, y = c*geom(total), c*geom(-total)
    z = sqrt(a*b)*(c*cos(phi)+1j*b_star*sin(phi))
    assert abs(z)**2 <= x*y+1e-12
    h = total*rng.dirichlet(np.ones(size))
    words = np.array(list(product([1, -1], repeat=size)))
    diag = np.zeros(len(words))
    anti = np.zeros(len(words), dtype=complex)
    for sign in [1, -1]:
        weight = (1+sign*abs(z)/sqrt(x*y))/2
        for p, angles in lift(h, np.angle(sign*z)):
            for i, w in enumerate(words):
                diag[i] += weight*p*prod((x if e > 0 else y)**(t/total) for e, t in zip(w, h))
            anti += weight*p*sqrt(x*y)*np.exp(1j*(words@angles))
    for i, s in enumerate(words@h):
        close(diag[i], c*geom(s))
        close(anti[i], sqrt(a*b)*(cos(phi)*cosh(s)/cosh(length)
                                  + 1j*sin(phi)*sinh(s)/sinh(length)))


def registers(rng, k):
    # Expand both sides of a path of length three. Project the constant X words.
    angles = rng.uniform(.01, .2, 4)
    totals = [acosh(cosh(t)/cosh(t/k)) for t in angles]
    edges = [(0, 2), (0, 3), (1, 3)]
    sizes = [2, 1, 1, 3]
    parts = [rng.dirichlet(np.ones(n))*v for n, v in zip(sizes, totals)]
    rates = list(map(tanh, np.concatenate(parts)))
    start = np.cumsum([0]+sizes)
    lifted = [(a, b) for i, j in edges for a in range(start[i], start[i+1])
              for b in range(start[j], start[j+1])]
    blocks = []
    for n in sizes:
        basis = [tensor([np.array([[1, sign]])/sqrt(2)]*n) for sign in [1, -1]]
        blocks.append(np.array([[1, 1], [1, -1]])@np.vstack(basis)/sqrt(2))
    projection = tensor(blocks)
    actual = projection@graph_state(rates, lifted)@projection.T
    expected = graph_state(list(map(tanh, totals)), edges)
    close(actual/actual[0, 0], expected)


if __name__ == "__main__":
    rng = np.random.default_rng(199)
    for k in range(1, 101):
        for length in np.geomspace(.01, 25, 50):
            interpolation(rng, k, length)
    for k in range(2, 19):
        registers(rng, k)
        for size in range(1, 6):
            phases(rng, k, size)
    print("5000 interpolation checks, 85 phase ensembles and 17 two-sided projections passed")
