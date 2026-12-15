"""Finite checks of the copy interpolation formulas, using unnormalized matrices."""

from itertools import product
from math import cos, cosh, pi, prod, sin, sinh, sqrt, tanh

import numpy as np


def tensor(matrices):
    out = np.array([[1.]])
    for matrix in matrices:
        out = np.kron(out, matrix)
    return out


def graph_state(rates, edges):
    words = list(product((0, 1), repeat=len(rates)))
    signs = np.array([(-1)**sum(w[i]*w[j] for i, j in edges) for w in words])
    return tensor([[[1, t], [t, 1]] for t in rates])*np.outer(signs, signs)


def close(a, b):
    np.testing.assert_allclose(a, b, atol=2e-12, rtol=2e-12)


def phase_mean(phi, s, total):
    return cos(phi)*cosh(s)/cosh(total) + 1j*sin(phi)*sinh(s)/sinh(total)


def lift(h, phi):
    """Enumerate the branches of the recursive phase sampler before the even twirl."""
    if len(h) == 1:
        yield 1., [phi]
        return
    k = len(h)//2
    z = phase_mean(phi, sum(h[:k])-sum(h[k:]), sum(h))
    for sign in [1, -1]:
        diff = np.angle(z) + (pi if sign == -1 else 0)
        for p, x in lift(h[:k], (phi+diff)/2):
            for q, y in lift(h[k:], (phi-diff)/2):
                yield p*q*(1+sign*abs(z))/2, x+y


def phases(h, a, phi):
    total, b = sum(h), 1-a
    words = np.array(list(product([1, -1], repeat=len(h))))
    matrix = np.zeros((len(words), len(words)), dtype=complex)
    for weight, angles in lift(h, phi):
        for signs in words:
            if prod(signs) == 1:
                factors = []
                for x, angle, sign in zip(h, angles, signs):
                    z = (a*b)**(x/(2*total))*sign*np.exp(1j*angle)
                    factors.append([[a**(x/total), z], [z.conjugate(), b**(x/total)]])
                matrix += weight*tensor(factors)*2/len(words)
    expected = np.zeros_like(matrix)
    for i, s in enumerate(words @ h):
        alpha = (1+s/total)/2
        expected[i, i] = a**alpha*b**(1-alpha)
        expected[i, ~i] = sqrt(a*b)*phase_mean(phi, s, total)
    close(matrix, expected)


def blocks(h, marks):
    edges, rates = [(0, 1), (1, 2)], [.13, .28, .21]
    k, dim = len(h), 8
    v = graph_state(rates, edges)
    t = tensor([np.diag([1, -1]) if i in marks else np.eye(2) for i in range(3)])
    e, d = (v+t@v@t)/2, (v-t@v@t)/2
    u = tensor([np.array([[1, 1], [1, -1]])/sqrt(2)]*k+[np.eye(dim)])
    new = [(k+i, k+j) for i, j in edges]+[(i, k+j) for i in range(k) for j in marks]
    actual = graph_state(list(map(tanh, h))+rates, new)*prod(map(cosh, h))
    expected = np.zeros_like(actual)
    for i, eps in enumerate(product([1, -1], repeat=k)):
        s = np.dot(h, eps)
        factor = cosh(s)*np.eye(dim)+sinh(s)*t
        for j, block in [(i, e), (2**k-1-i, d)]:
            expected[i*dim:(i+1)*dim, j*dim:(j+1)*dim] = factor@block
    close(u@actual@u, expected)


def grid(rng, k):
    a = rng.uniform(.01, .99, k)
    b = 1-a
    values = np.array([prod(np.where(w, a, b)) for w in product([0, 1], repeat=k)])
    for j in range(1, k):
        mean = np.mean([v for i, v in enumerate(values) if i.bit_count() == j])
        assert mean+1e-12 >= prod(a)**(j/k)*prod(b)**(1-j/k)
    delta, q = rng.uniform(.0001, 10), rng.random()
    assert sinh(q*delta) >= q*delta
    assert 1-delta/sinh(delta) <= delta**2/6+1e-14


def simultaneous(k):
    # Two overlapping types. Compare X dephasing with the exact graph-basis mixture.
    masks = [[0, 1], [1, 2]]
    h = [[.11, .37], [.23, .4]]
    totals = list(map(sum, h))
    r = [.7*np.exp(-2*sum(x for x, n in zip(totals, masks) if j in n)) for j in range(3)]
    edges = [(j, 3+2*i+b) for i, n in enumerate(masks) for j in n for b in range(2)]
    rho = graph_state(r+list(map(tanh, h[0]+h[1])), edges)/128
    actual, expected, bound = rho, rho, 0
    for i, n in enumerate(masks):
        delta = 2*totals[i]/k
        p = 1-delta/sinh(delta)
        dephased = actual
        for j in [3+2*i, 4+2*i]:
            flip = np.arange(128) ^ (1 << (6-j))
            dephased = (dephased+dephased[np.ix_(flip, flip)])/2
        actual = (1-p)*actual+p*dephased
        t = tensor([np.diag([1, -1]) if j in n else np.eye(2) for j in range(7)])
        expected = (1-p/2)*expected+(p/2)*t@expected@t
        bound += p*sum(r[j] for j in n)/2
    close(actual, expected)
    assert sum(abs(np.linalg.eigvalsh(actual-rho)))/2 <= bound <= 1/(np.e*k)**2


def parity(rng, n):
    # On each T eigenspace, the interpolated diagonal is a weighted sum
    # of the endpoints. Compare against its two positive parity terms.
    length = rng.uniform(.1, 2)
    alpha = rng.choice([.5, rng.uniform(.01, .99)])
    s = (2*alpha-1)*length
    t = tensor([np.diag([1., -1.])]*n)
    identity = np.eye(2**n)
    a = rng.uniform(.01, .99)
    b = 1-a
    v = tensor([rng.normal(size=(2, 1))+1j*rng.normal(size=(2, 1)) for _ in range(n)])
    r = v@v.conj().T/(v.conj().T@v)[0, 0]
    even = (r+t@r@t)/2
    g = a**alpha*b**(1-alpha)

    def shift(x):
        return cosh(x)*identity+sinh(x)*t

    actual = (alpha*a*shift(s-length)+(1-alpha)*b*shift(s+length)-g*identity)@even
    expected = np.zeros_like(actual)
    for sign in [1, -1]:
        p = (identity+sign*t)/2
        weight = alpha*a*np.exp(sign*(s-length))+(1-alpha)*b*np.exp(sign*(s+length))-g
        assert weight >= -1e-12
        if alpha == .5:
            close(weight, (sqrt(a)*np.exp(-sign*length/2)-sqrt(b)*np.exp(sign*length/2))**2/2)
        expected += weight*p@r@p
    close(actual, expected)


def witness(rng):
    # Test the lifted functional on physical blocks and on product vectors.
    def hermitian():
        a = rng.normal(size=(4, 4))+1j*rng.normal(size=(4, 4))
        return a+a.conj().T

    p, q, m = hermitian(), hermitian(), hermitian()
    c = hermitian()+1j*hermitian()
    j = np.block([[p, c], [c.conj().T, q]])
    lifted = np.kron(np.diag([0, .5, .5, 0]), m)
    ix = np.r_[0:4, 12:16]
    lifted[np.ix_(ix, ix)] = j
    length = rng.uniform(.1, 1)
    rates = [.21, .17]
    h = np.array([[1, 1], [1, -1]])/sqrt(2)

    def physical(k):
        u = tensor([h]*k+[np.eye(4)])
        g = graph_state([tanh(length/k)]*k+rates, [(i, k) for i in range(k)]+[(k, k+1)])
        return (u@g@u)*cosh(length/k)**k

    state = physical(2)
    logical = physical(1)
    e = state[4:8, 4:8]
    close(np.trace(lifted@state), np.trace(j@logical)+np.trace(m@e))
    x, y, z, w = rng.normal(size=(4, 2))+1j*rng.normal(size=(4, 2))
    v = np.kron(x, y)
    r = np.kron(z, w)
    a = np.kron(v, r)
    b = np.kron(v[[0, 3]], r)
    surplus = (abs(v[1])-abs(v[2]))**2/2
    close(a.conj()@lifted@a, b.conj()@j@b+(abs(v[0]*v[3])+surplus)*(r.conj()@m@r))


if __name__ == "__main__":
    rng = np.random.default_rng(197)
    for k in range(1, 6):
        h = list(rng.uniform(.01, .8, k))
        for marks in [[], [1], [0, 2]]:
            blocks(h, marks)
        for a, phi in [(.03, .7), (.5, pi/2), (.87, -2.1)]:
            phases(h, a, phi)
    for k in range(1, 11):
        simultaneous(k)
        for _ in range(10):
            grid(rng, k)
            witness(rng)
            parity(rng, (k-1)%5+1)
    print("15 block matrices, 15 phase lifts, 10 splits, 100 grid, parity and witness checks passed")
