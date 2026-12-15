"""Reconstruct restricted sign preparations and check the two-qubit blocks."""

from itertools import product
from math import atan, atanh, comb, cos, cosh, exp, prod, sinh, sqrt

import numpy as np

from twin_interpolation_check import close, graph_state, tensor


def check(rates):
    t = np.array(rates)
    n = len(t)
    q = (1-t)/(1+t)
    u = prod(q)
    delta = sqrt(1-u*u)
    s = u/(1+delta)
    size = 2**n
    scale = (1+s*s)*sqrt(prod(1-t))/size
    signs = np.array(list(product([1, -1], repeat=n)))
    lengths = signs @ np.arctanh(np.sqrt(t))
    angles = signs @ np.arctan(np.sqrt(t))
    law = np.ones((size, size))/size
    if n == 4:
        rows = np.argsort(-abs(lengths))[:4]
        cols = np.flatnonzero(signs.sum(axis=1) == 0)[:4]
        law[:] = 1/(size-4)
        law[rows, :] = law[:, cols] = 0
        law[rows, cols] = 1
    close(law.sum(axis=1), 1)
    close(law.sum(axis=0), 1)
    bell = np.array([[1, 0, 1, 0], [0, 1, 0, 1], [0, 1, 0, -1], [1, 0, -1, 0]])/sqrt(2)
    state = np.zeros((4*size, 4*size), dtype=complex)
    count = 0
    for i, length in enumerate(lengths):
        r = np.sqrt(sinh(length)**2+np.sin(angles)**2)
        slack = delta*cosh(length)-law[i]@r
        assert slack >= -1e-12
        for j, angle in enumerate(angles):
            w = scale*law[i, j]
            if not w:
                continue
            a, b, c = w*exp(length), w*exp(-length), w*np.exp(-1j*angle)
            d, e = [w*(r[j]+slack+sign*delta*sinh(length)) for sign in [1, -1]]
            block = np.diag([a, b, d, e]).astype(complex)
            block[0, 1], block[1, 0] = c, c.conjugate()
            left = bell@block@bell.T
            pt = left.reshape(2, 2, 2, 2).transpose(0, 3, 2, 1).reshape(4, 4)
            assert min(np.linalg.eigvalsh(pt)) >= -1e-12
            assert min(np.linalg.eigvalsh(left)) >= -1e-12
            x, y, z = signs[i]*np.sqrt(t), signs[j]*np.sqrt(t*q), np.sqrt(q)
            close(x*x+y*y+z*z, 1)
            right = tensor([[[1+h, f-1j*g], [f+1j*g, 1-h]] for f, g, h in zip(x, y, z)])
            state += np.kron(left, right)
            count += 1
    # Average over the physical graph generators acting on a right site.
    z = np.repeat([1, -1, -1, 1], size)
    for i in range(n):
        flip = np.arange(4*size) ^ (1 << i)
        state = (state+state[np.ix_(flip, flip)]*np.outer(z, z))/2
    edges = list(product([0, 1], range(2, n+2)))
    close(state, graph_state([s, s]+rates, edges))
    return count


def scalar(n, t):
    u = ((1-t)/(1+t))**n
    beta, gamma = atan(sqrt(t)), atanh(sqrt(t))
    columns = [abs(cos((n-2*j)*beta)) for j in range(n+1)]
    counts = [comb(n, j) for j in range(n+1)]
    costs = [u*cosh((n-2*j)*gamma) for j in range(n+1)]
    if costs[0] > max(columns):
        return False
    hard = [j for j in range(n+1) if costs[j]**2 > u]
    num = sum(counts[j] for j in hard)
    assert num <= 2**(n-1)
    if num:
        central = counts[n//2]*(1+n % 2)
        assert central >= num
        assert all(costs[j] <= columns[n//2] for j in hard if j not in [0, n])
        used = 2*max(columns)**2+(num-2)*columns[n//2]**2
    else:
        used = 0
    remaining = (sum(c*c*m for c, m in zip(columns, counts))-used)/(2**n-num)
    assert all(c*c <= remaining+1e-13 for j, c in enumerate(costs) if j not in hard)
    return True


if __name__ == "__main__":
    cases = [[.37], [.04, .7], [.1, .2, .45], [1/3]*3, [.001]*4, [.34]*4, [.8]*4]
    cases += [[.05, .62, .002, .04], [.37, .4, .28, .18]]
    count = sum(check(rates) for rates in cases)
    for n in range(5, 51):
        assert not scalar(n, .0001)
    passed = sum(scalar(n, j/100) for n in range(5, 51) for j in range(1, 100))
    print(f"{len(cases)} states, {count} two-qubit blocks and 46 obstructions passed")
    print(f"Checked assignments in {passed} feasible cases among 4554 scalar tests")
