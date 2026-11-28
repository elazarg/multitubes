"""Independent check of parametric_germs against exact walk enumeration.

For each random network the checker composes the exact rational function of
theta along every walk (up to a length bound), finds the walk that is maximal on
a one-sided neighbourhood by evaluating at a point theta0 +/- delta below a root
bound for every difference, and differentiates that rational function exactly by
the quotient rule. No truncated series or lexicographic comparison is used.

Instances are acyclic, or cyclic with every edge non-improving near theta0
(x -> x - beta(theta) - gamma(theta)/(1 + x^2), beta, gamma >= 0), so the walks
enumerated contain a maximizer. Fixed instances check the counterexamples of
parametric-germs.md. Exit status 1 on any mismatch.
"""

import sys
import time
from fractions import Fraction as F
from math import factorial
from random import Random

from parametric_germs import (Edge, Network, NonTerminationError, NotSuperiorError,
                              RationalMap, germs)

# ------------------------------------------------ polynomials in h (lists)


def trim(p):
    while p and p[-1] == 0:
        p = p[:-1]
    return p


def padd(p, q):
    out = [F(0)] * max(len(p), len(q))
    for i, c in enumerate(p):
        out[i] += c
    for i, c in enumerate(q):
        out[i] += c
    return trim(out)


def pmul(p, q):
    if not p or not q:
        return []
    out = [F(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                out[i + j] += a * b
    return trim(out)


def ppow(p, n):
    out = [F(1)]
    for _ in range(n):
        out = pmul(out, p)
    return out


def peval(p, h):
    acc = F(0)
    for c in reversed(p):
        acc = acc * h + c
    return acc


def pderiv(p):
    return trim([i * c for i, c in enumerate(p)][1:])


def in_h(theta_poly, theta0):
    """Polynomial in theta, {power: c}, rewritten in h = theta - theta0 by Horner."""
    shift = [F(theta0), F(1)]
    top = max(theta_poly, default=0)
    acc = []
    for power in range(top, -1, -1):
        acc = padd(pmul(acc, shift), [F(theta_poly.get(power, 0))])
    return acc


def to_theta(h_poly, theta0):
    """Inverse of in_h: {power: c} in theta for sum c_j (theta - theta0)^j."""
    acc = []
    for j, c in enumerate(h_poly):
        acc = padd(acc, pmul([F(c)], ppow([F(-theta0), F(1)], j)))
    return {i: c for i, c in enumerate(acc) if c}


def apply_map(fmap, value, theta0):
    """Exact (N, D) of f(N/D, theta) with D(0) > 0."""
    num, den = value
    degree = max(i for i, _ in list(fmap.num) + list(fmap.den))

    def homog(poly):
        out = []
        for i in range(degree + 1):
            coeff = in_h({j: c for (a, j), c in poly.items() if a == i}, theta0)
            if coeff:
                out = padd(out, pmul(coeff, pmul(ppow(num, i), ppow(den, degree - i))))
        return out

    n, d = homog(fmap.num), homog(fmap.den)
    if peval(d, F(0)) == 0:
        raise AssertionError("denominator vanishes")
    if peval(d, F(0)) < 0:
        n, d = [-c for c in n], [-c for c in d]
    return n, d


def root_free_radius(p):
    """rho > 0 such that p has no root with 0 < |h| < rho (p not identically 0)."""
    m = next(i for i, c in enumerate(p) if c)
    rest = max((abs(c) for c in p[m + 1:]), default=F(0))
    return abs(p[m]) / (abs(p[m]) + rest)


def taylor(value, order):
    num, den = value
    out = []
    for j in range(order + 1):
        out.append(peval(num, F(0)) / peval(den, F(0)) / factorial(j))
        num, den = padd(pmul(pderiv(num), den), [-c for c in pmul(num, pderiv(den))]), \
            pmul(den, den)
    return tuple(out)


def one_sided_max(values, side):
    """Value maximal on (0, delta] (right) or [-delta, 0) (left)."""
    sign = 1 if side == "right" else -1
    delta = F(1, 2)
    for d in values:
        delta = min(delta, root_free_radius(d[1]) / 2)
    while True:
        h = sign * delta
        best = max(values, key=lambda v: peval(v[0], h) / peval(v[1], h))
        ok = True
        for other in values:
            diff = padd(pmul(best[0], other[1]), [-c for c in pmul(other[0], best[1])])
            if diff and (root_free_radius(diff) <= delta or peval(diff, h) <= 0):
                ok = False
                break
        if ok:
            return best
        delta /= 4


def walks(network, max_len):
    out = [[] for _ in range(network.size)]
    stack = [(v, []) for v in network.seeds]
    while stack:
        v, path = stack.pop()
        out[v].append((path[0] if path else v, path))
        if len(path) < max_len:
            for index, edge in enumerate(network.edges):
                if edge.tail == v:
                    stack.append((edge.head, path + [index]))
    return out


def truth(network, theta0, order, side, max_len):
    result = []
    for v, ws in enumerate(walks(network, max_len)):
        if not ws:
            result.append(None)
            continue
        values = []
        for _, path in ws:
            start = network.edges[path[0]].tail if path else v
            value = (in_h(dict(network.seeds[start]), theta0), [F(1)])
            for index in path:
                value = apply_map(network.edges[index].map, value, theta0)
            values.append(value)
        result.append(taylor(one_sided_max(values, side), order))
    return result


# ------------------------------------------------ random instances


def small(rng, choices=(-1, 0, 0, 1)):
    return F(rng.choice(choices))


def h_poly(rng, constant):
    return [F(constant), small(rng), small(rng)]


def edge_map(rng, theta0, kind):
    if kind == "affine" or kind == "cubic":
        gain = to_theta(h_poly(rng, rng.choice([F(1, 2), 1, 1, 2])), theta0)
        bias = to_theta(h_poly(rng, small(rng)), theta0)
        num = {(1, j): c for j, c in gain.items()}
        num.update({(0, j): c for j, c in bias.items()})
        if kind == "cubic":
            num[(3, 0)] = F(rng.choice([1, 2])) / 2
        return RationalMap(num)
    if kind == "shift":  # x - beta(theta), beta >= 0 near theta0
        b0 = F(rng.choice([0, 0, 1]))
        beta = to_theta([b0, small(rng) if b0 else F(0), F(rng.choice([0, 1]))], theta0)
        num = {(1, 0): F(1)}
        num.update({(0, j): -c for j, c in beta.items()})
        return RationalMap(num)
    # x - beta - gamma / (1 + x^2) with beta, gamma >= 0 near theta0 when `kind`
    # is "drop"; beta of either sign when "bump" (acyclic use only).
    if kind == "drop":
        b0 = F(rng.choice([0, 0, 1, 2]))
        beta = [b0, small(rng) if b0 else F(0), F(rng.choice([0, 1]))]
    else:
        beta = h_poly(rng, small(rng))
    g0 = F(rng.choice([0, 1, 1])) / 2
    gamma = [g0, small(rng) / 4 if g0 else F(0), F(rng.choice([0, 1])) / 4]
    beta_t, gamma_t = to_theta(beta, theta0), to_theta(gamma, theta0)
    num = {(1, 0): F(1), (3, 0): F(1)}
    for j, c in beta_t.items():  # -(beta)(1 + x^2)
        num[(0, j)] = num.get((0, j), F(0)) - c
        num[(2, j)] = num.get((2, j), F(0)) - c
    for j, c in gamma_t.items():
        num[(0, j)] = num.get((0, j), F(0)) - c
    return RationalMap(num, {(0, 0): 1, (2, 0): 1})


def random_network(rng, cyclic, theta0):
    size = rng.randint(3, 5 if cyclic else 6)
    edges = []
    for u in range(size):
        for v in range(size):
            forward = u < v and rng.random() < (0.45 if cyclic else 0.6)
            if forward or (cyclic and u >= v and rng.random() < 0.2):
                if cyclic:
                    kind = "drop" if rng.random() < 0.2 else "shift"
                else:
                    kind = rng.choice(["affine"] * 5 + ["cubic", "bump"])
                edges.append(Edge(u, v, edge_map(rng, theta0, kind)))
    seeds = {}
    for v in range(size):
        if v == 0 or rng.random() < 0.3:
            seeds[v] = to_theta(h_poly(rng, small(rng, (0, 1, 1, 2))), theta0)
    return Network(size, edges, seeds)


# ------------------------------------------------ fixed counterexamples


def fixed_checks():
    failures = []
    count = [0]

    def expect(label, cond):
        count[0] += 1
        if not cond:
            failures.append(label)

    def raises(label, error, *args, **kwargs):
        try:
            germs(*args, **kwargs)
        except error:
            expect(label, True)
        else:
            expect(label, False)

    x = (1, 0)
    # C1: a decreasing edge breaks the single-label pass (true right germ is |theta|).
    dec = Network(4, [Edge(0, 2, RationalMap({x: 1})), Edge(1, 2, RationalMap({x: 1})),
                      Edge(2, 3, RationalMap({x: -1}))], {0: {1: 1}, 1: {1: -1}})
    got = germs(dec, 1, 0, "right", "topological").coefficients[3]
    expect("C1 pass gives -theta", got == (0, -1))
    expect("C1 truth is |theta|", truth(dec, F(0), 1, "right", 3)[3] == (0, 1))
    # C2: loop x + theta is tight at 0 and z = +inf on the right; detected.
    loop = Network(1, [Edge(0, 0, RationalMap({x: 1, (0, 1): 1}))], {0: {}})
    raises("C2 detected", NonTerminationError, loop, 1)
    # C3: loop x + theta^3, order 2: the pass terminates at 0 although z = +inf.
    loop3 = Network(1, [Edge(0, 0, RationalMap({x: 1, (0, 3): 1}))], {0: {}})
    expect("C3 silent at order 2", germs(loop3, 2).coefficients[0] == (0, 0, 0))
    raises("C3 detected at order 3", NonTerminationError, loop3, 3)
    # C4: loop x + (theta - x)^3: z = max(theta, 0) near 0, walk values below it.
    cube = RationalMap({x: 1, (0, 3): 1, (1, 2): -3, (2, 1): 3, (3, 0): -1})
    loop4 = Network(1, [Edge(0, 0, cube)], {0: {}})
    expect("C4 wrong slope", germs(loop4, 1).coefficients[0] == (0, 0))
    expect("C4 left correct", germs(loop4, 3, side="left").coefficients[0] == (0,) * 4)
    value = 0.0  # floating point: exact iterates grow too large
    for _ in range(200000):
        value = cube_value(value, 0.1)
    expect("C4 iterates approach theta", 0.098 < value < 0.1)
    # C5: loop (1 - theta) x + theta: z jumps from 0 to 1; order 0 is silent.
    jump = Network(1, [Edge(0, 0, RationalMap({x: 1, (1, 1): -1, (0, 1): 1}))], {0: {}})
    expect("C5 silent at order 0", germs(jump, 0).coefficients[0] == (0,))
    raises("C5 detected at order 1", NonTerminationError, jump, 1)
    # C6: left germ uses the alternating order, not the reversed one.
    pair = Network(2, [Edge(0, 1, RationalMap({x: 1, (0, 2): 1})),
                       Edge(0, 1, RationalMap({x: 1, (0, 2): -1}))], {0: {}})
    expect("C6 left", germs(pair, 2, side="left", method="topological")
           .coefficients[1] == (0, 0, 1))
    expect("C6 truth", truth(pair, F(0), 2, "left", 1)[1] == (0, 0, 1))
    # C7: loop x - theta: exact on the right, improving on the left.
    drift = Network(1, [Edge(0, 0, RationalMap({x: 1, (0, 1): -1}))], {0: {}})
    expect("C7 right", germs(drift, 2, method="dijkstra").coefficients[0] == (0, 0, 0))
    raises("C7 left detected", NotSuperiorError, drift, 2, side="left", method="dijkstra")
    # C8: loop (x + 1)/2 without theta: z = 1 is a limit no walk attains.
    half = Network(1, [Edge(0, 0, RationalMap({x: F(1, 2), (0, 0): F(1, 2)}))], {0: {}})
    raises("C8 unattained limit", NonTerminationError, half, 0, max_rounds=50)
    return failures, count[0]


def cube_value(x, theta):
    return x + (theta - x) ** 3


def nonlinear_depth(network, path):
    return sum(max(i for i, _ in list(network.edges[e].map.num) +
                   list(network.edges[e].map.den)) > 1 for e in path)


def main():
    start = time.perf_counter()
    rng = Random(20261128)
    failures, fixed = fixed_checks()
    compared = {"acyclic": 0, "cyclic": 0}
    walks_seen = 0
    for trial in range(260):
        cyclic = trial % 2 == 1
        theta0 = F(rng.choice([0, 0, 1, -1])) / rng.choice([1, 2])
        while True:  # keep exact walk enumeration small
            net = random_network(rng, cyclic, theta0)
            max_len = net.size + 1 if cyclic else net.size
            found = walks(net, max_len)
            count = sum(len(w) for w in found)
            if count <= 200 and max(nonlinear_depth(net, path) for w in found
                                    for _, path in w) <= 2:
                break
        order = rng.choice([1, 2, 3])
        walks_seen += count
        methods = ["label-correcting", "dijkstra"] if cyclic else \
            ["topological", "label-correcting"]
        for side in ("right", "left"):
            expected = truth(net, theta0, order, side, max_len)
            for method in methods:
                got = germs(net, order, theta0, side, method).coefficients
                if got != expected:
                    failures.append(f"trial {trial} {side} {method}: {got} != {expected}")
                compared["cyclic" if cyclic else "acyclic"] += sum(
                    e is not None for e in expected)
    elapsed = time.perf_counter() - start
    print(f"compared {compared['acyclic']} acyclic and {compared['cyclic']} cyclic "
          f"vertex germs ({walks_seen} walks enumerated), {fixed} fixed counterexample checks, "
          f"{elapsed:.1f}s")
    for failure in failures:
        print("FAIL", failure)
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
