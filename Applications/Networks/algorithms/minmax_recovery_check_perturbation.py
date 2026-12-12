#!/usr/bin/env python3
"""Exact rational checks of the perturbation and recovery estimates in Lemma D."""

from fractions import Fraction as F
from functools import cache

from minmax_recovery_core import (
    INF, Mobius, Surd, compare, holonomy, lfp_bruteforce, lfp_max_only, make_net, option_value,
    same, threshold,
)

IDENTITY = (1, 0, 0, 1)
SMALL = F(1, 10**6)
LARGE = F(10**6)


def number(value):
    return INF if value is INF else Surd(F(value))


def rational(value):
    if value is INF:
        return INF
    assert value.q == 0, value
    return value.p


def clipped_bellman(net, w, m, cap, eta):
    assert 0 <= eta < 1 and 0 < m <= cap
    raw_values = (rational(value) for value in net.bellman([number(x) for x in w]))
    return tuple(cap if value is INF else min(cap, max(m, (1 - eta) * value))
                 for value in raw_values)


def clipped_fixed_point(raw, m, cap, eta):
    """Use the exact strategy solver with one floor and one cap vertex per coordinate."""
    n, edges, is_min, const = raw
    k = 1 - eta
    lifted = [(2 * n + s, t, (k * a, k * b, c, d)) for s, t, (a, b, c, d) in edges]
    lifted += [(i, n + i, IDENTITY) for i in range(n)]
    lifted += [(n + i, 2 * n + i, IDENTITY) for i in range(n)]
    constants = [None if value is None else k * value for value in const]
    network = make_net(3 * n, lifted, is_min + [False] * n + [True] * n,
                       constants + [m] * n + [cap] * n)
    point = tuple(map(rational, lfp_bruteforce(network)[2 * n:]))
    assert clipped_bellman(make_net(*raw), point, m, cap, eta) == point
    return point


def choose_min(net, w):
    """Rank original options and place infinite values after every finite value."""
    point = [number(x) for x in w]
    strategy = [None] * len(w)
    for v, is_min in enumerate(net.is_min):
        if is_min:
            values = [(option, rational(option_value(net, v, option, point)))
                      for option in [None, *net.incoming[v]]]
            strategy[v] = min(values, key=lambda item: (item[1] is INF,
                                                       0 if item[1] is INF else item[1]))[0]
    return strategy


def check_recovery(net, w, xstar, choices):
    strategy = choose_min(net, w)
    assert strategy == choices, (strategy, choices)
    for v, is_min in enumerate(net.is_min):
        if is_min:
            assert compare(option_value(net, v, strategy[v], xstar), xstar[v]) == 0
    assert same(lfp_max_only(net, strategy, "t5b"), xstar)


def check_residual(net, w, m, cap, eta, lam):
    image = clipped_bellman(net, w, m, cap, eta)
    k = 1 - eta
    assert 1 < lam and lam * k < 1
    assert image != w
    for value, updated in zip(w, image, strict=True):
        assert m <= value <= cap
        assert value <= lam * updated and updated <= lam * value
    lo = clipped_bellman(net, w, m, cap / lam, 1 - k / lam)
    hi = clipped_bellman(net, w, lam * m, cap, 1 - lam * k)
    assert all(a <= value <= b for a, value, b in zip(lo, w, hi, strict=True))
    return image


def check_smallness():
    constant = (1, [], [False], [1])
    assert tuple(map(rational, lfp_bruteforce(make_net(*constant)))) == (F(1),)
    assert clipped_fixed_point(constant, F(2), LARGE, SMALL) == (F(2),)

    # E4. A small cap ranks the bounded option below the ceiling even though its limit is 3.
    raw = (2, [(0, 0, (2, 1, 0, 1)), (0, 1, (3, 0, 1, 1))], [False, True], [0, F(14, 5)])
    net = make_net(*raw)
    xstar = lfp_bruteforce(net)
    assert tuple(map(rational, xstar)) == (INF, F(14, 5))
    small_cap = clipped_fixed_point(raw, SMALL, F(10), SMALL)
    assert small_cap == (F(10), (1 - SMALL) * F(30, 11))
    strategy = choose_min(net, small_cap)
    assert strategy[1] == 1
    assert tuple(map(rational, lfp_max_only(net, strategy, "t5b"))) == (INF, F(3))
    proper_box = clipped_fixed_point(raw, SMALL, LARGE, SMALL)
    check_recovery(net, proper_box, xstar, [None, None])

    # With the same large cap, a large discount eliminates the expanding threshold.
    for k in (F(1, 4), F(1, 16), F(1, 64)):
        eta = 1 - k
        point = clipped_fixed_point(raw, SMALL, LARGE, eta)
        assert point[0] == k / (1 - 2 * k) <= 2 * k * min(LARGE, 1 / eta)
        bad_strategy = choose_min(net, point)
        assert bad_strategy[1] == 1
        assert tuple(map(rational, lfp_max_only(net, bad_strategy, "t5b"))) == (INF, F(3))
    print("Smallness counterexamples passed for a high floor, low cap, and large discount.")


def check_identity_cycle():
    raw = (2, [(1, 0, IDENTITY), (0, 1, IDENTITY)], [True, False], [5, 1])
    net = make_net(*raw)
    xstar = lfp_bruteforce(net)
    assert tuple(map(rational, xstar)) == (F(1), F(1))
    eta = F(1, 1000)
    k = 1 - eta
    assert clipped_fixed_point(raw, SMALL, LARGE, F(0)) == (F(1), F(1))
    far = (F(5), F(5))
    assert clipped_bellman(net, far, SMALL, LARGE, F(0)) == far
    # At the boundary lambda*(1-eta)=1, the same far point still has admissible residual.
    image = clipped_bellman(net, far, SMALL, LARGE, eta)
    assert image == (5 * k, 5 * k)
    assert all(a <= b / k and b <= a / k for a, b in zip(far, image, strict=True))
    bad_strategy = choose_min(net, far)
    assert bad_strategy[0] is None
    assert tuple(map(rational, lfp_max_only(net, bad_strategy, "t5b"))) == far

    exact = clipped_fixed_point(raw, SMALL, LARGE, eta)
    assert exact == (k * k, k)
    check_recovery(net, exact, xstar, [0, None])
    lam = 1 + eta / 4
    lo = clipped_fixed_point(raw, SMALL, LARGE / lam, 1 - k / lam)
    hi = clipped_fixed_point(raw, lam * SMALL, LARGE, 1 - lam * k)
    for direction in (-1, 1):
        w = tuple(x * (1 + direction * eta / 8) for x in exact)
        check_residual(net, w, SMALL, LARGE, eta, lam)
        assert all(a <= value <= b for a, value, b in zip(lo, w, hi, strict=True))
        assert all(1 - 3 * eta <= x <= 1 for x in w)
        check_recovery(net, w, xstar, [0, None])
    print("Identity-cycle perturbation and strict residual constraint passed.")


def check_thresholds():
    # Each tuple records a holonomy, its positive threshold, and the discounted threshold.
    for eta in (F(1, 16), F(1, 64), F(1, 256)):
        k = 1 - eta
        for mapping, original, scaled in (
            ((F(1, 2), 1, 0, 1), F(2), 2 * k / (1 + eta)),
            ((2, 0, 1, 1), F(1), 2 * k - 1),
        ):
            a, b, c, d = mapping
            assert rational(threshold(Mobius.make(*mapping))) == original
            assert rational(threshold(Mobius.make(k * a, k * b, c, d))) == scaled
            assert original * (1 - 2 * eta) <= scaled < original
            raw = (1, [(0, 0, mapping)], [False], [F(1, 4)])
            assert clipped_fixed_point(raw, SMALL, LARGE, eta) == (scaled,)

        # Both the constant numerator and the quadratic term are nonzero.
        mapping = (2, 1, 1, 2)
        scaled = 1 - eta
        k = scaled * (scaled + 2) / (2 * scaled + 1)
        assert rational(threshold(Mobius.make(*mapping))) == 1
        assert rational(threshold(Mobius.make(2 * k, k, 1, 2))) == scaled
        assert 1 - 2 * (1 - k) <= scaled < 1
        raw = (1, [(0, 0, mapping)], [False], [F(1, 4)])
        assert clipped_fixed_point(raw, SMALL, LARGE, 1 - k) == (scaled,)

    # Cycle gain one and positive offset, with every edge separately scaled by k.
    raw = (2, [(1, 0, (2, 1, 0, 1)), (0, 1, (F(1, 2), 0, 0, 1))], [False, False], [0, 0])
    net = make_net(*raw)
    assert tuple(map(rational, lfp_bruteforce(net))) == (INF, INF)
    original_edges = [(s, t, Mobius.make(*mapping)) for s, t, mapping in raw[1]]
    assert threshold(holonomy(original_edges, [1, 0])) is INF
    for eta in (F(1, 16), F(1, 64), F(1, 256), F(1, 1024)):
        k = 1 - eta
        x0 = k / (1 - k**2)
        scaled_edges = [(s, t, Mobius.make(k * a, k * b, c, d))
                        for s, t, (a, b, c, d) in raw[1]]
        assert rational(threshold(holonomy(scaled_edges, [1, 0]))) == x0
        assert clipped_fixed_point(raw, SMALL, 1 / eta, eta) == (x0, k * x0 / 2)
        assert F(1, 3) <= eta * x0 <= F(1, 2)
        cap = 1 / (4 * eta)
        assert clipped_fixed_point(raw, SMALL, cap, eta) == (cap, k * cap / 2)
    print("Finite threshold scaling and capped/uncapped critical affine growth passed.")


def check_mixed_residuals():
    # v0 grows like 1/eta. At v1 the ceiling wins; at v2 a bounded edge wins.
    # At v3 every original option is infinite, and at v4 the infinite ceiling stands alone.
    edges = [(0, 0, (1, 1, 0, 1)), (0, 1, (3, 0, 1, 1)), (0, 1, IDENTITY),
             (0, 2, (2, 0, 1, 1)), (0, 2, IDENTITY), (0, 3, IDENTITY),
             (0, 3, (2, 1, 0, 1))]
    net = make_net(5, edges, [False, True, True, True, True], [0, F(14, 5), None, None, None])
    xstar = lfp_bruteforce(net)
    assert tuple(map(rational, xstar)) == (INF, F(14, 5), F(2), INF, INF)
    for eta in (F(1, 256), F(1, 1024), F(1, 4096)):
        k, lam, m = 1 - eta, 1 + eta / 4, eta**2
        # Both sides of the exact uncapped point, and a point just below an active cap.
        cases = ((2 / eta, F(4, 5) * k / eta), (2 / eta, F(5, 4) * k / eta),
                 (1 / (2 * eta), (1 - eta / 8) / (2 * eta)))
        for cap, w0 in cases:
            w = (w0, k * F(14, 5), k * 2 * w0 / (1 + w0), k * w0, cap)
            image = check_residual(net, w, m, cap, eta, lam)
            assert image[1:] == w[1:]
            scale = min(cap, 1 / eta)
            for v in (0, 3, 4):
                assert w[v] >= scale / 4
            for v in (1, 2):
                value = rational(xstar[v])
                # log(value / w[v]) <= value / w[v] - 1.
                assert 0 <= value / w[v] - 1 <= 3 * (eta + 1 / cap)
            assert option_value(net, 2, None, [number(x) for x in w]) is INF
            assert option_value(net, 2, 4, xstar) is INF
            assert all(option_value(net, 3, option, xstar) is INF
                       for option in [None, *net.incoming[3]])
            check_recovery(net, w, xstar, [None, None, 3, 5, None])
    print("Nine nonzero residuals passed finite estimates, growth, and original Min recovery.")


def check_precision_tradeoff():
    """Use a single strongly connected affine network for both precision obstructions."""
    capped_checks = residual_checks = 0
    for bits in (3, 5, 8, 12):
        gain = 2**bits
        for length in (2, 3, 5, 9):
            end, v0, v1 = length + 1, length + 2, length + 3
            edges = [(i - 1, i, (gain, 0, 0, 1)) for i in range(1, length + 1)]
            edges += [(length, end, IDENTITY), (length - 1, end, (2, 0, 0, 1)),
                      (v1, v0, IDENTITY), (v0, v1, IDENTITY),
                      (end, v0, IDENTITY), (v1, 0, (1, 0, 0, 8))]
            net = make_net(length + 4, edges, [False] * end + [True, True, False],
                           [1] + [0] * length + [None, 5, 1])
            exact = tuple(map(rational, lfp_bruteforce(net)))
            assert exact == (*[F(gain**i) for i in range(end)], F(2 * gain**(length - 1)), 1, 1)
            assert choose_min(net, exact)[end] == length + 1

            @cache
            def evaluate(policy):
                return tuple(map(rational, lfp_max_only(net, list(policy), "t5b")))

            cutoff = (bits - 1) * (length - 1)
            for q in [*range(1, cutoff + 1), cutoff + 1, cutoff + 2, 2 * cutoff]:
                cap = F(2**q)
                eta = 1 / cap
                k = 1 - eta
                # At both witnesses the return edge to the chain is below its lower datum.
                values = [k]
                for _ in range(length):
                    values.append(min(cap, k * gain * values[-1]))
                values.append(min(cap, k * min(values[length], 2 * values[length - 1])))
                if q <= cutoff:
                    w = (*values, max(eta, k**2), k)
                    assert clipped_bellman(net, w, eta, cap, eta) == w
                    assert w[length - 1] == w[length] == cap
                    policy = choose_min(net, w)
                    assert policy[end] == length
                    recovered = evaluate(tuple(policy))
                    assert recovered[end] == gain**length != exact[end]
                    capped_checks += 1
                    continue

                assert values[end] >= 7
                for shift in (0, eta):
                    w = (*values, F(5), 5 + shift)
                    assert all(eta <= value <= cap for value in w)
                    assert clipped_bellman(net, w, eta, cap, eta) == (*values, 5 * k, 5 * k)
                    ratio = w[v1] / (5 * k)
                    # The cube residual is log2(ratio)/q <= 2*(ratio - 1)/q.
                    assert ratio <= 1 + 2 * eta and 2 * (ratio - 1) < 4 * eta * q
                    policy = choose_min(net, w)
                    assert policy[v0] is None and (shift == 0 or 5 < w[v1])
                    recovered = evaluate(tuple(policy))
                    assert recovered[v0:] == (5, 5) != exact[v0:]
                    residual_checks += 1
    print(f"Strongly connected precision examples passed on {capped_checks} capped chains "
          f"and {residual_checks} identity-cycle probes.")


if __name__ == "__main__":
    check_smallness()
    check_identity_cycle()
    check_thresholds()
    check_mixed_residuals()
    check_precision_tradeoff()
