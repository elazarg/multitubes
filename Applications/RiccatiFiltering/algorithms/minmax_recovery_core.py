#!/usr/bin/env python3
"""Two-player Mobius networks: ground truth, reduction, log operator, residual bound, recovery.

Shared by the checks in this family.  Exact arithmetic comes from the repository solvers
(quadratic surds p + q*sqrt(r)); high-precision logarithms use the decimal module.

Model (min_max_networks.md): Max vertex v takes max(floor_v, max_e T_e(x_u)); Min vertex takes
min(ceiling_v, min_e T_e(x_u)); T_e(y) = (a y + b)/(c y + d) nonnegative Mobius; x* = lfp in
[0, oo]^V.
"""

from __future__ import annotations

import itertools
import math
import os
import random
import sys
from dataclasses import dataclass, field
from decimal import Decimal, getcontext
from fractions import Fraction as F

ALG = os.path.dirname(os.path.abspath(__file__))
if ALG not in sys.path:
    sys.path.insert(0, ALG)

import max_coupled_networks as mc  # noqa: E402
import min_max_networks as mm  # noqa: E402
import strongly_polynomial_networks as sp  # noqa: E402
from max_coupled_networks import INF, Mobius, Surd, compare  # noqa: E402

getcontext().prec = 60
DINF = Decimal("Infinity")


# --- Networks --------------------------------------------------------------------------------

def make_net(n, edges, is_min, const):
    """edges: list of (source, target, (a, b, c, d)); const: Fraction or None (= infinity)."""
    es = [mm.Edge(s, t, Mobius.make(*m), str(i)) for i, (s, t, m) in enumerate(edges)]
    cs = [INF if c is None else Surd(F(c)) for c in const]
    return mm.Network([f"v{i}" for i in range(n)], es, list(is_min), cs)


def random_map(rng, kind="mobius"):
    """Random nonnegative Mobius map, in the spirit of min_max_networks_check.random_map."""
    vals = [F(0), F(1, 2), F(1), F(2), F(3)]
    while True:
        if kind == "affine":
            g = rng.choice([F(1, 4), F(1, 2), F(2, 3), F(1), F(1), F(3, 2), F(2), F(3)])
            b = rng.choice([F(0), F(0), F(1, 2), F(1), F(2)])
            return (g, b, F(0), F(1))
        if kind == "identity-prone" and rng.random() < 0.5:
            g = rng.choice([F(1), F(1), F(2), F(1, 2)])
            return (g, F(0), F(0), F(1))
        a, b, c = (rng.choice(vals) for _ in range(3))
        d = rng.choice([F(1), F(2), F(3)])
        r = rng.random()
        if r < 0.3:
            c = F(0)
        elif r < 0.45:
            b = F(0)
        if a * d >= b * c and not (a == 0 and b == 0 and c == 0 and False):
            return (a, b, c, d)


def random_net(rng, nmax=4, emax=6, kind="mobius"):
    n = rng.randint(1, nmax)
    edges = [(rng.randrange(n), rng.randrange(n), random_map(rng, kind))
             for _ in range(rng.randint(1, emax))]
    is_min = [rng.random() < 0.5 for _ in range(n)]
    const = []
    for flag in is_min:
        if flag:
            const.append(rng.choice([None, None, F(1), F(2), F(1, 2), F(5)]))
        else:
            const.append(rng.choice([F(0), F(0), F(1, 2), F(1)]))
    return make_net(n, edges, is_min, const), (n, edges, is_min, const)


# --- Exact ground truth ----------------------------------------------------------------------

def max_only(net, tau):
    """The max-coupled network B_tau (Min vertices pinned to tau[v]: None = ceiling)."""
    n = len(net.vertices)
    edges, floors = [], [F(0)] * n
    for v in range(n):
        if not net.is_min[v]:
            floors[v] = net.constants[v].p
            for i in net.incoming[v]:
                e = net.edges[i]
                edges.append((e.source, v, e.mapping))
        else:
            choice = tau[v]
            if choice is None:
                if net.constants[v] is INF:
                    edges.append((v, v, Mobius.make(1, 1, 0, 1)))
                    floors[v] = F(1)
                else:
                    floors[v] = net.constants[v].p
            else:
                e = net.edges[choice]
                edges.append((e.source, v, e.mapping))
    return edges, floors


def lfp_max_only(net, tau, method="policy"):
    edges, floors = max_only(net, tau)
    names = list(net.vertices)
    if method == "policy":
        mnet = mc.Network(names, [mc.Edge(s, t, m, str(i)) for i, (s, t, m) in enumerate(edges)],
                          floors)
        return mc.solve(mnet).values
    snet = sp.Network(names, [sp.Edge(s, t, m, str(i)) for i, (s, t, m) in enumerate(edges)],
                      floors)
    return sp.solve(snet).values


def min_strategies(net):
    n = len(net.vertices)
    choices = [[None, *net.incoming[v]] if net.is_min[v] else [None] for v in range(n)]
    for combo in itertools.product(*choices):
        yield list(combo)


def lfp_bruteforce(net):
    """x* = min over Min strategies tau of lfp(B_tau), coordinatewise (attained by one tau)."""
    best = None
    for tau in min_strategies(net):
        vals = lfp_max_only(net, tau)
        if best is None:
            best = list(vals)
        else:
            best = [a if compare(a, b) <= 0 else b for a, b in zip(best, vals)]
    return best


def is_fixed(net, x):
    return all(compare(a, b) == 0 for a, b in zip(net.bellman(x), x))


def option_value(net, v, o, x):
    if o is None:
        return net.constants[v]
    e = net.edges[o]
    return e.mapping(x[e.source])


# --- Positivity and finiteness ---------------------------------------------------------------

def positivity(net):
    """Boolean least fixed point: the support of x* (sign pattern of the Kleene iterates)."""
    n = len(net.vertices)
    pos = [False] * n

    def opt_pos(v, o):
        if o is None:
            c = net.constants[v]
            return c is INF or c.p > 0 or c.q != 0
        m = net.edges[o].mapping
        return m.b > 0 or (m.a > 0 and pos[net.edges[o].source])

    changed = True
    while changed:
        changed = False
        for v in range(n):
            if pos[v]:
                continue
            opts = [None, *net.incoming[v]]
            new = (all if net.is_min[v] else any)(opt_pos(v, o) for o in opts)
            if new:
                pos[v], changed = True, True
    return pos


def at_infinity(m):
    if m.c > 0:
        return F(m.a / m.c)
    return INF if m.a > 0 else F(m.b / m.d)


@dataclass
class Reduced:
    keep: list            # original vertex indices
    is_min: list
    const: list           # Fraction, or None for an infinite ceiling
    edges: list           # (local source, local target, Mobius)
    inc: list = field(default_factory=list)

    def __post_init__(self):
        self.inc = [[] for _ in self.keep]
        for i, (s, t, m) in enumerate(self.edges):
            self.inc[t].append(i)


def reduce_network(net, pos, fin):
    """Restrict to positive finite vertices; edges from Z or J become constants or are dropped."""
    keep = [v for v in range(len(net.vertices)) if pos[v] and fin[v]]
    idx = {v: i for i, v in enumerate(keep)}
    is_min, const, edges = [], [], []
    for v in keep:
        mn = net.is_min[v]
        c = net.constants[v]
        cur = None if c is INF else c.p
        for i in net.incoming[v]:
            e = net.edges[i]
            u, m = e.source, e.mapping
            val = "edge"
            if u in idx and m.a > 0:
                edges.append((idx[u], idx[v], m))
                continue
            if m.a == 0:
                val = F(m.b / m.d)
            elif not pos[u]:
                val = F(m.b / m.d)
            else:  # u is infinite
                val = at_infinity(m)
            if val is INF:
                assert mn, "a Max vertex fed by an unbounded edge from an infinite vertex"
                continue
            if mn:
                cur = val if cur is None else min(cur, val)
            else:
                cur = max(cur, val)
        is_min.append(mn)
        const.append(cur)
    return Reduced(keep, is_min, const, edges)


# --- Decimal evaluation and the log operator -------------------------------------------------

def dec(x):
    if x is INF:
        return DINF
    if isinstance(x, F):
        return Decimal(x.numerator) / Decimal(x.denominator)
    p = Decimal(x.p.numerator) / Decimal(x.p.denominator)
    if x.q == 0:
        return p
    q = Decimal(x.q.numerator) / Decimal(x.q.denominator)
    r = Decimal(x.r.numerator) / Decimal(x.r.denominator)
    return p + q * r.sqrt()


def mob_dec(m, y):
    a, b, c, d = (dec(t) for t in (m.a, m.b, m.c, m.d))
    if y == DINF:
        return a / c if c > 0 else (DINF if a > 0 else b / d)
    return (a * y + b) / (c * y + d)


def red_bellman(red, y, box=None, eta=None):
    """B'(y) on the reduced network; optional scaling (1 - eta) and clamp to [m, M]."""
    out = []
    for i in range(len(red.keep)):
        c = red.const[i]
        best = DINF if c is None else dec(c)
        for k in red.inc[i]:
            s, _, m = red.edges[k]
            val = mob_dec(m, y[s])
            if red.is_min[i]:
                best = min(best, val)
            else:
                best = max(best, val)
        if eta is not None:
            best = best * (1 - eta)
        if box is not None:
            best = min(box[1], max(box[0], best))
        out.append(best)
    return out


def log_residual(red, y, box=None, eta=None):
    by = red_bellman(red, y, box, eta)
    return max(abs(a.ln() - b.ln()) for a, b in zip(by, y))


def log_dist(y, x):
    return max(abs(a.ln() - b.ln()) for a, b in zip(y, x))


# --- Float versions (fast, for searches) -----------------------------------------------------

def red_float(red):
    """Compile the reduced network to float data for fast residual evaluation."""
    edges = [(s, t, float(m.a), float(m.b), float(m.c), float(m.d)) for s, t, m in red.edges]
    const = [math.inf if c is None else float(c) for c in red.const]
    return edges, const


def residual_float(red, comp, z, box=None, eta=None):
    edges, const = comp
    y = [math.exp(t) for t in z]
    out = [c for c in const]
    for s, t, a, b, c, d in edges:
        val = (a * y[s] + b) / (c * y[s] + d)
        if red.is_min[t]:
            out[t] = min(out[t], val)
        else:
            out[t] = max(out[t], val)
    r = 0.0
    for i, o in enumerate(out):
        if eta is not None:
            o *= (1 - eta)
        if box is not None:
            o = min(box[1], max(box[0], o))
        r = max(r, abs(math.log(o) - z[i]))
    return r


# --- Cycles, holonomies and the constants of Proposition R -----------------------------------

def simple_cycles(nv, edges):
    """Edge-index lists of simple cycles (each rotation), edges given as (s, t, ...)."""
    out_edges = [[] for _ in range(nv)]
    for i, e in enumerate(edges):
        out_edges[e[0]].append(i)
    result = []

    def extend(path, visited, start):
        v = edges[path[-1]][1]
        if v == start:
            result.append(list(path))
            return
        if v in visited:
            return
        for i in out_edges[v]:
            extend(path + [i], visited | {v}, start)

    for i, e in enumerate(edges):
        extend([i], {e[0]}, e[0])
    return result


def holonomy(edges, cyc):
    h = Mobius.make(1, 0, 0, 1)
    for i in cyc:
        h = edges[i][2].after(h)
    return h


def is_identity_cycle(edges, cyc):
    return holonomy(edges, cyc).is_identity()


def threshold(h):
    """pi(h) = inf{t > 0 : h(t) <= t} for a Mobius holonomy (Layer B formulas)."""
    return sp.threshold(h)


@dataclass
class Conditioning:
    kappa: float          # relative error per unit (lambda - 1) on a cycle
    eps0: float           # admissible residual
    identity: bool        # an identity cycle exists (Proposition R void)
    detail: dict = field(default_factory=dict)


def prop_r_constants(red, box):
    """kappa and eps0 of Proposition R for the reduced network (scaled by eta if given)."""
    nv = len(red.keep)
    m_box, M_box = float(box[0]), float(box[1])
    kappa, lam_room = 1.0, math.inf  # lam_room: allowed n*eps
    identity = False
    for cyc in simple_cycles(nv, red.edges):
        h = holonomy(red.edges, cyc)
        al, be, ga, de = (float(t) for t in (h.a, h.b, h.c, h.d))
        if h.is_identity():
            identity = True
            continue
        if be > 0:
            pi = threshold(h)
            h0 = be / de
            if pi is INF:
                Mq = F(box[1])
                hMq = (h.a * Mq + h.b) / (h.c * Mq + h.d)
                room = min(F(h.b / h.d), hMq - Mq)
                # need (1 - e^{-n eps}) h(M) < room
                lam_room = min(lam_room, -math.log1p(-0.5 * float(room / hMq)))
            else:
                p = float(dec(pi))
                theta = h0 / p
                kappa = max(kappa, 2 * p / h0)
                lam_room = min(lam_room, math.log1p(theta / 2), math.log(2))
        else:
            A, D, G = h.a, h.d, h.c  # exact rationals: no cancellation in the comparisons
            if G > 0:
                if A > D:
                    kappa = max(kappa, float(A / (A - D)))
                    lam_room = min(lam_room, -math.log1p(-0.5 * float((A - D) / A)))
                else:
                    lam_room = min(lam_room, math.log1p(0.5 * float(F(box[0]) * G / D)))
            elif A > 0:
                pi_ = A / D
                if pi_ < 1:
                    lam_room = min(lam_room, -0.5 * math.log1p(float(pi_ - 1)))
                elif pi_ > 1:
                    lam_room = min(lam_room, 0.5 * math.log1p(float(pi_ - 1)))
    return Conditioning(kappa, lam_room / max(nv, 1), identity)


def prop_r_bound(cond, nv, eps):
    """Distance bound of Proposition R for a residual eps <= eps0."""
    up = math.log1p(cond.kappa * math.expm1(nv * eps))
    low_arg = cond.kappa * -math.expm1(-nv * eps)
    low = -math.log1p(-low_arg) if low_arg < 1 else math.inf
    return nv * eps + max(up, low)


# --- Gaps and recovery -----------------------------------------------------------------------

def extend_values(net, red, y):
    """Decimal values on all vertices: y on the reduced set, 0 on Z, infinity on J."""
    n = len(net.vertices)
    out = [None] * n
    for i, v in enumerate(red.keep):
        out[v] = y[i]
    return out


def option_gap(net, xstar):
    """min over vertices with 0 < x*_v < oo and non-tight options of |ln o(x*) - ln x*_v|."""
    gap = DINF
    for v in range(len(net.vertices)):
        xv = xstar[v]
        if xv is INF or compare(xv, Surd(F(0))) == 0:
            continue
        for o in [None, *net.incoming[v]]:
            val = option_value(net, v, o, xstar)
            if compare(val, xv) == 0:
                continue
            if val is INF:
                continue
            if compare(val, Surd(F(0))) == 0:
                continue
            gap = min(gap, abs(dec(val).ln() - dec(xv).ln()))
    return gap


def recover(net, pos, fin, red, y, tol, rng=None, method="t5b"):
    """Pick Min options tight within tol at y, then x-hat = lfp(B_tau) by the max-only solver."""
    n = len(net.vertices)
    full = extend_values(net, red, y)
    zero = Surd(F(0))
    tau = [None] * n
    for v in range(n):
        if not net.is_min[v]:
            continue
        opts = [None, *net.incoming[v]]
        if not pos[v]:
            tight = []
            for o in opts:
                if o is None:
                    c = net.constants[v]
                    if c is not INF and compare(c, zero) == 0:
                        tight.append(o)
                else:
                    e = net.edges[o]
                    m = e.mapping
                    if m.b == 0 and (m.a == 0 or not pos[e.source]):
                        tight.append(o)
        elif not fin[v]:
            tight = opts
        else:
            vals = []
            for o in opts:
                if o is None:
                    c = net.constants[v]
                    val = DINF if c is INF else dec(c)
                else:
                    e = net.edges[o]
                    u = e.source
                    if not pos[u]:
                        val = dec(F(e.mapping.b / e.mapping.d))
                    elif not fin[u]:
                        val = mob_dec(e.mapping, DINF)
                    else:
                        val = mob_dec(e.mapping, full[u])
                vals.append((o, val))
            best = min(val for _, val in vals)
            if best == DINF:
                tight = opts  # every option is infinite: all are tight
            else:
                tight = [o for o, val in vals
                         if val < DINF and abs(val.ln() - best.ln()) <= tol]
        assert tight, f"no tight option at {v}"
        tau[v] = rng.choice(tight) if rng is not None else tight[0]
    if method == "pair":
        return pair_value(net, tau, full, pos, fin, red, tol), tau
    return lfp_max_only(net, tau, "t5b" if method == "t5b" else "policy"), tau


def pair_value(net, tau, full, pos, fin, red, tol):
    """Mutant: evaluate one tight strategy pair by its functional graph (Theorem G route)."""
    n = len(net.vertices)
    choice = list(tau)
    for v in range(n):
        if net.is_min[v]:
            continue
        opts = [None, *net.incoming[v]]
        if not pos[v]:
            choice[v] = None
            continue
        vals = []
        for o in opts:
            if o is None:
                val = dec(net.constants[v].p)
            else:
                e = net.edges[o]
                u = e.source
                if not pos[u]:
                    val = dec(F(e.mapping.b / e.mapping.d))
                elif not fin[u]:
                    val = mob_dec(e.mapping, DINF)
                else:
                    val = mob_dec(e.mapping, full[u])
            vals.append((o, val))
        best = max(val for _, val in vals)
        if best == DINF:
            choice[v] = next(o for o, val in vals if val == DINF)
            continue
        # prefer an edge among the tight options (the functional-graph route uses edges)
        tight = [o for o, val in vals if val > 0 and abs(val.ln() - best.ln()) <= tol]
        edges_t = [o for o in tight if o is not None]
        choice[v] = edges_t[0] if edges_t else tight[0]
    return mm.evaluate(net, choice)


def same(x, y):
    return all(compare(a, b) == 0 for a, b in zip(x, y))


def bits(x):
    if x is INF:
        return 0
    return max(t.numerator.bit_length() + t.denominator.bit_length() for t in (x.p, x.q, x.r))


def input_bits(net):
    out = 1
    for e in net.edges:
        m = e.mapping
        for t in (m.a, m.b, m.c, m.d):
            out = max(out, t.numerator.bit_length() + t.denominator.bit_length())
    for c in net.constants:
        if c is not INF:
            out = max(out, c.p.numerator.bit_length() + c.p.denominator.bit_length())
    return out


def condition_k(net):
    return mm.condition_k(net) is None


def has_identity_cycle(net):
    edges = [(e.source, e.target, e.mapping) for e in net.edges]
    return any(is_identity_cycle(edges, c) for c in simple_cycles(len(net.vertices), edges))


def box_for(red, xstar):
    vals = [dec(xstar[v]) for v in red.keep]
    return (min(vals) / 2, max(vals) * 2)
