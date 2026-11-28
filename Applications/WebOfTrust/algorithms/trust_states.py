#!/usr/bin/env python3
"""Self-consistent belief states of an endorsement network.

Every agent v holds a probability p_v in [0, 1] for one proposition and takes

    p_v = max(evidence_v, max over endorsements e: u -> v of T_e(p_u)),

the belief carried by its most persuasive chain. An endorsement is a likelihood-ratio update
(bayes L: p -> L p / ((L - 1) p + 1)), an introducer that errs with probability e
(flip e: p -> e + (1 - 2e) p), an attenuation (discount k: p -> k p), or a mix toward a base rate
(forget [t, a]: p -> t p + (1 - t) a). The odds chart y = p / (1 - p) turns every endorsement into
a nonnegative Mobius map of [0, oo] (Lemma 0 of mobius-fixed-levels.md), with certainty p = 1 at
y = oo. This module wraps three modules of the RiccatiFiltering dossier:

* mobius_fixed_levels lists every self-consistent state as the join of the least state with a
  downset of generators (echo-chamber activations and certainty states);
* stable_equilibrium classifies states without certainty, and the greatest one;
* equilibrium_sensitivity gives one-sided Taylor germs of the equilibrium in a parameter when
  every closed walk of endorsements contains a fallible relay.

Added here: the classification of states with certainty in probability coordinates (the
certainty block is a min-times linearization with derivatives at p = 1), the selection of the
unique candidate for a stable state among all states, and the chart composition that carries
parametric endorsements into odds and the germs back into probabilities. Arithmetic is exact.
"""

from __future__ import annotations

import json
import sys
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path
from typing import Any

# The wrapped modules live in a sibling dossier; keep that directory free of bytecode caches.
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "RiccatiFiltering" / "algorithms"))

import equilibrium_sensitivity as es  # noqa: E402
import max_coupled_networks as mcn  # noqa: E402
import mobius_fixed_levels as mfl  # noqa: E402
import stable_equilibrium as se  # noqa: E402

INF = mcn.INF
Poly = list[Fraction]
PolyMatrix = tuple[Poly, Poly, Poly, Poly]
UNIT = mfl.Frame(Fraction(0), Fraction(1))  # The odds chart y -> y / (1 + y) onto [0, 1].
KINDS = ("bayes", "flip", "discount", "forget")


# ------------------------------------------------------------------------------ the charts

def neg(p: Poly) -> Poly:
    return [-x for x in p]


def sub(p: Poly, q: Poly) -> Poly:
    return es.poly_add(p, neg(q))


def odds_matrix(m: PolyMatrix) -> PolyMatrix:
    """The normal form of p -> (a p + b)/(c p + d) in the odds chart: (a+b, b, c+d-a-b, d-b).

    It is adj(phi) M phi with phi = (1, 0, 1, 1), the matrix of y -> y / (1 + y)."""
    a, b, c, d = m
    return es.poly_add(a, b), b, sub(es.poly_add(c, d), es.poly_add(a, b)), sub(d, b)


@dataclass(frozen=True, slots=True)
class Endorsement:
    name: str
    source: int
    target: int
    kind: str
    params: tuple[Poly, ...]

    def probability_matrix(self) -> PolyMatrix:
        """(a, b, c, d) of the endorsement as a map of probabilities, polynomial in theta."""
        one: Poly = [Fraction(1)]
        if self.kind == "bayes":
            (ratio,) = self.params
            return ratio, [], sub(ratio, one), one
        if self.kind == "flip":
            (error,) = self.params
            return sub(one, es.poly_mul([Fraction(2)], error)), error, [], one
        if self.kind == "discount":
            (keep,) = self.params
            return keep, [], [], one
        keep, base = self.params
        return keep, es.poly_mul(sub(one, keep), base), [], one

    def odds_matrix(self) -> PolyMatrix:
        return odds_matrix(self.probability_matrix())


def check_range(name: str, kind: str, values: Sequence[Fraction]) -> None:
    bad = {
        "bayes": lambda L: L <= 0,
        "flip": lambda e: not 0 <= e <= Fraction(1, 2),
        "discount": lambda k: not 0 <= k <= 1,
    }
    if kind == "forget":
        keep, base = values
        if not (0 <= keep <= 1 and 0 <= base <= 1):
            raise ValueError(f"endorsement {name}: forget needs retention and base rate in [0, 1]")
    elif bad[kind](values[0]):
        rule = {"bayes": "L > 0", "flip": "0 <= e <= 1/2", "discount": "0 <= k <= 1"}[kind]
        raise ValueError(f"endorsement {name}: {kind} needs {rule}")


class TrustNetwork:
    """Agents, endorsements and direct evidence; parameters are polynomials in theta."""

    def __init__(self, agents: Sequence[str], endorsements: Sequence[Endorsement],
                 evidence: Sequence[Poly], theta0: Fraction):
        self.agents = list(agents)
        self.endorsements = list(endorsements)
        self.evidence = list(evidence)
        self.theta0 = theta0

    @classmethod
    def from_json(cls, request: Mapping[str, Any]) -> TrustNetwork:
        names = list(request.get("agents", []))
        for spec in request["endorsements"]:
            for end in (spec["from"], spec["to"]):
                if end not in names:
                    names.append(end)
        position = {name: index for index, name in enumerate(names)}
        theta0 = es.rational(request.get("theta0", 0))
        evidence: list[Poly] = [[] for _ in names]
        for name, value in request.get("evidence", {}).items():
            evidence[position[name]] = es.polynomial(value)
            level = es.poly_eval(evidence[position[name]], theta0)
            if not 0 <= level <= 1:
                raise ValueError(f"evidence of {name} must lie in [0, 1]")
        endorsements = []
        for index, spec in enumerate(request["endorsements"]):
            kinds = [kind for kind in KINDS if kind in spec]
            if len(kinds) != 1:
                raise ValueError(f"endorsement {index} needs exactly one of {', '.join(KINDS)}")
            kind = kinds[0]
            raw = spec[kind]
            params = tuple(es.polynomial(x) for x in raw) if kind == "forget" else (
                es.polynomial(raw),)
            if len(params) != (2 if kind == "forget" else 1):
                raise ValueError(f"endorsement {index}: forget takes [retention, base rate]")
            name = str(spec.get("id", f"{spec['from']}->{spec['to']}"))
            check_range(name, kind, [es.poly_eval(p, theta0) for p in params])
            endorsements.append(Endorsement(name, position[spec["from"]], position[spec["to"]],
                                            kind, params))
        return cls(names, endorsements, evidence, theta0)

    @property
    def parametric(self) -> bool:
        polys = [p for e in self.endorsements for p in e.params] + self.evidence
        return any(len(p) > 1 for p in polys)

    def at(self, theta: Fraction | None = None, *, evidence_chart: bool = True) -> mfl.Network:
        """The network at one parameter value, in normal form on [0, oo] through the odds chart.

        evidence_chart=False (evidence read as odds instead of probabilities) is a deliberately
        wrong variant, kept for the checker's mutation test."""
        theta = self.theta0 if theta is None else theta
        request = {
            "vertices": self.agents,
            "intervals": {name: [0, 1] for name in self.agents},
            "floors": {name: str(es.poly_eval(p, theta))
                       for name, p in zip(self.agents, self.evidence) if p},
            "edges": [{"id": e.name, "source": self.agents[e.source],
                       "target": self.agents[e.target],
                       "map": [str(es.poly_eval(p, theta)) for p in e.probability_matrix()]}
                      for e in self.endorsements],
        }
        network = mfl.Network.from_json(request)
        for e, edge in zip(self.endorsements, network.edges):  # Lemma 0 agrees with the chart.
            a, b, c, d = (es.poly_eval(p, theta) for p in e.odds_matrix())
            if a * d != b * c:
                m = edge.mapping
                assert (a / d, b / d, c / d) == (m.a, m.b, m.c), "odds chart disagrees with mfl"
        if not evidence_chart:
            network.floors = [mcn.Surd(es.poly_eval(p, theta)) if p else mcn.ZERO
                              for p in self.evidence]
        return network


def edge_class(mapping: mcn.Mobius) -> str:
    """The class of a normal-form edge map in trust terms."""
    if mapping.a * mapping.d == mapping.b * mapping.c:
        return "constant"
    keeps_certainty = mapping.c == 0
    keeps_doubt = mapping.b == 0
    if keeps_certainty and keeps_doubt:
        return "bayes-linear"
    if keeps_certainty:
        return "certainty-preserving"
    if keeps_doubt:
        return "disbelief-preserving"
    return "fallible"


# ------------------------------------------------------------------- classification of states

@dataclass(slots=True)
class CertaintyVerdict:
    """The certainty block: agents at p = 1 and the support of each."""

    status: str  # "stable", "unstable" or "degenerate"; "stable" when nobody is certain
    direct: list[int] = field(default_factory=list)  # Certain from direct evidence.
    amplifying: list[tuple[list[int], Fraction]] = field(default_factory=list)  # Gain > 1.
    neutral: list[tuple[list[int], Fraction]] = field(default_factory=list)  # Gain = 1.
    unsupported: list[int] = field(default_factory=list)  # Supported only by gain < 1.
    weakly_supported: list[int] = field(default_factory=list)  # Best support has gain 1.


@dataclass(slots=True)
class Verdict:
    status: str
    finite: se.Verdict
    certainty: CertaintyVerdict


def finite_block(network: mfl.Network, point: Sequence[mcn.Number]) -> se.Verdict:
    """stable_equilibrium's multiplier test on the agents that are not certain."""
    keep = [v for v, value in enumerate(point) if value is not INF]
    index = {v: i for i, v in enumerate(keep)}
    edges, origin = [], []
    for k, edge in enumerate(network.edges):
        if edge.source in index and edge.target in index:
            edges.append(mcn.Edge(index[edge.source], index[edge.target], edge.mapping,
                                  edge.name))
            origin.append(k)
    restricted = mfl.Network([network.vertices[v] for v in keep], edges,
                             [network.floors[v] for v in keep],
                             [network.frames[v] for v in keep])
    verdict = se.multiplier_test(restricted, [point[v] for v in keep])
    if verdict.cycle is not None:
        verdict.cycle = [origin[k] for k in verdict.cycle]
    return verdict


def certainty_block(network: mfl.Network, point: Sequence[mcn.Number], *,
                    support: str = "gain") -> CertaintyVerdict:
    """Linear stability of the certain agents (Proposition 1' of trust-states.md).

    Near p = 1 the doubt z = 1/y of a certain agent is the minimum, over its tight certainty-
    preserving endorsements, of (d/a) times the doubt of the endorser: a min-times system whose
    weights are the derivatives at p = 1. A certain agent recovers from small doubt exactly when
    it is reached, along such endorsements among certain agents, from direct certainty or from a
    closed walk with gain product a/d above one. support="none" (certainty always stable) and
    support="inverted" (gains d/a) are deliberately wrong variants, kept for the checker."""
    certain = [v for v, value in enumerate(point) if value is INF]
    if not certain:
        return CertaintyVerdict("stable")
    members = set(certain)
    arcs = [(e.source, e.target, i) for i, e in enumerate(network.edges)
            if e.source in members and e.target in members and e.mapping.c == 0
            and e.mapping.a > 0]
    direct = [v for v in certain if network.floors[v] is INF]
    if support == "none":
        return CertaintyVerdict("stable", direct)
    weight = {}
    for _, _, i in arcs:
        m = network.edges[i].mapping
        weight[i] = m.a / m.d if support == "gain" else m.d / m.a
    level = {v: 0 for v in certain}
    result = CertaintyVerdict("stable", direct)
    for v in direct:
        level[v] = 2
    for component in mcn.strong_components(sorted(certain), arcs):
        inside = set(component)
        inner = [(s, t, i) for s, t, i in arcs if s in inside and t in inside]
        if not inner:
            continue
        test = se.cycle_test(component, inner, weight, Fraction(1))
        if test.status == "unstable":  # A closed walk whose gain product exceeds one.
            result.amplifying.append((test.cycle, test.product))  # type: ignore[arg-type]
            rank = 2
        elif test.status == "degenerate":
            result.neutral.append((test.cycle, test.product))  # type: ignore[arg-type]
            rank = 1
        else:
            continue
        for v in component:
            level[v] = max(level[v], rank)
    changed = True
    while changed:  # Support flows forward along certainty-preserving endorsements.
        changed = False
        for s, t, _ in arcs:
            if level[s] > level[t]:
                level[t], changed = level[s], True
    result.unsupported = [v for v in certain if level[v] == 0]
    result.weakly_supported = [v for v in certain if level[v] == 1]
    result.status = ("unstable" if result.unsupported else
                     "degenerate" if result.weakly_supported else "stable")
    return result


def classify(network: mfl.Network, point: Sequence[mcn.Number], *,
             support: str = "gain") -> Verdict:
    """Stable, unstable or degenerate, in probability coordinates, for any fixed point."""
    finite = finite_block(network, point)
    certainty = certainty_block(network, point, support=support)
    statuses = {finite.status, certainty.status}
    status = ("unstable" if "unstable" in statuses else
              "degenerate" if "degenerate" in statuses else "stable")
    return Verdict(status, finite, certainty)


# ---------------------------------------------------------------------------------- analysis

@dataclass(slots=True)
class State:
    generators: list[int]
    values: list[mcn.Number]
    verdict: Verdict


@dataclass(slots=True)
class TrustAnalysis:
    trust: TrustNetwork
    network: mfl.Network
    structure: mfl.Structure
    states: list[State]
    count: int
    greatest_finite: State | None  # None when some agent is certain in every state.
    zero_set: se.Verdict | None  # stable_equilibrium's zero-set test of greatest_finite.
    activated: State  # The least state above every activation generator.
    stable: State | None  # The stable state, if any (Theorem C of trust-states.md).
    selection_claimed: bool  # False on a continuum (a live ray).


def without_top(structure: mfl.Structure) -> mfl.Structure:
    """Drop the generators that are only certainty generators (a deliberately wrong variant)."""
    gens = [g for g in structure.generators if g.kinds != ["top"]]
    below = [[j for j in range(len(gens)) if j != i and mfl.leq(gens[j].values, gens[i].values)]
             for i in range(len(gens))]
    return mfl.Structure(structure.network, structure.least, gens, below, structure.rays,
                         structure.solves)


def analyze(trust: TrustNetwork, limit: int = 64, *, support: str = "gain",
            selection: str = "activated", keep_top: bool = True,
            evidence_chart: bool = True) -> TrustAnalysis:
    """All states, their classes, the greatest finite state and the stable state.

    selection="greatest finite" (the stable-equilibrium candidate offered even when activation
    reaches certainty), keep_top=False and evidence_chart=False are deliberately wrong variants,
    kept for the checker's mutation test, as is support (see certainty_block)."""
    network = trust.at(evidence_chart=evidence_chart)
    structure = mfl.analyze(network)
    if not keep_top:
        structure = without_top(structure)
    gens = structure.generators
    states, count = [], 0
    for downset in structure.downsets():
        count += 1
        if count <= limit:
            values = structure.point_of(downset)
            states.append(State(sorted(downset), values,
                                classify(network, values, support=support)))
    activation = [i for i, g in enumerate(gens) if "activation" in g.kinds]
    act_values = structure.point_of(activation)
    act_below = [i for i, g in enumerate(gens) if mfl.leq(g.values, act_values)]
    activated = State(act_below, act_values, classify(network, act_values, support=support))
    greatest, zero_set = None, None
    if se.finite(structure.least.values):
        finite_gens = [i for i, g in enumerate(gens) if se.finite(g.values)]
        values = structure.point_of(finite_gens)
        greatest = State(finite_gens, values, classify(network, values, support=support))
        if structure.finite:
            zero_set = se.zero_set_test(network, values)
    candidate = activated if selection == "activated" else greatest
    stable = candidate if candidate is not None and candidate.verdict.status == "stable" \
        else None
    return TrustAnalysis(trust, network, structure, states, count, greatest, zero_set, activated,
                         stable if structure.finite else None, structure.finite)


def probabilities(values: Sequence[mcn.Number]) -> list[mcn.Surd]:
    """Normal-form values as beliefs in [0, 1]."""
    out = []
    for value in values:
        result = UNIT.from_base(value)
        assert isinstance(result, mcn.Surd)
        out.append(result)
    return out


# ------------------------------------------------------------------------------- sensitivity

PHI: list[Poly] = [[Fraction(1)], [Fraction(0)], [Fraction(1)], [Fraction(1)]]


@dataclass(slots=True)
class TrustSensitivity:
    status: str  # "finite", "hypothesis fails", "no finite equilibrium" or "invalid"
    reason: str = ""
    result: es.Sensitivity | None = None
    agents: int = 0
    names: dict[int, str] = field(default_factory=dict)  # Option names in trust terms.
    right: list[list[es.Num]] = field(default_factory=list)  # Probability germs per agent.
    left: list[list[es.Num]] = field(default_factory=list)


def parametric_network(trust: TrustNetwork) -> tuple[dict[str, Any], dict[str, str]]:
    """The request for equilibrium_sensitivity: odds matrices, polynomial in theta.

    Constant evidence p becomes the odds floor p/(1 - p). Evidence varying with theta is not a
    polynomial in odds, so it enters through an auxiliary agent holding odds 1 and an edge
    y -> p y / (1 - p), which is a polynomial Mobius map with value p/(1 - p) at y = 1."""
    vertices = list(trust.agents)
    floors: dict[str, Any] = {}
    edges: list[dict[str, Any]] = []
    renames: dict[str, str] = {}
    for name, p in zip(trust.agents, trust.evidence):
        if not p:
            continue
        if es.poly_eval(p, trust.theta0) == 1:
            raise ArithmeticError(f"{name} has direct certainty at theta0")
        if len(p) == 1:
            floors[name] = str(p[0] / (1 - p[0]))
            continue
        aux = f"evidence:{name}"
        vertices.append(aux)
        floors[aux] = 1
        edges.append({"id": aux, "source": aux, "target": name,
                      "map": [[str(x) for x in poly] for poly in
                              (p, [], [], sub([Fraction(1)], p))]})
        renames[aux] = "evidence"
    for e in trust.endorsements:
        edges.append({"id": e.name, "source": trust.agents[e.source],
                      "target": trust.agents[e.target],
                      "map": [[str(x) for x in poly] for poly in e.odds_matrix()]})
    return ({"vertices": vertices, "floors": floors, "edges": edges,
             "theta0": str(trust.theta0)}, renames)


def sensitivity(trust: TrustNetwork, order: int = 3, *, chart: bool = True) -> TrustSensitivity:
    """One-sided germs of every belief at theta0 under (Y), in probability coordinates.

    chart=False (the odds germs reported as probability germs) is a deliberately wrong variant,
    kept for the checker's mutation test."""
    try:
        request, renames = parametric_network(trust)
    except ArithmeticError as error:
        return TrustSensitivity("no finite equilibrium", str(error))
    network = es.ParametricNetwork.from_json(request)
    try:
        result = es.analyze(network, order)
    except ValueError as error:
        return TrustSensitivity("invalid", str(error))
    if result.status != "finite":
        reason = result.reason
        if result.status == "hypothesis fails":
            reason += ("; some closed walk of endorsements has no fallible relay, so a belief "
                       "can sustain itself from zero")
        return TrustSensitivity(result.status, reason, result)
    assert result.right and result.left
    n = len(trust.agents)
    series = [[Fraction(c) for c in poly] + [Fraction(0)] * order for poly in PHI]

    def to_probability(jet: list[es.Num]) -> list[es.Num]:
        return es.transport(series, jet) if chart else list(jet)

    names = {i: renames.get(e.name, e.name) for i, e in enumerate(network.edges)}
    return TrustSensitivity("finite", "", result, n, names,
                            [to_probability(result.right.coefficients[v]) for v in range(n)],
                            [to_probability(result.left.coefficients[v]) for v in range(n)])


# ------------------------------------------------------------------------------------ output

def show(value: mcn.Surd) -> dict[str, str]:
    return {"exact": str(value), "approx": value.decimal()}


def beliefs(trust: TrustNetwork, values: Sequence[mcn.Number]) -> dict[str, dict[str, str]]:
    return {name: show(p) for name, p in zip(trust.agents, probabilities(values))}


def verdict_report(analysis: TrustAnalysis, verdict: Verdict) -> dict[str, Any]:
    network, agents = analysis.network, analysis.trust.agents
    out: dict[str, Any] = {"class": verdict.status}
    finite = verdict.finite
    if finite.cycle is not None:
        out["growth_closed_walk" if finite.status == "unstable" else "neutral_closed_walk"] = {
            "endorsements": [network.edges[i].name for i in finite.cycle],
            "multiplier": str(finite.product)}
    c = verdict.certainty
    if c.direct or c.amplifying or c.neutral or c.unsupported:
        out["certainty"] = {
            "class": c.status,
            "direct": [agents[v] for v in c.direct],
            "amplifying_closed_walks": [{"endorsements": [network.edges[i].name for i in cycle],
                                  "gain": str(gain)} for cycle, gain in c.amplifying],
            "neutral_closed_walks": [{"endorsements": [network.edges[i].name for i in cycle],
                               "gain": str(gain)} for cycle, gain in c.neutral],
            "unsupported": [agents[v] for v in c.unsupported],
            "weakly_supported": [agents[v] for v in c.weakly_supported]}
    return out


def state_report(analysis: TrustAnalysis, state: State) -> dict[str, Any]:
    agents = analysis.trust.agents
    return {"generators": state.generators,
            "beliefs": beliefs(analysis.trust, state.values),
            "certain": [agents[v] for v, x in enumerate(state.values) if x is INF],
            "disbelieving": [agents[v] for v, x in enumerate(state.values)
                             if x is not INF and mcn.is_zero(x)],
            **verdict_report(analysis, state.verdict)}


def endorsement_report(trust: TrustNetwork, network: mfl.Network) -> list[dict[str, Any]]:
    out = []
    for e, edge in zip(trust.endorsements, network.edges):
        m = edge.mapping
        p = [es.poly_eval(x, trust.theta0) for x in e.probability_matrix()]
        entry: dict[str, Any] = {
            "id": e.name, "kind": e.kind, "class": edge_class(m),
            "probability_map": [str(x) for x in p],
            "odds_map": [str(x) for x in (m.a, m.b, m.c, m.d)],
            "belief_from_disbelief": str(p[1] / p[3]),
            "belief_from_certainty": str((p[0] + p[1]) / (p[2] + p[3]))}
        if m.b == 0 < m.a:
            entry["derivative_at_0"] = str(m.a / m.d)
        if m.c == 0 < m.a:
            entry["derivative_at_1"] = str(m.d / m.a)
        out.append(entry)
    return out


def sensitivity_report(trust: TrustNetwork, result: TrustSensitivity) -> dict[str, Any]:
    out: dict[str, Any] = {"theta0": str(trust.theta0), "status": result.status}
    if result.status != "finite":
        out["reason"] = result.reason
        return out
    inner = result.result
    assert inner is not None and inner.right and inner.left and inner.tight
    order = inner.order

    def option(o: es.Option) -> str:
        return {"zero": "disbelief", "floor": "evidence"}.get(o.kind) or result.names[o.edge]

    agents = {}
    for v, name in enumerate(trust.agents):
        right, left = result.right[v], result.left[v]
        agree = 0
        while agree < order and right[agree + 1] == left[agree + 1]:
            agree += 1
        agents[name] = {
            "right": [{"exact": str(c), "approx": c.decimal()} for c in right],
            "left": [{"exact": str(c), "approx": c.decimal()} for c in left],
            "differentiable": order >= 1 and right[1] == left[1],
            "sides_agree_through_order": agree,
            "tight": [option(o) for o in inner.tight[v]],
            "attaining_right": [option(o) for o in inner.right.attaining[v]],
            "attaining_left": [option(o) for o in inner.left.attaining[v]],
            "odds_right": [str(c) for c in inner.right.coefficients[v]],
            "odds_left": [str(c) for c in inner.left.coefficients[v]],
        }
    out["order"] = order
    out["agents"] = agents
    return out


def report(analysis: TrustAnalysis, sens: TrustSensitivity | None = None) -> dict[str, Any]:
    trust, structure = analysis.trust, analysis.structure
    gens = structure.generators
    agents = trust.agents
    out: dict[str, Any] = {
        "endorsements": endorsement_report(trust, analysis.network),
        "least_state": beliefs(trust, structure.least.values),
        "status": "finite" if structure.finite else "continuum",
        "generators": [{
            "id": i,
            "kinds": [{"kind": "certainty" if k == "top" else "activation",
                       "agents": [agents[v] for v in comp]}
                      for k, comp in zip(g.kinds, g.components)],
            "seed": {"agent": agents[g.base], "belief": show(probabilities([g.seed])[0])},
            "beliefs": beliefs(trust, g.values),
            "lies_above": structure.below[i],
        } for i, g in enumerate(gens)],
        "rays": [{"agents": [agents[v] for v in ray.vertices],
                  "closed_walk": [analysis.network.edges[i].name for i in ray.cycle],
                  "parameter": agents[ray.base],
                  "from": show(probabilities([ray.start])[0])} for ray in structure.rays],
        ("states_count" if structure.finite else "joins_of_generators_count"): analysis.count,
        ("states" if structure.finite else "joins_of_generators"):
            [state_report(analysis, s) for s in analysis.states],
        "solves": structure.solves,
    }
    if analysis.greatest_finite is None:
        out["greatest_finite_state"] = None
    else:
        entry = state_report(analysis, analysis.greatest_finite)
        if analysis.zero_set is not None:
            entry["zero_set_test"] = analysis.zero_set.status
        out["greatest_finite_state"] = entry
    out["activated_state"] = state_report(analysis, analysis.activated)
    out["stable_state"] = (None if analysis.stable is None else
                           beliefs(trust, analysis.stable.values))
    if not analysis.selection_claimed:
        out["note"] = "a live ray gives a continuum of states; no selection is claimed"
    if sens is not None:
        out["sensitivity"] = sensitivity_report(trust, sens)
    return out


# ------------------------------------------------------------------------------------- demos

DEMOS: dict[str, dict[str, Any]] = {
    "echo chambers": {
        "agents": ["alice", "bob", "carol", "dave", "erin", "frank"],
        "evidence": {"frank": "1/5"},
        "endorsements": [
            {"from": "alice", "to": "bob", "bayes": 3},
            {"from": "bob", "to": "alice", "discount": "9/10"},
            {"from": "carol", "to": "dave", "bayes": 2},
            {"from": "dave", "to": "carol", "bayes": "3/4"},
            {"from": "frank", "to": "frank", "bayes": "1/2"},
            {"from": "bob", "to": "erin", "flip": "1/10"},
            {"from": "carol", "to": "erin", "discount": "4/5"},
            {"from": "frank", "to": "erin", "bayes": 2},
        ],
    },
    "analysts": {
        "agents": ["scout", "analyst", "archive", "desk"],
        "evidence": {"desk": "1/10"},
        "endorsements": [
            {"from": "scout", "to": "analyst", "bayes": 3},
            {"from": "analyst", "to": "scout", "discount": "9/10"},
            {"from": "analyst", "to": "archive", "flip": "1/10"},
            {"from": "archive", "to": "archive", "bayes": "1/2"},
            {"from": "desk", "to": "desk", "bayes": "1/2"},
            {"from": "desk", "to": "archive", "bayes": 2},
        ],
    },
    "introducers": {
        "agents": ["owner", "intro1", "intro2", "verifier"],
        "evidence": {"owner": "3/5"},
        "theta0": 0,
        "order": 3,
        "endorsements": [
            {"from": "owner", "to": "intro1", "flip": ["1/10", 1]},
            {"from": "owner", "to": "intro2", "flip": "1/10"},
            {"from": "intro1", "to": "intro2", "flip": "1/5"},
            {"from": "intro2", "to": "intro1", "flip": "1/5"},
            {"from": "intro1", "to": "owner", "bayes": "3/2"},
            {"from": "intro1", "to": "verifier", "bayes": "3/2"},
            {"from": "intro2", "to": "verifier", "bayes": "3/2"},
        ],
    },
    "reciprocal": {
        "agents": ["left", "right", "reader"],
        "evidence": {"left": "1/3"},
        "endorsements": [
            {"from": "left", "to": "right", "bayes": 2},
            {"from": "right", "to": "left", "bayes": "1/2"},
            {"from": "right", "to": "reader", "flip": "1/4"},
        ],
    },
}


def run(request: Mapping[str, Any], limit: int, order: int | None) -> dict[str, Any]:
    trust = TrustNetwork.from_json(request)
    sens = None
    if trust.parametric or "order" in request or "theta0" in request or order is not None:
        sens = sensitivity(trust, order if order is not None else int(request.get("order", 3)))
    return report(analyze(trust, limit), sens)


def main() -> None:
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    arguments = sys.argv[1:]
    limit, order = 64, None
    for flag in ("--limit", "--order"):
        if flag in arguments:
            position = arguments.index(flag)
            value = int(arguments[position + 1])
            del arguments[position:position + 2]
            limit, order = (value, order) if flag == "--limit" else (limit, value)
    if len(arguments) > 1 or arguments == ["--help"]:
        print("usage: python3 trust_states.py [network.json | -] [--limit N] [--order K]")
        return
    if not arguments:
        for name, request in DEMOS.items():
            print(f"# {name}")
            print(json.dumps(run(request, limit, order)))
        return
    request = (json.load(sys.stdin) if arguments[0] == "-" else
               json.loads(Path(arguments[0]).read_text()))
    print(json.dumps(run(request, limit, order), indent=2))


if __name__ == "__main__":
    main()
