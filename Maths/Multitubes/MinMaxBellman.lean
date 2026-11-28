/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.HolonomyGeneration
public import Maths.Multitubes.ConcaveBellman
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Min-max Bellman operators

Split the vertices of a transport into maximizing and minimizing vertices.  At a maximizing
vertex the min-max Bellman operator `Maths.Transport.minMaxBellman` is the Bellman operator,
the join of lower data with the incoming join; at a minimizing vertex it is the meet of upper
data with the incoming meet.  This is a deterministic min-max function in the sense of
Gunawardena and Olsder, without additive homogeneity.

An *option* at a minimizing vertex is either its upper data or one of its incoming edges, and a
strategy of the minimizer (`Maths.Transport.MinStrategy`) picks one option at every vertex.
Fixing a strategy turns the operator into an ordinary Bellman operator: that of the edge
subgraph keeping every edge into a maximizing vertex and the chosen edge into each minimizing
vertex, with the upper data as lower data where the upper data is chosen
(`Maths.Transport.strategyBellman`).  Pointwise the min-max operator lies below every strategy
operator, and on chains with finitely many edges a strategy tight at a family attains the
minimum there.  This reduction lets the results on Bellman operators apply verbatim.

**Generation relative to the minimizer.**  A fixed point `y` of the min-max operator is a fixed
point of the Bellman operator of every strategy tight at `y`, hence by holonomy generation the
least lax majorant, for that strategy operator, of its lower data joined with the values of `y`
at the bases of tight closed walks.  These closed walks are closed walks of the original graph,
so their holonomies fix the values of `y` at their bases.  Through the min-max operator itself
no such statement holds: a minimizing vertex with upper data `1` and a loop fixing `0` and
sending `1` to `2` has the fixed point `1`, but no tight closed walk, and the least fixed point `0`.

**Comparison.**  A post-fixed point of the min-max operator lies below a pre-fixed point as soon
as, for every nonempty closed walk, the holonomy cannot carry a post-fixed value of the first
above a pre-fixed value of the second at its base.  The proof fixes a strategy tight at the
pre-fixed point and applies the comparison of a post-fixed point with a pre-fixed point of the
resulting Bellman operator (`Maths.Transport.le_of_le_bellman_of_bellman_le_of_holonomy`).
Unlike the comparison of a fixed point with a pre-fixed point, this uses post-fixed values of the
holonomies, not fixed ones.

**Concave networks.**  For transports with fibers `[0, ∞]` that are concave on finite values,
suppose the real holonomy `h` of every nonempty closed walk has `0 < h 0`, or `h p < p` for every
`p > 0`.  Then every finite post-fixed point of the min-max operator lies below every pre-fixed
point, so the min-max operator has at most one finite fixed point, which is then its least fixed
point.  The weaker hypothesis that suffices for max-only networks, `0 < h 0` or no positive fixed
point, does not suffice here: a minimizing vertex with upper data `1` and the doubling loop has
the two finite fixed points `0` and `1`.

**Joins of lower data.**  On chains, the least fixed point of the Bellman operator preserves
binary joins of lower data (`Maths.Transport.lfp_bellmanOrderHom_sup`): raising the lower data in
two ways and joining the two least fixed points gives the least fixed point of the joined lower
data.  The least fixed point of a min-max Bellman operator does not.  At a minimizing vertex `v`
with upper data `∞` and two incoming edges carrying the identity from maximizing vertices `0` and
`1`, the least fixed point is `min (lower 0) (lower 1)` at `v`.  Lower data `1` at `0` alone, or
at `1` alone, gives the value `0` at `v`, while lower data `1` at both gives `1`.

## Main definitions

* `Maths.Transport.minMaxBellman`: the min-max Bellman operator, with lower data at maximizing
  vertices and upper data at minimizing vertices.
* `Maths.Transport.MinStrategy`: a strategy of the minimizer, an option at every vertex.
* `Maths.Transport.minOptionValue`: the value of an option at a minimizing vertex.
* `Maths.Transport.strategyEdges` and `Maths.Transport.strategyLower`: the edges and the lower
  data of the Bellman operator a strategy induces.
* `Maths.Transport.strategyBellman`: the Bellman operator induced by a strategy.
* `Maths.Transport.IsTightStrategy`: a strategy whose options attain the min-max operator at a
  family.

## Main results

* `Maths.Transport.strategyBellman_of_isMax` and `Maths.Transport.strategyBellman_of_not_isMax`:
  a strategy operator agrees with the Bellman operator at maximizing vertices and is the value
  of the chosen option at minimizing vertices.
* `Maths.Transport.minMaxBellman_le_strategyBellman`: the min-max operator lies below every
  strategy operator.
* `Maths.Transport.exists_isTightStrategy` and
  `Maths.Transport.strategyBellman_eq_of_isTightStrategy`: on chains with finitely many edges,
  every family admits a tight strategy, whose operator agrees with the min-max operator there.
* `Maths.Transport.leastLaxMajorant_strategyLower_sup_tightCycleSeed` and
  `Maths.Transport.exists_leastLaxMajorant_strategyLower_sup_tightCycleSeed`: **generation
  relative to the minimizer**.
* `Maths.Transport.IsTightCycleVertex.of_restrictEdges`: tight closed walks of an edge subgraph
  are tight closed walks of the graph.
* `Maths.Transport.le_of_le_minMaxBellman_of_minMaxBellman_le`: a post-fixed point of the
  min-max operator lies below a pre-fixed point under a holonomy comparison of post-fixed with
  pre-fixed values.
* `Maths.Transport.IsConcaveOnFinite.le_of_le_minMaxBellman_of_minMaxBellman_le`,
  `Maths.Transport.IsConcaveOnFinite.eq_of_minMaxBellman_eq`, and
  `Maths.Transport.IsConcaveOnFinite.eq_lfp_of_minMaxBellman_eq`: **uniqueness** of finite
  fixed points of concave min-max networks.
* `Maths.Transport.IsConcaveOnFinite.le_of_le_minMaxBellman_of_minMaxBellman_le_of_pos` and
  `Maths.Transport.IsConcaveOnFinite.eq_of_minMaxBellman_eq_of_pos`: the comparison with
  positive pre-fixed points when no real holonomy is the identity on an interval `[0, p]`.
* `Maths.Transport.exists_minMaxBellman_two_fixedPoints`: the hypothesis that suffices for
  max-only networks does not give uniqueness for min-max networks.
* `Maths.Transport.exists_lfp_minMaxBellmanOrderHom_sup_ne`: the least fixed point of a min-max
  Bellman operator does not preserve binary joins of lower data, already for a concave network
  with identity edge maps.

## Implementation notes

The vertex partition is a predicate `isMax : V → Prop`, decided classically.  A strategy is
recorded at every vertex, as an optional incoming edge, and its value at maximizing vertices is
ignored.  Encoding the strategy operator as the Bellman operator of an edge subgraph, rather than
as a new operator, makes holonomy generation and the comparison theorems available for it
without restatement.  The dual statements, for strategies of the maximizer and greatest
post-fixed points, follow by reversing the order (`Maths.Transport.orderDual`).

## Tags

min-max function, Bellman operator, strategy, tight strategy, fixed point, holonomy,
uniqueness of fixed points, concave map, deterministic game, policy iteration, least fixed point,
join, lower data
-/

@[expose] public section

noncomputable section

namespace Maths

universe uV uE uF

variable {V : Type uV} {E : Type uE}

namespace Transport

open Set ConcaveCrossing
open scoped ENNReal

variable {G : EdgeGraph V E} {Fiber : V → Type uF} {T : Transport G Fiber}

/-! ### Strategies of the minimizer -/

variable (G) in
/-- A strategy of the minimizer: at every vertex either no edge, standing for the upper data, or
one incoming edge.  Its values at maximizing vertices are ignored. -/
abbrev MinStrategy : Type (max uV uE) := ∀ vertex : V, Option (IncomingAt (G := G) vertex)

/-- The edges kept by a strategy of the minimizer: every edge into a maximizing vertex, and the
chosen edge into each minimizing vertex. -/
def strategyEdges (isMax : V → Prop) (strategy : MinStrategy G) : Set E :=
  {edge | isMax (G.target edge) ∨ strategy (G.target edge) = some ⟨edge, rfl⟩}

variable (T) in
/-- The value at a family of an option at a vertex: the upper data for `none`, and the value
transported along the edge for an incoming edge. -/
def minOptionValue (upper family : ∀ vertex, Fiber vertex) (vertex : V) :
    Option (IncomingAt (G := G) vertex) → Fiber vertex
  | none => upper vertex
  | some edge => fiberCast Fiber edge.property (T.edgeMap edge.1 (family (G.source edge.1)))

/-- Tight closed walks of an edge subgraph are tight closed walks of the graph. -/
theorem IsTightCycleVertex.of_restrictEdges {S : Set E} {family : ∀ vertex, Fiber vertex}
    {vertex : V} (hvertex : (T.restrictEdges S).IsTightCycleVertex family vertex) :
    T.IsTightCycleVertex family vertex := by
  obtain ⟨cycle, hpos, htight⟩ := hvertex
  refine ⟨cycle.ofRestrictEdges, by rwa [EdgeGraph.Walk.length_ofRestrictEdges], ?_⟩
  intro edge hedge
  rw [EdgeGraph.Walk.edges_ofRestrictEdges, List.mem_map] at hedge
  obtain ⟨edge, hmem, rfl⟩ := hedge
  exact htight edge hmem

section CompleteLattice

variable [∀ vertex : V, CompleteLattice (Fiber vertex)]

variable (T) in
open scoped Classical in
/-- The min-max Bellman operator: at a maximizing vertex the Bellman operator, the join of the
lower data with the incoming join, and at a minimizing vertex the meet of the upper data with
the incoming meet. -/
def minMaxBellman (isMax : V → Prop) (lower upper family : ∀ vertex, Fiber vertex) :
    ∀ vertex, Fiber vertex := fun vertex =>
  if isMax vertex then T.bellman lower family vertex else upper vertex ⊓ T.incomingInf family vertex

open scoped Classical in
/-- The lower data of the Bellman operator induced by a strategy: the lower data at maximizing
vertices, the upper data at minimizing vertices choosing it, and `⊥` at minimizing vertices
choosing an edge. -/
def strategyLower (isMax : V → Prop) (lower upper : ∀ vertex, Fiber vertex)
    (strategy : MinStrategy G) (vertex : V) : Fiber vertex :=
  if isMax vertex then lower vertex else (strategy vertex).elim (upper vertex) fun _ => ⊥

variable (T) in
/-- The Bellman operator induced by a strategy of the minimizer: the Bellman operator of the
edge subgraph `Maths.Transport.strategyEdges` with lower data `Maths.Transport.strategyLower`. -/
def strategyBellman (isMax : V → Prop) (lower upper : ∀ vertex, Fiber vertex)
    (strategy : MinStrategy G) : (∀ vertex, Fiber vertex) → ∀ vertex, Fiber vertex :=
  (T.restrictEdges (strategyEdges isMax strategy)).bellman
    (strategyLower isMax lower upper strategy)

variable (T) in
/-- A strategy of the minimizer is tight at a family when at every minimizing vertex its option
attains the meet of the upper data with the incoming meet. -/
def IsTightStrategy (isMax : V → Prop) (upper : ∀ vertex, Fiber vertex)
    (strategy : MinStrategy G) (family : ∀ vertex, Fiber vertex) : Prop :=
  ∀ vertex, ¬isMax vertex →
    T.minOptionValue upper family vertex (strategy vertex) =
      upper vertex ⊓ T.incomingInf family vertex

variable {isMax : V → Prop} {lower upper : ∀ vertex, Fiber vertex} {vertex : V}

/-- At a maximizing vertex the min-max operator is the Bellman operator. -/
theorem minMaxBellman_of_isMax (hvertex : isMax vertex) (family : ∀ vertex, Fiber vertex) :
    T.minMaxBellman isMax lower upper family vertex = T.bellman lower family vertex := by
  simp [minMaxBellman, hvertex]

/-- At a minimizing vertex the min-max operator is the meet of the upper data with the incoming
meet. -/
theorem minMaxBellman_of_not_isMax (hvertex : ¬isMax vertex) (family : ∀ vertex, Fiber vertex) :
    T.minMaxBellman isMax lower upper family vertex =
      upper vertex ⊓ T.incomingInf family vertex := by
  simp [minMaxBellman, hvertex]

/-- The min-max Bellman operator is monotone when the edge maps are. -/
theorem IsMonotone.monotone_minMaxBellman (hmono : T.IsMonotone) (isMax : V → Prop)
    (lower upper : ∀ vertex, Fiber vertex) : Monotone (T.minMaxBellman isMax lower upper) :=
  fun family other hle vertex => by
    by_cases hvertex : isMax vertex
    · rw [minMaxBellman_of_isMax hvertex, minMaxBellman_of_isMax hvertex]
      exact hmono.monotone_bellman lower hle vertex
    · rw [minMaxBellman_of_not_isMax hvertex, minMaxBellman_of_not_isMax hvertex]
      exact inf_le_inf_left _ (hmono.monotone_incomingInf hle vertex)

/-- The min-max Bellman operator bundled as an order homomorphism. -/
def minMaxBellmanOrderHom (hmono : T.IsMonotone) (isMax : V → Prop)
    (lower upper : ∀ vertex, Fiber vertex) :
    (∀ vertex, Fiber vertex) →o (∀ vertex, Fiber vertex) where
  toFun := T.minMaxBellman isMax lower upper
  monotone' := hmono.monotone_minMaxBellman isMax lower upper

/-- At a maximizing vertex the incoming join of the strategy subgraph is the incoming join. -/
theorem incomingSup_restrictEdges_strategyEdges_of_isMax (strategy : MinStrategy G)
    (hvertex : isMax vertex) (family : ∀ vertex, Fiber vertex) :
    (T.restrictEdges (strategyEdges isMax strategy)).incomingSup family vertex =
      T.incomingSup family vertex := by
  refine le_antisymm (iSup_le fun ⟨edge, hedge⟩ => ?_) (iSup_le fun ⟨edge, hedge⟩ => ?_)
  · subst hedge
    exact edgeMap_le_incomingSup (T := T) family edge.1
  · subst hedge
    exact edgeMap_le_incomingSup (T := T.restrictEdges _) family ⟨edge, Or.inl hvertex⟩

/-- At a maximizing vertex a strategy operator is the Bellman operator. -/
theorem strategyBellman_of_isMax (strategy : MinStrategy G) (hvertex : isMax vertex)
    (family : ∀ vertex, Fiber vertex) :
    T.strategyBellman isMax lower upper strategy family vertex = T.bellman lower family vertex := by
  change strategyLower isMax lower upper strategy vertex ⊔ _ = lower vertex ⊔ _
  rw [incomingSup_restrictEdges_strategyEdges_of_isMax strategy hvertex]
  simp [strategyLower, hvertex]

/-- At a minimizing vertex a strategy operator is the value of the chosen option. -/
theorem strategyBellman_of_not_isMax (strategy : MinStrategy G) (hvertex : ¬isMax vertex)
    (family : ∀ vertex, Fiber vertex) :
    T.strategyBellman isMax lower upper strategy family vertex =
      T.minOptionValue upper family vertex (strategy vertex) := by
  change strategyLower isMax lower upper strategy vertex ⊔ _ = _
  rcases hchoice : strategy vertex with _ | ⟨chosen, hchosen⟩
  · have hbot : (T.restrictEdges (strategyEdges isMax strategy)).incomingSup family vertex = ⊥ :=
      iSup_eq_bot.2 fun ⟨⟨edge, hmem⟩, hedge⟩ => by
        change G.target edge = vertex at hedge
        subst hedge
        rcases hmem with hmax | hsome
        · exact absurd hmax hvertex
        · rw [hchoice] at hsome
          exact absurd hsome (Option.some_ne_none _).symm
    simp [strategyLower, hvertex, hchoice, hbot, minOptionValue]
  · have hval : (T.restrictEdges (strategyEdges isMax strategy)).incomingSup family vertex =
        fiberCast Fiber hchosen (T.edgeMap chosen (family (G.source chosen))) := by
      refine le_antisymm (iSup_le fun ⟨⟨edge, hmem⟩, hedge⟩ => ?_)
        (le_iSup_of_le ⟨⟨chosen, Or.inr (by subst hchosen; exact hchoice)⟩, hchosen⟩ le_rfl)
      change G.target edge = vertex at hedge
      subst hedge
      rcases hmem with hmax | hsome
      · exact absurd hmax hvertex
      · rw [hchoice, Option.some_inj, Subtype.mk.injEq] at hsome
        subst hsome
        exact le_rfl
    simp [strategyLower, hvertex, hchoice, hval, minOptionValue]

/-- At a minimizing vertex the min-max operator lies below the value of every option. -/
theorem minMaxBellman_le_minOptionValue (hvertex : ¬isMax vertex)
    (family : ∀ vertex, Fiber vertex) (option : Option (IncomingAt (G := G) vertex)) :
    T.minMaxBellman isMax lower upper family vertex ≤
      T.minOptionValue upper family vertex option := by
  rw [minMaxBellman_of_not_isMax hvertex]
  rcases option with _ | ⟨edge, hedge⟩
  · exact inf_le_left
  · subst hedge
    exact inf_le_right.trans (incomingInf_le_edgeMap family edge)

/-- **The min-max operator lies below every strategy operator.** -/
theorem minMaxBellman_le_strategyBellman (strategy : MinStrategy G)
    (family : ∀ vertex, Fiber vertex) :
    T.minMaxBellman isMax lower upper family ≤
      T.strategyBellman isMax lower upper strategy family := fun vertex => by
  by_cases hvertex : isMax vertex
  · rw [minMaxBellman_of_isMax hvertex, strategyBellman_of_isMax strategy hvertex]
  · rw [strategyBellman_of_not_isMax strategy hvertex]
    exact minMaxBellman_le_minOptionValue hvertex family _

/-- The operator of a strategy tight at a family agrees with the min-max operator there. -/
theorem strategyBellman_eq_of_isTightStrategy {strategy : MinStrategy G}
    {family : ∀ vertex, Fiber vertex} (hstrategy : T.IsTightStrategy isMax upper strategy family) :
    T.strategyBellman isMax lower upper strategy family =
      T.minMaxBellman isMax lower upper family := funext fun vertex => by
  by_cases hvertex : isMax vertex
  · rw [minMaxBellman_of_isMax hvertex, strategyBellman_of_isMax strategy hvertex]
  · rw [minMaxBellman_of_not_isMax hvertex, strategyBellman_of_not_isMax strategy hvertex]
    exact hstrategy vertex hvertex

end CompleteLattice

section CompleteLinearOrder

variable [∀ vertex : V, CompleteLinearOrder (Fiber vertex)]

variable {isMax : V → Prop} {lower upper : ∀ vertex, Fiber vertex}

/-- On chains with finitely many edges, the meet of the upper data with the incoming meet is
attained by an option. -/
theorem exists_minOptionValue_eq [Finite E] (upper family : ∀ vertex, Fiber vertex)
    (vertex : V) :
    ∃ option, T.minOptionValue upper family vertex option =
      upper vertex ⊓ T.incomingInf family vertex := by
  cases isEmpty_or_nonempty (IncomingAt (G := G) vertex) with
  | inl hempty =>
      have htop : T.incomingInf family vertex = ⊤ := iInf_of_empty _
      exact ⟨none, by simp [minOptionValue, htop]⟩
  | inr hne =>
      obtain ⟨edge, hedge⟩ := exists_eq_ciInf_of_finite
        (f := fun edge : IncomingAt (G := G) vertex =>
          fiberCast Fiber edge.property (T.edgeMap edge.1 (family (G.source edge.1))))
      rcases le_total (upper vertex) (T.incomingInf family vertex) with hle | hle
      · exact ⟨none, (inf_eq_left.2 hle).symm⟩
      · exact ⟨some edge, hedge.trans (inf_eq_right.2 hle).symm⟩

variable (T) in
/-- On chains with finitely many edges, every family admits a strategy of the minimizer tight at
it. -/
theorem exists_isTightStrategy [Finite E] (isMax : V → Prop)
    (upper family : ∀ vertex, Fiber vertex) :
    ∃ strategy : MinStrategy G, T.IsTightStrategy isMax upper strategy family := by
  choose strategy hstrategy using T.exists_minOptionValue_eq upper family
  exact ⟨strategy, fun vertex _ => hstrategy vertex⟩

/-- **Generation relative to the minimizer.**  On chains, with monotone edge maps and finitely
many edges, let `family` be a fixed point of the min-max Bellman operator and `strategy` a
strategy of the minimizer tight at it.  Then `family` is the least lax majorant, for the
strategy subgraph, of the strategy lower data joined with the tight-closed-walk seed of
`family` in that subgraph.  The seed vertices are bases of tight closed walks of the graph
(`Maths.Transport.IsTightCycleVertex.of_restrictEdges`), whose holonomies fix the values of
`family` there. -/
theorem leastLaxMajorant_strategyLower_sup_tightCycleSeed [Finite E] (hmono : T.IsMonotone)
    {family : ∀ vertex, Fiber vertex} (hfamily : T.minMaxBellman isMax lower upper family = family)
    {strategy : MinStrategy G} (hstrategy : T.IsTightStrategy isMax upper strategy family) :
    (T.restrictEdges (strategyEdges isMax strategy)).leastLaxMajorant
        (strategyLower isMax lower upper strategy ⊔
          (T.restrictEdges (strategyEdges isMax strategy)).tightCycleSeed family) = family :=
  leastLaxMajorant_sup_tightCycleSeed (fun edge => hmono edge.1)
    ((strategyBellman_eq_of_isTightStrategy (lower := lower) hstrategy).trans hfamily)

/-- **Generation relative to the minimizer**, existence form: every fixed point of the min-max
Bellman operator is generated, as in
`Maths.Transport.leastLaxMajorant_strategyLower_sup_tightCycleSeed`, relative to some strategy
of the minimizer tight at it, of which it is a fixed point of the strategy operator. -/
theorem exists_leastLaxMajorant_strategyLower_sup_tightCycleSeed [Finite E]
    (hmono : T.IsMonotone) {family : ∀ vertex, Fiber vertex}
    (hfamily : T.minMaxBellman isMax lower upper family = family) :
    ∃ strategy : MinStrategy G, T.IsTightStrategy isMax upper strategy family ∧
      T.strategyBellman isMax lower upper strategy family = family ∧
      (T.restrictEdges (strategyEdges isMax strategy)).leastLaxMajorant
        (strategyLower isMax lower upper strategy ⊔
          (T.restrictEdges (strategyEdges isMax strategy)).tightCycleSeed family) = family :=
  let ⟨strategy, hstrategy⟩ := T.exists_isTightStrategy isMax upper family
  ⟨strategy, hstrategy, (strategyBellman_eq_of_isTightStrategy hstrategy).trans hfamily,
    leastLaxMajorant_strategyLower_sup_tightCycleSeed hmono hfamily hstrategy⟩

/-- **Comparison for min-max operators.**  On chains, with monotone edge maps and finitely many
edges, let `family` be a post-fixed point and `other` a pre-fixed point of the min-max Bellman
operator.  Suppose that for every nonempty closed walk whose holonomy has the value of `family`
at its base as a post-fixed point and the value of `other` there as a pre-fixed point, the first
value lies below the second.  Then `family ≤ other`. -/
theorem le_of_le_minMaxBellman_of_minMaxBellman_le [Finite E] (hmono : T.IsMonotone)
    {family other : ∀ vertex, Fiber vertex}
    (hfamily : family ≤ T.minMaxBellman isMax lower upper family)
    (hother : T.minMaxBellman isMax lower upper other ≤ other)
    (hholonomy : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      family base ≤ T.holonomy cycle (family base) →
        T.holonomy cycle (other base) ≤ other base → family base ≤ other base) :
    family ≤ other := by
  obtain ⟨strategy, hstrategy⟩ := T.exists_isTightStrategy isMax upper other
  refine le_of_le_bellman_of_bellman_le_of_holonomy
    (T := T.restrictEdges (strategyEdges isMax strategy))
    (lower := strategyLower isMax lower upper strategy) (fun edge => hmono edge.1)
    (hfamily.trans (minMaxBellman_le_strategyBellman strategy family))
    ((strategyBellman_eq_of_isTightStrategy hstrategy).trans_le hother)
    fun base cycle hpos hup hdown => ?_
  rw [holonomy, walkMap_restrictEdges] at hup hdown
  exact hholonomy base cycle.ofRestrictEdges (by rwa [EdgeGraph.Walk.length_ofRestrictEdges])
    hup hdown

end CompleteLinearOrder

/-! ### Concave min-max networks -/

namespace IsConcaveOnFinite

variable {T : Transport G fun _ : V => ℝ≥0∞} {R : Transport G fun _ : V => ℝ}
variable {isMax : V → Prop} {lower upper : ∀ _ : V, ℝ≥0∞}

/-- **Comparison through real holonomies.**  Let `y` be a finite post-fixed point and `z` a
pre-fixed point of the min-max Bellman operator.  Suppose that for every nonempty closed walk,
every nonnegative post-fixed point `p` of its real holonomy lies below every nonnegative
pre-fixed point `q` that is the value of `z` at its base.  Then `y ≤ z`. -/
theorem le_of_le_minMaxBellman_of_minMaxBellman_le_of_real [Finite E] (hmono : T.IsMonotone)
    (hT : IsConcaveOnFinite T R) {y z : ∀ _ : V, ℝ≥0∞}
    (hy : y ≤ T.minMaxBellman isMax lower upper y) (hyfin : ∀ vertex, y vertex ≠ ∞)
    (hz : T.minMaxBellman isMax lower upper z ≤ z)
    (hreal : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length → ∀ p q : ℝ,
      0 ≤ p → 0 ≤ q → p ≤ R.holonomy cycle p → R.holonomy cycle q ≤ q →
        ENNReal.ofReal q = z base → p ≤ q) :
    y ≤ z := by
  refine le_of_le_minMaxBellman_of_minMaxBellman_le hmono hy hz
    fun base cycle hpos hup hdown => ?_
  rcases eq_or_ne (z base) ∞ with hztop | hztop
  · rw [hztop]
    exact le_top
  have hyb := ENNReal.ofReal_toReal (hyfin base)
  have hzb := ENNReal.ofReal_toReal hztop
  have hp : 0 ≤ (y base).toReal := ENNReal.toReal_nonneg
  have hq : 0 ≤ (z base).toReal := ENNReal.toReal_nonneg
  have hcycle := hT.isConcaveMonotoneSelfMap_walkMap cycle
  rw [← hyb, holonomy, hT.walkMap_ofReal cycle hp] at hup
  rw [← hzb, holonomy, hT.walkMap_ofReal cycle hq] at hdown
  have hup' : (y base).toReal ≤ R.holonomy cycle (y base).toReal :=
    (ENNReal.ofReal_le_ofReal_iff (hcycle.mapsTo hp)).1 hup
  have hdown' : R.holonomy cycle (z base).toReal ≤ (z base).toReal :=
    (ENNReal.ofReal_le_ofReal_iff hq).1 hdown
  rw [← hyb, ← hzb]
  exact ENNReal.ofReal_le_ofReal (hreal base cycle hpos _ _ hp hq hup' hdown' hzb)

/-- **Comparison for concave min-max networks.**  If the real holonomy `h` of every nonempty
closed walk has `0 < h 0`, or `h p < p` for every `p > 0`, then every finite post-fixed point of
the min-max Bellman operator lies below every pre-fixed point. -/
theorem le_of_le_minMaxBellman_of_minMaxBellman_le [Finite E] (hmono : T.IsMonotone)
    (hT : IsConcaveOnFinite T R)
    (hcycle : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      0 < R.holonomy cycle 0 ∨ ∀ p : ℝ, 0 < p → R.holonomy cycle p < p)
    {y z : ∀ _ : V, ℝ≥0∞} (hy : y ≤ T.minMaxBellman isMax lower upper y)
    (hyfin : ∀ vertex, y vertex ≠ ∞) (hz : T.minMaxBellman isMax lower upper z ≤ z) :
    y ≤ z := by
  refine hT.le_of_le_minMaxBellman_of_minMaxBellman_le_of_real hmono hy hyfin hz
    fun base cycle hpos p q hp hq hup hdown _ => ?_
  rcases hcycle base cycle hpos with h0 | hbelow
  · exact le_of_le_apply_of_apply_le (hT.isConcaveMonotoneSelfMap_walkMap cycle).concaveOn h0
      hup hq hdown
  · rcases hp.eq_or_lt with rfl | hp
    · exact hq
    · exact absurd hup (hbelow p hp).not_ge

/-- **Uniqueness of finite fixed points of concave min-max networks.**  Under the hypothesis of
`Maths.Transport.IsConcaveOnFinite.le_of_le_minMaxBellman_of_minMaxBellman_le`, two finite fixed
points of the min-max Bellman operator coincide. -/
theorem eq_of_minMaxBellman_eq [Finite E] (hmono : T.IsMonotone) (hT : IsConcaveOnFinite T R)
    (hcycle : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      0 < R.holonomy cycle 0 ∨ ∀ p : ℝ, 0 < p → R.holonomy cycle p < p)
    {y w : ∀ _ : V, ℝ≥0∞} (hy : T.minMaxBellman isMax lower upper y = y)
    (hyfin : ∀ vertex, y vertex ≠ ∞) (hw : T.minMaxBellman isMax lower upper w = w)
    (hwfin : ∀ vertex, w vertex ≠ ∞) : y = w :=
  le_antisymm (hT.le_of_le_minMaxBellman_of_minMaxBellman_le hmono hcycle hy.ge hyfin hw.le)
    (hT.le_of_le_minMaxBellman_of_minMaxBellman_le hmono hcycle hw.ge hwfin hy.le)

/-- Under the hypothesis of
`Maths.Transport.IsConcaveOnFinite.le_of_le_minMaxBellman_of_minMaxBellman_le`, a finite fixed
point of the min-max Bellman operator is its least fixed point. -/
theorem eq_lfp_of_minMaxBellman_eq [Finite E] (hmono : T.IsMonotone)
    (hT : IsConcaveOnFinite T R)
    (hcycle : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      0 < R.holonomy cycle 0 ∨ ∀ p : ℝ, 0 < p → R.holonomy cycle p < p)
    {y : ∀ _ : V, ℝ≥0∞} (hy : T.minMaxBellman isMax lower upper y = y)
    (hyfin : ∀ vertex, y vertex ≠ ∞) :
    y = OrderHom.lfp (minMaxBellmanOrderHom hmono isMax lower upper) :=
  le_antisymm (hT.le_of_le_minMaxBellman_of_minMaxBellman_le hmono hcycle hy.ge hyfin
      (minMaxBellmanOrderHom hmono isMax lower upper).map_lfp.le)
    (OrderHom.lfp_le _ hy.le)

/-- **Comparison with positive pre-fixed points.**  If no real holonomy of a nonempty closed
walk is the identity on an interval `[0, p]` with `0 < p`, then every finite post-fixed point of
the min-max Bellman operator lies below every pre-fixed point that is positive at every
vertex. -/
theorem le_of_le_minMaxBellman_of_minMaxBellman_le_of_pos [Finite E] (hmono : T.IsMonotone)
    (hT : IsConcaveOnFinite T R)
    (hcycle : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      ∀ p : ℝ, 0 < p → ¬EqOn (R.holonomy cycle) id (Icc 0 p))
    {y z : ∀ _ : V, ℝ≥0∞} (hy : y ≤ T.minMaxBellman isMax lower upper y)
    (hyfin : ∀ vertex, y vertex ≠ ∞) (hz : T.minMaxBellman isMax lower upper z ≤ z)
    (hzpos : ∀ vertex, z vertex ≠ 0) : y ≤ z := by
  refine hT.le_of_le_minMaxBellman_of_minMaxBellman_le_of_real hmono hy hyfin hz
    fun base cycle hpos p q hp _ hup hdown hzq => ?_
  have hq : 0 < q := not_le.1 fun hle => hzpos base (hzq ▸ ENNReal.ofReal_eq_zero.2 hle)
  rcases hp.eq_or_lt with rfl | hp
  · exact hq.le
  have hcycle' := hT.isConcaveMonotoneSelfMap_walkMap cycle
  exact le_of_le_apply_of_apply_le_of_not_eqOn hcycle'.concaveOn
    (hcycle'.mapsTo (mem_Ici.2 le_rfl)) hup hq hdown (hcycle base cycle hpos p hp)

/-- Under the hypothesis of
`Maths.Transport.IsConcaveOnFinite.le_of_le_minMaxBellman_of_minMaxBellman_le_of_pos`, two
finite fixed points of the min-max Bellman operator that are positive at every vertex
coincide. -/
theorem eq_of_minMaxBellman_eq_of_pos [Finite E] (hmono : T.IsMonotone)
    (hT : IsConcaveOnFinite T R)
    (hcycle : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      ∀ p : ℝ, 0 < p → ¬EqOn (R.holonomy cycle) id (Icc 0 p))
    {y w : ∀ _ : V, ℝ≥0∞} (hy : T.minMaxBellman isMax lower upper y = y)
    (hyfin : ∀ vertex, y vertex ≠ ∞) (hypos : ∀ vertex, y vertex ≠ 0)
    (hw : T.minMaxBellman isMax lower upper w = w) (hwfin : ∀ vertex, w vertex ≠ ∞)
    (hwpos : ∀ vertex, w vertex ≠ 0) : y = w :=
  le_antisymm
    (hT.le_of_le_minMaxBellman_of_minMaxBellman_le_of_pos hmono hcycle hy.ge hyfin hw.le hwpos)
    (hT.le_of_le_minMaxBellman_of_minMaxBellman_le_of_pos hmono hcycle hw.ge hwfin hy.le hypos)

end IsConcaveOnFinite

/-- **The max-only hypothesis does not suffice.**  There is a concave min-max network, one
minimizing vertex with upper data `1` and a loop whose edge map doubles, in which the real
holonomy `h` of every nonempty closed walk has `0 < h 0` or no positive fixed point, and the
min-max Bellman operator has the two finite fixed points `0` and `1`.  For max-only networks
that hypothesis gives uniqueness of finite fixed points
(`Maths.Transport.IsConcaveOnFinite.eq_of_bellman_eq`). -/
theorem exists_minMaxBellman_two_fixedPoints :
    ∃ (G : EdgeGraph Unit Unit) (T : Transport G fun _ => ℝ≥0∞)
      (R : Transport G fun _ => ℝ), T.IsMonotone ∧ IsConcaveOnFinite T R ∧
      (∀ (base : Unit) (cycle : G.Walk base base), 0 < cycle.length →
        0 < R.holonomy cycle 0 ∨ ∀ p : ℝ, 0 < p → R.holonomy cycle p ≠ p) ∧
      ∃ upper : Unit → ℝ≥0∞, T.minMaxBellman (fun _ => False) ⊥ upper 0 = 0 ∧
        T.minMaxBellman (fun _ => False) ⊥ upper 1 = 1 := by
  let G : EdgeGraph Unit Unit := ⟨fun _ => (), fun _ => ()⟩
  let T : Transport G fun _ => ℝ≥0∞ := ⟨fun _ x => 2 * x⟩
  let R : Transport G fun _ => ℝ := ⟨fun _ x => 2 * x⟩
  have hwalk : ∀ {start finish : Unit} (walk : G.Walk start finish) (x : ℝ),
      R.walkMap walk x = 2 ^ walk.length * x := by
    intro start finish walk x
    induction walk with
    | nil => simp
    | concat edge walk ih =>
        rw [walkMap_concat, ih, EdgeGraph.Walk.length_concat, pow_succ]
        change 2 * (2 ^ walk.length * x) = _
        ring
  have hinf : ∀ family : Unit → ℝ≥0∞, T.incomingInf family () = 2 * family () := fun family =>
    le_antisymm (incomingInf_le_edgeMap (T := T) family ())
      (le_iInf fun ⟨(), _⟩ => le_rfl)
  have hfix : ∀ family : Unit → ℝ≥0∞,
      T.minMaxBellman (fun _ => False) ⊥ 1 family = fun _ => 1 ⊓ 2 * family () :=
    fun family => funext fun vertex => by
      rw [minMaxBellman_of_not_isMax not_false, hinf]
      rfl
  refine ⟨G, T, R, fun _ _ _ hle => mul_le_mul' le_rfl hle, ⟨fun _ => ?_, fun _ x hx => ?_⟩,
    fun base cycle hpos => Or.inr fun p hp => ?_, 1, ?_, ?_⟩
  · refine ⟨?_, fun x _ y _ hxy => by
      change 2 * x ≤ 2 * y
      linarith, fun x hx => by
      change 0 ≤ 2 * x
      exact mul_nonneg zero_le_two hx⟩
    have hlin : ConcaveOn ℝ (Ici 0) fun x : ℝ => (2 : ℝ) • x :=
      (concaveOn_id (convex_Ici 0)).smul zero_le_two
    simpa only [smul_eq_mul] using hlin
  · change 2 * ENNReal.ofReal x = ENNReal.ofReal (2 * x)
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  · rw [holonomy, hwalk]
    exact (lt_mul_of_one_lt_left hp (one_lt_pow₀ one_lt_two hpos.ne')).ne'
  · rw [hfix]
    funext vertex
    simp
  · rw [hfix]
    funext vertex
    change (1 : ℝ≥0∞) ⊓ 2 * 1 = 1
    rw [mul_one]
    exact inf_eq_left.2 one_le_two

/-- **Min-max least fixed points do not preserve joins of lower data.**  There is a concave
min-max network, a minimizing vertex `2` with upper data `∞` and identity edges from the
maximizing vertices `0` and `1`, whose least fixed point vanishes at `2` for the lower data
`(1, 0, 0)` and for the lower data `(0, 1, 0)`, and equals `1` at `2` for their join
`(1, 1, 0)`. -/
theorem exists_lfp_minMaxBellmanOrderHom_sup_ne :
    ∃ (G : EdgeGraph (Fin 3) (Fin 2)) (T : Transport G fun _ => ℝ≥0∞) (hmono : T.IsMonotone)
      (R : Transport G fun _ => ℝ), IsConcaveOnFinite T R ∧
      ∃ (isMax : Fin 3 → Prop) (lower other upper : Fin 3 → ℝ≥0∞),
        OrderHom.lfp (T.minMaxBellmanOrderHom hmono isMax lower upper) 2 = 0 ∧
        OrderHom.lfp (T.minMaxBellmanOrderHom hmono isMax other upper) 2 = 0 ∧
        OrderHom.lfp (T.minMaxBellmanOrderHom hmono isMax (lower ⊔ other) upper) 2 = 1 := by
  let G : EdgeGraph (Fin 3) (Fin 2) := ⟨fun edge => edge.castSucc, fun _ => 2⟩
  let T : Transport G fun _ => ℝ≥0∞ := ⟨fun _ x => x⟩
  let R : Transport G fun _ => ℝ := ⟨fun _ x => x⟩
  have hmono : T.IsMonotone := fun _ => monotone_id
  let isMax : Fin 3 → Prop := fun vertex => vertex ≠ 2
  let upper : Fin 3 → ℝ≥0∞ := fun _ => ⊤
  -- At the maximizing vertices there are no incoming edges.
  have hsup : ∀ (family : Fin 3 → ℝ≥0∞) (vertex : Fin 3), vertex ≠ 2 →
      T.incomingSup family vertex = ⊥ := fun family vertex hvertex =>
    le_antisymm (iSup_le fun ⟨_, hedge⟩ => absurd hedge.symm hvertex) bot_le
  -- A pre-fixed point bounds the least fixed point.
  have hbound : ∀ (lower family : Fin 3 → ℝ≥0∞), lower 0 ≤ family 0 → lower 1 ≤ family 1 →
      (family 0 ≤ family 2 ∨ family 1 ≤ family 2) →
      OrderHom.lfp (T.minMaxBellmanOrderHom hmono isMax lower upper) ≤ family := by
    intro lower family h0 h1 h2
    refine OrderHom.lfp_le _ fun vertex => ?_
    have hv0 : T.minMaxBellman isMax lower upper family 0 ≤ family 0 := by
      rw [minMaxBellman_of_isMax (by decide : isMax 0), bellman, Pi.sup_apply,
        hsup family 0 (by decide), sup_bot_eq]
      exact h0
    have hv1 : T.minMaxBellman isMax lower upper family 1 ≤ family 1 := by
      rw [minMaxBellman_of_isMax (by decide : isMax 1), bellman, Pi.sup_apply,
        hsup family 1 (by decide), sup_bot_eq]
      exact h1
    have hv2 : T.minMaxBellman isMax lower upper family 2 ≤ family 2 := by
      rw [minMaxBellman_of_not_isMax (by decide : ¬isMax 2)]
      rcases h2 with h2 | h2
      · exact inf_le_right.trans ((incomingInf_le_edgeMap (T := T) family 0).trans h2)
      · exact inf_le_right.trans ((incomingInf_le_edgeMap (T := T) family 1).trans h2)
    fin_cases vertex
    exacts [hv0, hv1, hv2]
  let lower : Fin 3 → ℝ≥0∞ := ![1, 0, 0]
  let other : Fin 3 → ℝ≥0∞ := ![0, 1, 0]
  refine ⟨G, T, hmono, R, ⟨fun _ => ConcaveCrossing.IsConcaveMonotoneSelfMap.id,
    fun _ _ _ => rfl⟩, isMax, lower, other, upper, ?_, ?_, ?_⟩
  · exact nonpos_iff_eq_zero.1 (hbound lower lower le_rfl le_rfl (Or.inr le_rfl) 2)
  · exact nonpos_iff_eq_zero.1 (hbound other other le_rfl le_rfl (Or.inl le_rfl) 2)
  · set family := OrderHom.lfp (T.minMaxBellmanOrderHom hmono isMax (lower ⊔ other) upper)
      with hfamily
    have hfixed : T.minMaxBellman isMax (lower ⊔ other) upper family = family :=
      (T.minMaxBellmanOrderHom hmono isMax _ upper).map_lfp
    have hmax : ∀ vertex : Fin 3, isMax vertex → 1 ≤ (lower ⊔ other) vertex →
        1 ≤ family vertex := fun vertex hvertex hle => by
      rw [← hfixed, minMaxBellman_of_isMax hvertex, bellman, Pi.sup_apply]
      exact le_sup_of_le_left hle
    have h0 := hmax 0 (by decide) (by simp [lower, other])
    have h1 := hmax 1 (by decide) (by simp [lower, other])
    refine le_antisymm
      (hbound _ (fun _ => 1) (by simp [lower, other]) (by simp [lower, other])
        (Or.inl le_rfl) 2) ?_
    rw [← hfixed, minMaxBellman_of_not_isMax (by decide : ¬isMax 2)]
    refine le_inf le_top ((le_incomingInf_iff (other := fun _ => (1 : ℝ≥0∞))).2
      (fun edge => ?_) 2)
    fin_cases edge
    exacts [h0, h1]

end Transport

end Maths
