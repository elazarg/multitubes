/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.StrategyIteration.MaxStrategyIteration
import Mathlib.Basic.ENNReal.Inv

/-!
# Duality, saddle points and descent for min-max Bellman operators

The order dual of a transport (`Maths.Transport.orderDual`) has the same edge maps between the
order duals of the fibers.  Its incoming join is the incoming meet, and its min-max Bellman
operator, with the roles of the players exchanged and the upper data as lower data, is the
min-max Bellman operator (`Maths.Transport.orderDual_minMaxBellman`).  A strategy of the maximizer
is then a strategy of the minimizer of the order dual, and its min-max operator
`Maths.Transport.maxStrategyMinMaxBellman` is the strategy operator of the order dual
(`Maths.Transport.orderDual_strategyBellman`), so results stated for strategies of the minimizer
transfer.

**Generation relative to the maximizer.**  Let `y` be a fixed point of the min-max operator on
chains with finitely many edges, and `σ` a strategy of the maximizer attaining the Bellman
operator at `y` at maximizing vertices.  Then `y` is the greatest fixed point of
`x ↦ B_σ x ⊓ s'`, where `B_σ` is the min-max operator of `σ` and `s'` is the tight-closed-walk
upper seed of `y` in the subgraph of `σ`: the value of `y` at the bases of tight closed walks and
`⊤` elsewhere.  This is generation relative to the minimizer in the order dual.  Through the
min-max operator itself generation fails: a minimizing vertex with upper data `1` and a doubling
loop has the fixed point `1`, at which no closed walk is tight, and least fixed point `0`.
Fixed points are closed neither under joins nor under meets.

**Saddle point.**  The operator of a pair of strategies (`Maths.Transport.strategyPairBellman`)
fixes the option of the maximizer at maximizing vertices and that of the minimizer at minimizing
vertices.  If `τ` is a strategy of the minimizer tight at a fixed point `y` of the min-max
operator, the least fixed point of the operator of `(σ, τ)` lies below `y` for every `σ`; this
uses only monotone edge maps.  For concave transports on `[0, ∞]` whose real holonomies `h`
satisfy `0 < h 0`, or `h p < p` for every `p > 0`, a finite fixed point `y` and a strategy `σ`
of the maximizer tight at `y` give `y ≤ lfp B_{σ, τ'}` for every `τ'`, by the comparison of
finite post-fixed points with pre-fixed points applied to the min-max operator of `σ`.  So
positional strategies are optimal for both players in the game whose payoff is the least fixed
point of the operator of a pair.

**Descent of the minimizer.**  Against a fixed strategy `σ` of the maximizer, strategy descent
(`Maths.Transport.minStrategyDescent`) evaluates the least fixed point `z_k` of the operator of
`(σ, τ_k)` and chooses a strategy of the minimizer tight at `z_k`.  With monotone edge maps alone,
the values decrease, stay above the least fixed point of `B_σ`, and a step that leaves the value
unchanged stops at a fixed point of `B_σ`.  Under the concave holonomy condition above, a finite
fixed point of `B_σ` is its least fixed point, so descent from a strategy with finite value
reaches the least fixed point of `B_σ` within as many steps as there are strategies of the
minimizer.  The finite start is needed: a minimizing vertex with loops `y ↦ 2 y + 1` and
`y ↦ y / 2 + 1`, started on the first loop, has value `∞`, where both options have value `∞`,
while the least fixed point is `2`.

## Main definitions

* `Maths.Transport.orderDual`: the order dual of a transport.
* `Maths.Transport.strategyPairBellman` and `Maths.Transport.strategyPairBellmanOrderHom`: the
  operator of a pair of strategies.
* `Maths.Transport.tightCycleUpperSeed`: the value of a family at the bases of its tight closed
  walks, and `⊤` elsewhere.
* `Maths.Transport.minStrategyDescent` and `Maths.Transport.minStrategyDescentValue`: strategy
  descent of the minimizer against a strategy of the maximizer, and its values.

## Main results

* `Maths.Transport.orderDual_minMaxBellman` and `Maths.Transport.orderDual_strategyBellman`:
  duality of min-max operators and of strategies.
* `Maths.Transport.le_of_le_maxStrategyMinMaxBellman_inf_tightCycleUpperSeed`,
  `Maths.Transport.isGreatest_maxStrategyMinMaxBellman_inf_tightCycleUpperSeed`,
  `Maths.Transport.gfp_maxStrategyMinMaxBellman_inf_tightCycleUpperSeed`, and
  `Maths.Transport.exists_gfp_maxStrategyMinMaxBellman_inf_tightCycleUpperSeed`: **generation
  relative to the maximizer**.
* `Maths.Transport.lfp_strategyPairBellmanOrderHom_le`,
  `Maths.Transport.IsConcaveOnFinite.le_lfp_strategyPairBellmanOrderHom`, and
  `Maths.Transport.IsConcaveOnFinite.lfp_strategyPairBellmanOrderHom_saddlePoint`: **the saddle
  point**.
* `Maths.Transport.IsConcaveOnFinite.le_of_le_maxStrategyMinMaxBellman_of_le`
  and `Maths.Transport.IsConcaveOnFinite.eq_lfp_of_maxStrategyMinMaxBellman_eq`: comparison and
  uniqueness for the min-max operator of a strategy of the maximizer.
* `Maths.Transport.lfp_le_minStrategyDescentValue`,
  `Maths.Transport.antitone_minStrategyDescentValue`, and
  `Maths.Transport.maxStrategyMinMaxBellman_minStrategyDescentValue`: the invariants of descent.
* `Maths.Transport.IsConcaveOnFinite.minStrategyDescentValue_eq_lfp`: **termination of descent
  from a finite start**.
* `Maths.Transport.exists_minMaxBellman_eq_ne_lfp_of_not_isTightCycleVertex`: generation through
  the min-max operator fails.
* `Maths.Transport.exists_minMaxBellman_eq_sup_ne_and_inf_ne`: fixed points are closed neither
  under joins nor under meets.
* `Maths.Transport.exists_minStrategyDescentValue_eq_top`: descent can stall at an infinite fixed
  point.

## Implementation notes

The order dual of a family `x` is written `fun vertex => toDual (x vertex)`; the families of the
order dual are definitionally the families of the transport, and the two orders are reverse.  A
strategy of the maximizer and a strategy of the minimizer have the same type, so no conversion
between them is needed.  Descent is stated for an arbitrary improvement rule `next`, required
only to return strategies tight at minimizing vertices; the rule that keeps a strategy wherever
it is already tight is one such rule.

## References

* J. Cochet-Terrasson, S. Gaubert and J. Gunawardena, *A constructive fixed point theorem for
  min-max functions*, Dynam. Stability Systems 14 (1999), 407-433.
* T. Gawlitza and H. Seidl, *Precise fixpoint computation through strategy iteration*, ESOP 2007,
  LNCS 4421, 300-315.

## Tags

min-max function, order dual, strategy, saddle point, positional strategy, strategy iteration,
policy iteration, greatest fixed point, holonomy, concave map, deterministic game
-/

@[expose] public section

noncomputable section

namespace Maths

universe uV uE uF

variable {V : Type uV} {E : Type uE}

namespace Transport

open Set OrderDual StrategyIteration
open scoped ENNReal

variable {G : EdgeGraph V E} {Fiber : V → Type uF} {T : Transport G Fiber}

/-- The order dual of a transport: the same edge maps between the order duals of the fibers. -/
def orderDual (T : Transport G Fiber) : Transport G fun vertex => (Fiber vertex)ᵒᵈ where
  edgeMap edge point := toDual (T.edgeMap edge (ofDual point))

/-- The edge maps of the order dual are those of the transport. -/
@[simp] theorem orderDual_edgeMap (edge : E) (point : (Fiber (G.source edge))ᵒᵈ) :
    T.orderDual.edgeMap edge point = toDual (T.edgeMap edge (ofDual point)) := rfl

/-- The order dual of a transport with monotone edge maps has monotone edge maps. -/
theorem IsMonotone.orderDual [∀ vertex : V, Preorder (Fiber vertex)] (hmono : T.IsMonotone) :
    T.orderDual.IsMonotone :=
  fun edge => (hmono edge).dual

/-- The value of an option in the order dual is the value of the same option. -/
theorem orderDual_minOptionValue (lower family : ∀ vertex, Fiber vertex) (vertex : V)
    (option : Option (IncomingAt (G := G) vertex)) :
    T.orderDual.minOptionValue (fun vertex => toDual (lower vertex))
        (fun vertex => toDual (family vertex)) vertex option =
      toDual (T.minOptionValue lower family vertex option) := by
  rcases option with _ | ⟨edge, hedge⟩
  · rfl
  · subst hedge
    rfl

variable {isMax : V → Prop} {lower upper : ∀ vertex, Fiber vertex} {vertex : V}

variable (T) in
open scoped Classical in
/-- The operator of a pair of strategies: at a maximizing vertex the value of the option chosen
by the strategy of the maximizer, with the lower data, and at a minimizing vertex the value of
the option chosen by the strategy of the minimizer, with the upper data. -/
def strategyPairBellman (isMax : V → Prop) (lower upper : ∀ vertex, Fiber vertex)
    (maxStrategy : MaxStrategy G) (minStrategy : MinStrategy G)
    (family : ∀ vertex, Fiber vertex) : ∀ vertex, Fiber vertex := fun vertex =>
  if isMax vertex then T.minOptionValue lower family vertex (maxStrategy vertex)
  else T.minOptionValue upper family vertex (minStrategy vertex)

/-- At a maximizing vertex the operator of a pair of strategies is the value of the option of
the maximizer. -/
theorem strategyPairBellman_of_isMax (maxStrategy : MaxStrategy G) (minStrategy : MinStrategy G)
    (hvertex : isMax vertex) (family : ∀ vertex, Fiber vertex) :
    T.strategyPairBellman isMax lower upper maxStrategy minStrategy family vertex =
      T.minOptionValue lower family vertex (maxStrategy vertex) := by
  simp [strategyPairBellman, hvertex]

/-- At a minimizing vertex the operator of a pair of strategies is the value of the option of
the minimizer. -/
theorem strategyPairBellman_of_not_isMax (maxStrategy : MaxStrategy G)
    (minStrategy : MinStrategy G) (hvertex : ¬isMax vertex) (family : ∀ vertex, Fiber vertex) :
    T.strategyPairBellman isMax lower upper maxStrategy minStrategy family vertex =
      T.minOptionValue upper family vertex (minStrategy vertex) := by
  simp [strategyPairBellman, hvertex]

section CompleteLattice

variable [∀ vertex : V, CompleteLattice (Fiber vertex)]

/-- The incoming join of the order dual is the incoming meet. -/
theorem orderDual_incomingSup (family : ∀ vertex, Fiber vertex) (vertex : V) :
    T.orderDual.incomingSup (fun vertex => toDual (family vertex)) vertex =
      toDual (T.incomingInf family vertex) := rfl

/-- The incoming meet of the order dual is the incoming join. -/
theorem orderDual_incomingInf (family : ∀ vertex, Fiber vertex) (vertex : V) :
    T.orderDual.incomingInf (fun vertex => toDual (family vertex)) vertex =
      toDual (T.incomingSup family vertex) := rfl

/-- **Duality of min-max operators.**  The min-max Bellman operator of the order dual, with the
roles of the players exchanged and the upper data as lower data, is the min-max Bellman
operator. -/
theorem orderDual_minMaxBellman (family : ∀ vertex, Fiber vertex) :
    T.orderDual.minMaxBellman (fun vertex => ¬isMax vertex) (fun vertex => toDual (upper vertex))
        (fun vertex => toDual (lower vertex)) (fun vertex => toDual (family vertex)) =
      fun vertex => toDual (T.minMaxBellman isMax lower upper family vertex) := by
  funext vertex
  by_cases hvertex : isMax vertex
  · rw [minMaxBellman_of_not_isMax (isMax := fun vertex => ¬isMax vertex) (not_not.2 hvertex),
      minMaxBellman_of_isMax hvertex]
    rfl
  · rw [minMaxBellman_of_isMax (isMax := fun vertex => ¬isMax vertex) hvertex,
      minMaxBellman_of_not_isMax hvertex]
    rfl

/-- **Strategies of the maximizer are strategies of the minimizer of the order dual.**  The
operator that a strategy of the minimizer induces in the order dual, with the roles of the players
exchanged, is the min-max operator of the same strategy, read as a strategy of the maximizer. -/
theorem orderDual_strategyBellman (strategy : MaxStrategy G) (family : ∀ vertex, Fiber vertex) :
    T.orderDual.strategyBellman (fun vertex => ¬isMax vertex)
        (fun vertex => toDual (upper vertex)) (fun vertex => toDual (lower vertex)) strategy
        (fun vertex => toDual (family vertex)) =
      fun vertex =>
        toDual (T.maxStrategyMinMaxBellman isMax lower upper strategy family vertex) := by
  funext vertex
  by_cases hvertex : isMax vertex
  · rw [strategyBellman_of_not_isMax strategy (not_not.2 hvertex),
      maxStrategyMinMaxBellman_of_isMax strategy hvertex, orderDual_minOptionValue]
  · rw [strategyBellman_of_isMax strategy hvertex,
      maxStrategyMinMaxBellman_of_not_isMax strategy hvertex, minMaxBellman_of_not_isMax hvertex]
    rfl

/-- The value of an option is monotone in the family when the edge maps are. -/
theorem IsMonotone.minOptionValue_mono (hmono : T.IsMonotone) (data : ∀ vertex, Fiber vertex)
    {family other : ∀ vertex, Fiber vertex} (hle : family ≤ other) (vertex : V)
    (option : Option (IncomingAt (G := G) vertex)) :
    T.minOptionValue data family vertex option ≤ T.minOptionValue data other vertex option := by
  rcases option with _ | ⟨edge, hedge⟩
  · exact le_rfl
  · subst hedge
    exact hmono edge (hle _)

/-- The operator of a pair of strategies is monotone when the edge maps are. -/
theorem IsMonotone.monotone_strategyPairBellman (hmono : T.IsMonotone) (isMax : V → Prop)
    (lower upper : ∀ vertex, Fiber vertex) (maxStrategy : MaxStrategy G)
    (minStrategy : MinStrategy G) :
    Monotone (T.strategyPairBellman isMax lower upper maxStrategy minStrategy) :=
  fun family other hle vertex => by
    by_cases hvertex : isMax vertex
    · rw [strategyPairBellman_of_isMax _ _ hvertex, strategyPairBellman_of_isMax _ _ hvertex]
      exact hmono.minOptionValue_mono lower hle vertex _
    · rw [strategyPairBellman_of_not_isMax _ _ hvertex,
        strategyPairBellman_of_not_isMax _ _ hvertex]
      exact hmono.minOptionValue_mono upper hle vertex _

variable (T) in
/-- The operator of a pair of strategies of a transport with monotone edge maps, as an order
homomorphism. -/
def strategyPairBellmanOrderHom (hmono : T.IsMonotone) (isMax : V → Prop)
    (lower upper : ∀ vertex, Fiber vertex) (maxStrategy : MaxStrategy G)
    (minStrategy : MinStrategy G) : (∀ vertex, Fiber vertex) →o (∀ vertex, Fiber vertex) where
  toFun := T.strategyPairBellman isMax lower upper maxStrategy minStrategy
  monotone' := hmono.monotone_strategyPairBellman isMax lower upper maxStrategy minStrategy

/-- The operator of a strategy of the maximizer lies below the operator of every pair extending
it. -/
theorem maxStrategyMinMaxBellman_le_strategyPairBellman (maxStrategy : MaxStrategy G)
    (minStrategy : MinStrategy G) (family : ∀ vertex, Fiber vertex) :
    T.maxStrategyMinMaxBellman isMax lower upper maxStrategy family ≤
      T.strategyPairBellman isMax lower upper maxStrategy minStrategy family := fun vertex => by
  by_cases hvertex : isMax vertex
  · rw [maxStrategyMinMaxBellman_of_isMax _ hvertex, strategyPairBellman_of_isMax _ _ hvertex]
  · rw [maxStrategyMinMaxBellman_of_not_isMax _ hvertex,
      strategyPairBellman_of_not_isMax _ _ hvertex]
    exact minMaxBellman_le_minOptionValue hvertex family _

/-- The operator of a pair of strategies lies below the operator of its strategy of the
minimizer. -/
theorem strategyPairBellman_le_strategyBellman (maxStrategy : MaxStrategy G)
    (minStrategy : MinStrategy G) (family : ∀ vertex, Fiber vertex) :
    T.strategyPairBellman isMax lower upper maxStrategy minStrategy family ≤
      T.strategyBellman isMax lower upper minStrategy family := fun vertex => by
  by_cases hvertex : isMax vertex
  · rw [strategyPairBellman_of_isMax _ _ hvertex, strategyBellman_of_isMax _ hvertex]
    exact minOptionValue_le_bellman family vertex _
  · rw [strategyPairBellman_of_not_isMax _ _ hvertex, strategyBellman_of_not_isMax _ hvertex]

/-- At a family where the strategy of the minimizer is tight, the operator of the pair agrees
with the operator of its strategy of the maximizer. -/
theorem strategyPairBellman_eq_of_isTightStrategy (maxStrategy : MaxStrategy G)
    {minStrategy : MinStrategy G} {family : ∀ vertex, Fiber vertex}
    (hmin : T.IsTightStrategy isMax upper minStrategy family) :
    T.strategyPairBellman isMax lower upper maxStrategy minStrategy family =
      T.maxStrategyMinMaxBellman isMax lower upper maxStrategy family := funext fun vertex => by
  by_cases hvertex : isMax vertex
  · rw [maxStrategyMinMaxBellman_of_isMax _ hvertex, strategyPairBellman_of_isMax _ _ hvertex]
  · rw [maxStrategyMinMaxBellman_of_not_isMax _ hvertex,
      strategyPairBellman_of_not_isMax _ _ hvertex, minMaxBellman_of_not_isMax hvertex]
    exact hmin vertex hvertex

/-- **The saddle point, minimizer's half.**  If the strategy of the minimizer is tight at a fixed
point of the min-max Bellman operator, then for every strategy of the maximizer the least fixed
point of the operator of the pair lies below that fixed point. -/
theorem lfp_strategyPairBellmanOrderHom_le (hmono : T.IsMonotone) {family : ∀ vertex, Fiber vertex}
    (hfamily : T.minMaxBellman isMax lower upper family = family) {minStrategy : MinStrategy G}
    (hmin : T.IsTightStrategy isMax upper minStrategy family) (maxStrategy : MaxStrategy G) :
    OrderHom.lfp (T.strategyPairBellmanOrderHom hmono isMax lower upper maxStrategy minStrategy) ≤
      family :=
  OrderHom.lfp_le _ ((strategyPairBellman_le_strategyBellman maxStrategy minStrategy family).trans
    ((strategyBellman_eq_of_isTightStrategy hmin).trans hfamily).le)

variable (T) in
open scoped Classical in
/-- The tight-closed-walk upper seed of a family: its value at the bases of its tight closed
walks, and `⊤` elsewhere. -/
def tightCycleUpperSeed (family : ∀ vertex, Fiber vertex) (vertex : V) : Fiber vertex :=
  if T.IsTightCycleVertex family vertex then family vertex else ⊤

/-- A family lies below its tight-closed-walk upper seed. -/
theorem le_tightCycleUpperSeed (family : ∀ vertex, Fiber vertex) :
    family ≤ T.tightCycleUpperSeed family := fun vertex => by
  classical
  unfold tightCycleUpperSeed
  split_ifs
  · exact le_rfl
  · exact le_top

end CompleteLattice

section CompleteLinearOrder

variable [∀ vertex : V, CompleteLinearOrder (Fiber vertex)]

/-- **Generation relative to the maximizer**, comparison form.  On chains, with monotone edge
maps and finitely many edges, let `family` be a fixed point of the min-max Bellman operator and
`strategy` a strategy of the maximizer whose options attain the Bellman operator at `family` at
maximizing vertices.  Every post-fixed point of the meet of the min-max operator of `strategy`
with the tight-closed-walk upper seed of `family`, in the subgraph of `strategy`, lies below
`family`.  The proof is generation relative to the minimizer
(`Maths.Transport.leastLaxMajorant_strategyLower_sup_tightCycleSeed`) in the order dual. -/
theorem le_of_le_maxStrategyMinMaxBellman_inf_tightCycleUpperSeed [Finite E]
    (hmono : T.IsMonotone) {family : ∀ vertex, Fiber vertex}
    (hfamily : T.minMaxBellman isMax lower upper family = family) {strategy : MaxStrategy G}
    (hstrategy : ∀ vertex, isMax vertex →
      T.minOptionValue lower family vertex (strategy vertex) = T.bellman lower family vertex)
    {other : ∀ vertex, Fiber vertex}
    (hother : other ≤ T.maxStrategyMinMaxBellman isMax lower upper strategy other ⊓
      (T.restrictEdges (maxStrategyMinMaxEdges isMax strategy)).tightCycleUpperSeed family) :
    other ≤ family := by
  have hdual := leastLaxMajorant_strategyLower_sup_tightCycleSeed (T := T.orderDual)
    (isMax := fun vertex => ¬isMax vertex) (lower := fun vertex => toDual (upper vertex))
    (upper := fun vertex => toDual (lower vertex)) hmono.orderDual
    (family := fun vertex => toDual (family vertex))
    (by rw [orderDual_minMaxBellman, hfamily]) (strategy := strategy)
    (fun vertex hvertex => by
      rw [orderDual_minOptionValue]
      exact congrArg toDual (hstrategy vertex (not_not.1 hvertex)))
  set S := strategyEdges (fun vertex => ¬isMax vertex) strategy
  have hpre : (T.orderDual.restrictEdges S).bellman
      (strategyLower (fun vertex => ¬isMax vertex) (fun vertex => toDual (upper vertex))
          (fun vertex => toDual (lower vertex)) strategy ⊔
        (T.orderDual.restrictEdges S).tightCycleSeed fun vertex => toDual (family vertex))
      (fun vertex => toDual (other vertex)) ≤ fun vertex => toDual (other vertex) := by
    intro vertex
    have hval := congrFun (orderDual_strategyBellman (T := T) (isMax := isMax) (lower := lower)
      (upper := upper) strategy other) vertex
    change (_ ⊔ _) ⊔ _ ≤ _
    rw [sup_right_comm]
    change T.orderDual.strategyBellman _ _ _ strategy _ vertex ⊔ _ ≤ _
    rw [hval]
    exact sup_le ((hother vertex).trans inf_le_left) ((hother vertex).trans inf_le_right)
  have hle := leastLaxMajorant_le (bellman_le_iff.1 hpre).1 (bellman_le_iff.1 hpre).2
  exact fun vertex => (congrFun hdual vertex).symm.trans_le (hle vertex)

/-- **Generation relative to the maximizer**, as a greatest post-fixed point: under the
hypotheses of `Maths.Transport.gfp_maxStrategyMinMaxBellman_inf_tightCycleUpperSeed`, `family` is
the greatest post-fixed point of the meet of the min-max operator of `strategy` with the
tight-closed-walk upper seed of `family`. -/
theorem isGreatest_maxStrategyMinMaxBellman_inf_tightCycleUpperSeed [Finite E]
    (hmono : T.IsMonotone) {family : ∀ vertex, Fiber vertex}
    (hfamily : T.minMaxBellman isMax lower upper family = family) {strategy : MaxStrategy G}
    (hstrategy : ∀ vertex, isMax vertex →
      T.minOptionValue lower family vertex (strategy vertex) = T.bellman lower family vertex) :
    IsGreatest {other | other ≤ T.maxStrategyMinMaxBellman isMax lower upper strategy other ⊓
      (T.restrictEdges (maxStrategyMinMaxEdges isMax strategy)).tightCycleUpperSeed family}
      family := by
  refine ⟨?_, fun other hother =>
    le_of_le_maxStrategyMinMaxBellman_inf_tightCycleUpperSeed hmono hfamily hstrategy hother⟩
  change family ≤ _ ⊓ _
  rw [maxStrategyMinMaxBellman_eq_of_isTight hstrategy, hfamily]
  exact le_inf le_rfl (le_tightCycleUpperSeed family)

/-- **Generation relative to the maximizer.**  On chains, with monotone edge maps and finitely
many edges, let `family` be a fixed point of the min-max Bellman operator and `strategy` a
strategy of the maximizer whose options attain the Bellman operator at `family` at maximizing
vertices.  Then `family` is the greatest fixed point of the meet of the min-max operator of
`strategy` with the tight-closed-walk upper seed of `family` in the subgraph of `strategy`. -/
theorem gfp_maxStrategyMinMaxBellman_inf_tightCycleUpperSeed [Finite E]
    (hmono : T.IsMonotone) {family : ∀ vertex, Fiber vertex}
    (hfamily : T.minMaxBellman isMax lower upper family = family) {strategy : MaxStrategy G}
    (hstrategy : ∀ vertex, isMax vertex →
      T.minOptionValue lower family vertex (strategy vertex) = T.bellman lower family vertex) :
    OrderHom.gfp (T.maxStrategyMinMaxBellmanOrderHom hmono isMax lower upper strategy ⊓
      OrderHom.const _
        ((T.restrictEdges (maxStrategyMinMaxEdges isMax strategy)).tightCycleUpperSeed family)) =
      family :=
  (isGreatest_maxStrategyMinMaxBellman_inf_tightCycleUpperSeed hmono hfamily hstrategy).csSup_eq

/-- **Generation relative to the maximizer**, existence form: every fixed point of the min-max
Bellman operator is generated, as in
`Maths.Transport.gfp_maxStrategyMinMaxBellman_inf_tightCycleUpperSeed`, relative to some strategy
of the maximizer tight at it, of whose min-max operator it is a fixed point. -/
theorem exists_gfp_maxStrategyMinMaxBellman_inf_tightCycleUpperSeed [Finite E]
    (hmono : T.IsMonotone) {family : ∀ vertex, Fiber vertex}
    (hfamily : T.minMaxBellman isMax lower upper family = family) :
    ∃ strategy : MaxStrategy G, T.IsTightMaxStrategy lower strategy family ∧
      T.maxStrategyMinMaxBellman isMax lower upper strategy family = family ∧
      OrderHom.gfp (T.maxStrategyMinMaxBellmanOrderHom hmono isMax lower upper strategy ⊓
        OrderHom.const _
          ((T.restrictEdges (maxStrategyMinMaxEdges isMax strategy)).tightCycleUpperSeed
            family)) = family :=
  let ⟨strategy, hstrategy⟩ := T.exists_isTightMaxStrategy lower family
  ⟨strategy, hstrategy,
    (maxStrategyMinMaxBellman_eq_of_isTight fun vertex _ => hstrategy vertex).trans hfamily,
    gfp_maxStrategyMinMaxBellman_inf_tightCycleUpperSeed hmono hfamily
      fun vertex _ => hstrategy vertex⟩

end CompleteLinearOrder

/-! ### Concave min-max networks -/

namespace IsConcaveOnFinite

variable {T : Transport G fun _ : V => ℝ≥0∞} {R : Transport G fun _ : V => ℝ}
variable {isMax : V → Prop} {lower upper : ∀ _ : V, ℝ≥0∞}

/-- The holonomy condition of uniqueness passes to edge subgraphs. -/
private theorem cycle_restrictEdges
    (hcycle : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      0 < R.holonomy cycle 0 ∨ ∀ p : ℝ, 0 < p → R.holonomy cycle p < p) (S : Set E) :
    ∀ (base : V) (cycle : (G.restrictEdges S).Walk base base), 0 < cycle.length →
      0 < (R.restrictEdges S).holonomy cycle 0 ∨
        ∀ p : ℝ, 0 < p → (R.restrictEdges S).holonomy cycle p < p := fun base cycle hpos => by
  simp only [holonomy, walkMap_restrictEdges]
  exact hcycle base cycle.ofRestrictEdges (by rwa [EdgeGraph.Walk.length_ofRestrictEdges])

/-- **Comparison for a strategy of the maximizer.**  If the real holonomy `h` of every nonempty
closed walk has `0 < h 0`, or `h p < p` for every `p > 0`, then every finite post-fixed point of
the min-max operator of a strategy of the maximizer lies below every pre-fixed point of it. -/
theorem le_of_le_maxStrategyMinMaxBellman_of_le [Finite E]
    (hmono : T.IsMonotone) (hT : IsConcaveOnFinite T R)
    (hcycle : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      0 < R.holonomy cycle 0 ∨ ∀ p : ℝ, 0 < p → R.holonomy cycle p < p)
    {strategy : MaxStrategy G} {y z : ∀ _ : V, ℝ≥0∞}
    (hy : y ≤ T.maxStrategyMinMaxBellman isMax lower upper strategy y)
    (hyfin : ∀ vertex, y vertex ≠ ∞)
    (hz : T.maxStrategyMinMaxBellman isMax lower upper strategy z ≤ z) : y ≤ z :=
  (hT.restrictEdges _).le_of_le_minMaxBellman_of_minMaxBellman_le (fun edge => hmono edge.1)
    (cycle_restrictEdges hcycle _) hy hyfin hz

/-- Under condition (K), a finite fixed point of the min-max operator of a strategy of the
maximizer is its least fixed point. -/
theorem eq_lfp_of_maxStrategyMinMaxBellman_eq [Finite E] (hmono : T.IsMonotone)
    (hT : IsConcaveOnFinite T R)
    (hcycle : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      0 < R.holonomy cycle 0 ∨ ∀ p : ℝ, 0 < p → R.holonomy cycle p < p)
    {strategy : MaxStrategy G} {y : ∀ _ : V, ℝ≥0∞}
    (hy : T.maxStrategyMinMaxBellman isMax lower upper strategy y = y)
    (hyfin : ∀ vertex, y vertex ≠ ∞) :
    y = OrderHom.lfp (T.maxStrategyMinMaxBellmanOrderHom hmono isMax lower upper strategy) :=
  (hT.restrictEdges _).eq_lfp_of_minMaxBellman_eq (fun edge => hmono edge.1)
    (cycle_restrictEdges hcycle _) hy hyfin

/-- **The saddle point, maximizer's half.**  Under condition (K), if a strategy of the maximizer
attains the Bellman operator at maximizing vertices at a finite fixed point `y` of the min-max
Bellman operator, then for every strategy of the minimizer `y` lies below the least fixed point
of the operator of the pair. -/
theorem le_lfp_strategyPairBellmanOrderHom [Finite E] (hmono : T.IsMonotone)
    (hT : IsConcaveOnFinite T R)
    (hcycle : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      0 < R.holonomy cycle 0 ∨ ∀ p : ℝ, 0 < p → R.holonomy cycle p < p)
    {y : ∀ _ : V, ℝ≥0∞} (hy : T.minMaxBellman isMax lower upper y = y)
    (hyfin : ∀ vertex, y vertex ≠ ∞) {maxStrategy : MaxStrategy G}
    (hmax : ∀ vertex, isMax vertex →
      T.minOptionValue lower y vertex (maxStrategy vertex) = T.bellman lower y vertex)
    (minStrategy : MinStrategy G) :
    y ≤ OrderHom.lfp
      (T.strategyPairBellmanOrderHom hmono isMax lower upper maxStrategy minStrategy) :=
  hT.le_of_le_maxStrategyMinMaxBellman_of_le hmono hcycle
    ((maxStrategyMinMaxBellman_eq_of_isTight hmax).trans hy).ge hyfin
    ((maxStrategyMinMaxBellman_le_strategyPairBellman maxStrategy minStrategy _).trans
      (T.strategyPairBellmanOrderHom hmono isMax lower upper maxStrategy minStrategy).map_lfp.le)

/-- **The saddle point.**  Under condition (K), let `y` be a finite fixed point of the min-max
Bellman operator, `maxStrategy` a strategy of the maximizer attaining the Bellman operator at
maximizing vertices at `y`, and `minStrategy` a strategy of the minimizer tight at `y`.  Then for
all strategies `σ` of the maximizer and `τ` of the minimizer, the least fixed points of the
operators of the pairs satisfy `lfp B_{σ, minStrategy} ≤ y ≤ lfp B_{maxStrategy, τ}`, and the
least fixed point of the operator of the pair `(maxStrategy, minStrategy)` is `y`. -/
theorem lfp_strategyPairBellmanOrderHom_saddlePoint [Finite E] (hmono : T.IsMonotone)
    (hT : IsConcaveOnFinite T R)
    (hcycle : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      0 < R.holonomy cycle 0 ∨ ∀ p : ℝ, 0 < p → R.holonomy cycle p < p)
    {y : ∀ _ : V, ℝ≥0∞} (hy : T.minMaxBellman isMax lower upper y = y)
    (hyfin : ∀ vertex, y vertex ≠ ∞) {maxStrategy : MaxStrategy G}
    (hmax : ∀ vertex, isMax vertex →
      T.minOptionValue lower y vertex (maxStrategy vertex) = T.bellman lower y vertex)
    {minStrategy : MinStrategy G} (hmin : T.IsTightStrategy isMax upper minStrategy y) :
    (∀ σ : MaxStrategy G, OrderHom.lfp
        (T.strategyPairBellmanOrderHom hmono isMax lower upper σ minStrategy) ≤ y) ∧
      (∀ τ : MinStrategy G, y ≤ OrderHom.lfp
        (T.strategyPairBellmanOrderHom hmono isMax lower upper maxStrategy τ)) ∧
      OrderHom.lfp (T.strategyPairBellmanOrderHom hmono isMax lower upper maxStrategy minStrategy)
        = y :=
  ⟨lfp_strategyPairBellmanOrderHom_le hmono hy hmin,
    hT.le_lfp_strategyPairBellmanOrderHom hmono hcycle hy hyfin hmax,
    le_antisymm (lfp_strategyPairBellmanOrderHom_le hmono hy hmin maxStrategy)
      (hT.le_lfp_strategyPairBellmanOrderHom hmono hcycle hy hyfin hmax minStrategy)⟩

end IsConcaveOnFinite

/-! ### Descent of the minimizer -/

section Descent

variable [∀ vertex : V, CompleteLattice (Fiber vertex)]

variable (T) in
/-- Strategy descent of the minimizer against a fixed strategy of the maximizer: starting from
`start`, the next strategy of the minimizer is `next` applied to the current one and to the least
fixed point of the operator of the current pair. -/
def minStrategyDescent (hmono : T.IsMonotone) (isMax : V → Prop)
    (lower upper : ∀ vertex, Fiber vertex) (maxStrategy : MaxStrategy G)
    (next : MinStrategy G → (∀ vertex, Fiber vertex) → MinStrategy G) (start : MinStrategy G) :
    ℕ → MinStrategy G
  | 0 => start
  | k + 1 => next (minStrategyDescent hmono isMax lower upper maxStrategy next start k)
      (OrderHom.lfp (T.strategyPairBellmanOrderHom hmono isMax lower upper maxStrategy
        (minStrategyDescent hmono isMax lower upper maxStrategy next start k)))

variable (T) in
/-- The value of strategy descent of the minimizer at step `k`: the least fixed point of the
operator of the pair formed by the strategy of the maximizer and the `k`-th strategy of the
minimizer. -/
def minStrategyDescentValue (hmono : T.IsMonotone) (isMax : V → Prop)
    (lower upper : ∀ vertex, Fiber vertex) (maxStrategy : MaxStrategy G)
    (next : MinStrategy G → (∀ vertex, Fiber vertex) → MinStrategy G) (start : MinStrategy G)
    (k : ℕ) : ∀ vertex, Fiber vertex :=
  OrderHom.lfp (T.strategyPairBellmanOrderHom hmono isMax lower upper maxStrategy
    (T.minStrategyDescent hmono isMax lower upper maxStrategy next start k))

variable {maxStrategy : MaxStrategy G}
  {next : MinStrategy G → (∀ vertex, Fiber vertex) → MinStrategy G} {start : MinStrategy G}

/-- The values of strategy descent lie above the least fixed point of the min-max operator of the
strategy of the maximizer. -/
theorem lfp_le_minStrategyDescentValue (hmono : T.IsMonotone) (k : ℕ) :
    OrderHom.lfp (T.maxStrategyMinMaxBellmanOrderHom hmono isMax lower upper maxStrategy) ≤
      T.minStrategyDescentValue hmono isMax lower upper maxStrategy next start k :=
  OrderHom.lfp_le _ ((maxStrategyMinMaxBellman_le_strategyPairBellman maxStrategy _ _).trans
    (OrderHom.map_lfp _).le)

/-- **Descent.**  With improvement rules tight at minimizing vertices, the value of each step of
strategy descent lies below the value of the previous one. -/
theorem minStrategyDescentValue_succ_le (hmono : T.IsMonotone)
    (hnext : ∀ minStrategy family, T.IsTightStrategy isMax upper (next minStrategy family) family)
    (k : ℕ) :
    T.minStrategyDescentValue hmono isMax lower upper maxStrategy next start (k + 1) ≤
      T.minStrategyDescentValue hmono isMax lower upper maxStrategy next start k := by
  have htight := strategyPairBellman_eq_of_isTightStrategy (lower := lower) maxStrategy
    (hnext (T.minStrategyDescent hmono isMax lower upper maxStrategy next start k)
      (T.minStrategyDescentValue hmono isMax lower upper maxStrategy next start k))
  exact OrderHom.lfp_le _ (htight.le.trans
    ((maxStrategyMinMaxBellman_le_strategyPairBellman maxStrategy _ _).trans
      (OrderHom.map_lfp _).le))

/-- With improvement rules tight at minimizing vertices, the values of strategy descent
decrease. -/
theorem antitone_minStrategyDescentValue (hmono : T.IsMonotone)
    (hnext : ∀ minStrategy family, T.IsTightStrategy isMax upper (next minStrategy family) family) :
    Antitone (T.minStrategyDescentValue hmono isMax lower upper maxStrategy next start) :=
  antitone_nat_of_succ_le (minStrategyDescentValue_succ_le hmono hnext)

/-- **Stopping at a fixed point.**  With improvement rules tight at minimizing vertices, a step
of strategy descent that leaves the value unchanged stops at a fixed point of the min-max
operator of the strategy of the maximizer. -/
theorem maxStrategyMinMaxBellman_minStrategyDescentValue (hmono : T.IsMonotone)
    (hnext : ∀ minStrategy family, T.IsTightStrategy isMax upper (next minStrategy family) family)
    {k : ℕ}
    (hk : T.minStrategyDescentValue hmono isMax lower upper maxStrategy next start (k + 1) =
      T.minStrategyDescentValue hmono isMax lower upper maxStrategy next start k) :
    T.maxStrategyMinMaxBellman isMax lower upper maxStrategy
        (T.minStrategyDescentValue hmono isMax lower upper maxStrategy next start k) =
      T.minStrategyDescentValue hmono isMax lower upper maxStrategy next start k := by
  have htight := strategyPairBellman_eq_of_isTightStrategy (lower := lower) maxStrategy
    (hnext (T.minStrategyDescent hmono isMax lower upper maxStrategy next start k)
      (T.minStrategyDescentValue hmono isMax lower upper maxStrategy next start k))
  have hfix : T.strategyPairBellman isMax lower upper maxStrategy
      (T.minStrategyDescent hmono isMax lower upper maxStrategy next start (k + 1))
      (T.minStrategyDescentValue hmono isMax lower upper maxStrategy next start (k + 1)) =
      T.minStrategyDescentValue hmono isMax lower upper maxStrategy next start (k + 1) :=
    (T.strategyPairBellmanOrderHom hmono isMax lower upper maxStrategy _).map_lfp
  rw [hk] at hfix
  exact htight.symm.trans hfix

end Descent

namespace IsConcaveOnFinite

variable {T : Transport G fun _ : V => ℝ≥0∞} {R : Transport G fun _ : V => ℝ}
variable {isMax : V → Prop} {lower upper : ∀ _ : V, ℝ≥0∞}

/-- **Termination of strategy descent from a finite start.**  With finitely many vertices and
edges, suppose the real holonomy `h` of every nonempty closed walk has `0 < h 0`, or `h p < p`
for every `p > 0`.  If the improvement rules are tight at minimizing vertices and the starting
strategy of the minimizer has a finite value, then the value of strategy descent at every index
at least the number of strategies of the minimizer is the least fixed point of the min-max
operator of the strategy of the maximizer. -/
theorem minStrategyDescentValue_eq_lfp [Finite V] [Finite E] (hmono : T.IsMonotone)
    (hT : IsConcaveOnFinite T R)
    (hcycle : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      0 < R.holonomy cycle 0 ∨ ∀ p : ℝ, 0 < p → R.holonomy cycle p < p)
    {maxStrategy : MaxStrategy G} {next : MinStrategy G → (∀ _ : V, ℝ≥0∞) → MinStrategy G}
    (hnext : ∀ minStrategy family, T.IsTightStrategy isMax upper (next minStrategy family) family)
    {start : MinStrategy G}
    (hstart : ∀ vertex,
      T.minStrategyDescentValue hmono isMax lower upper maxStrategy next start 0 vertex ≠ ∞)
    {n : ℕ} (hn : Nat.card (MinStrategy G) ≤ n) :
    T.minStrategyDescentValue hmono isMax lower upper maxStrategy next start n =
      OrderHom.lfp (T.maxStrategyMinMaxBellmanOrderHom hmono isMax lower upper maxStrategy) := by
  set z := T.minStrategyDescentValue hmono isMax lower upper maxStrategy next start
  set τ := T.minStrategyDescent hmono isMax lower upper maxStrategy next start
  have hanti : Antitone z := antitone_minStrategyDescentValue hmono hnext
  have key : ∀ i j, i < j → τ i = τ j → z i =
      OrderHom.lfp (T.maxStrategyMinMaxBellmanOrderHom hmono isMax lower upper maxStrategy) := by
    intro i j hij heq
    have hzij : z i = z j := congrArg (fun minStrategy => OrderHom.lfp
      (T.strategyPairBellmanOrderHom hmono isMax lower upper maxStrategy minStrategy)) heq
    have hsucc : z (i + 1) = z i :=
      le_antisymm (minStrategyDescentValue_succ_le hmono hnext i)
        (hzij ▸ hanti (Nat.succ_le_of_lt hij))
    exact hT.eq_lfp_of_maxStrategyMinMaxBellman_eq hmono hcycle
      (maxStrategyMinMaxBellman_minStrategyDescentValue hmono hnext hsucc)
      fun vertex => ne_top_of_le_ne_top (hstart vertex) (hanti (Nat.zero_le i) vertex)
  set N := Nat.card (MinStrategy G)
  have hninj : ¬Function.Injective fun k : Fin (N + 1) => τ k := fun hinj => by
    have hcard := Nat.card_le_card_of_injective _ hinj
    rw [Nat.card_fin] at hcard
    omega
  obtain ⟨i, j, heq, hne⟩ := Function.not_injective_iff.1 hninj
  have hval : ∃ k ≤ N, z k =
      OrderHom.lfp (T.maxStrategyMinMaxBellmanOrderHom hmono isMax lower upper maxStrategy) := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact ⟨i, by omega, key i j hlt heq⟩
    · exact ⟨j, by omega, key j i hlt heq.symm⟩
  obtain ⟨k, hk, hzk⟩ := hval
  exact le_antisymm (hzk ▸ hanti (hk.trans hn)) (lfp_le_minStrategyDescentValue hmono n)

end IsConcaveOnFinite

/-! ### Counterexamples -/

/-- **Generation through the min-max operator fails.**  A minimizing vertex with upper data `1`
and a loop doubling values has the fixed point `1`, at which no closed walk is tight, while the
least fixed point of the min-max Bellman operator is `0`.  So the fixed point `1` is not the
least fixed point of the min-max operator joined with its (empty) tight-closed-walk seed. -/
theorem exists_minMaxBellman_eq_ne_lfp_of_not_isTightCycleVertex :
    ∃ (G : EdgeGraph Unit Unit) (T : Transport G fun _ => ℝ≥0∞) (hmono : T.IsMonotone)
      (upper : Unit → ℝ≥0∞), T.minMaxBellman (fun _ => False) ⊥ upper 1 = 1 ∧
        (∀ vertex, ¬T.IsTightCycleVertex 1 vertex) ∧
        OrderHom.lfp (minMaxBellmanOrderHom hmono (fun _ => False) ⊥ upper) = 0 := by
  let G : EdgeGraph Unit Unit := ⟨fun _ => (), fun _ => ()⟩
  let T : Transport G fun _ => ℝ≥0∞ := ⟨fun _ x => 2 * x⟩
  have hmono : T.IsMonotone := fun _ _ _ hle => mul_le_mul' le_rfl hle
  have hinf : ∀ family : Unit → ℝ≥0∞, T.incomingInf family () = 2 * family () := fun family =>
    le_antisymm (incomingInf_le_edgeMap (T := T) family ())
      (le_iInf fun ⟨(), _⟩ => le_rfl)
  have hfix : ∀ family : Unit → ℝ≥0∞,
      T.minMaxBellman (fun _ => False) ⊥ 1 family = fun _ => 1 ⊓ 2 * family () :=
    fun family => funext fun vertex => by
      rw [minMaxBellman_of_not_isMax not_false, hinf]
      rfl
  refine ⟨G, T, hmono, 1, ?_, fun vertex ⟨cycle, hpos, htight⟩ => ?_, ?_⟩
  · rw [hfix]
    funext vertex
    change (1 : ℝ≥0∞) ⊓ 2 * 1 = 1
    rw [mul_one]
    exact inf_eq_left.2 one_le_two
  · cases cycle with
    | nil => exact absurd hpos (lt_irrefl 0)
    | concat edge walk =>
        have h := htight edge (by simp)
        change (2 : ℝ≥0∞) * 1 = 1 at h
        norm_num at h
  · refine le_antisymm (OrderHom.lfp_le _ fun vertex => ?_) fun _ => zero_le
    change T.minMaxBellman (fun _ => False) ⊥ 1 0 vertex ≤ 0
    rw [hfix]
    simp

/-- **Fixed points are closed neither under joins nor under meets.**  Take vertices `a`, `b`, `v`,
identity loops at `a` and `b`, and identity edges from `a` and `b` into `v`.  If `a` and `b` are
maximizing with lower data `0` and `v` is minimizing with upper data `1`, then
`(a, b, v) = (1, 0, 0)` and `(0, 1, 0)` are fixed points of the min-max Bellman operator and
their join `(1, 1, 0)` is not.  If `a` and `b` are minimizing with upper data `1` and `v` is
maximizing with lower data `0`, then `(1, 0, 1)` and `(0, 1, 1)` are fixed points and their meet
`(0, 0, 1)` is not. -/
theorem exists_minMaxBellman_eq_sup_ne_and_inf_ne :
    ∃ (G : EdgeGraph (Fin 3) (Fin 4)) (T : Transport G fun _ => ℝ≥0∞), T.IsMonotone ∧
      (∃ (isMax : Fin 3 → Prop) (upper y w : Fin 3 → ℝ≥0∞),
        T.minMaxBellman isMax ⊥ upper y = y ∧ T.minMaxBellman isMax ⊥ upper w = w ∧
          T.minMaxBellman isMax ⊥ upper (y ⊔ w) ≠ y ⊔ w) ∧
      ∃ (isMax : Fin 3 → Prop) (upper y w : Fin 3 → ℝ≥0∞),
        T.minMaxBellman isMax ⊥ upper y = y ∧ T.minMaxBellman isMax ⊥ upper w = w ∧
          T.minMaxBellman isMax ⊥ upper (y ⊓ w) ≠ y ⊓ w := by
  let G : EdgeGraph (Fin 3) (Fin 4) := ⟨![0, 1, 0, 1], ![0, 1, 2, 2]⟩
  let T : Transport G fun _ => ℝ≥0∞ := ⟨fun _ x => x⟩
  have hsup : ∀ family : Fin 3 → ℝ≥0∞,
      T.incomingSup family = ![family 0, family 1, family 0 ⊔ family 1] := by
    intro family
    funext vertex
    refine le_antisymm (iSup_le fun ⟨edge, hedge⟩ => ?_) ?_
    · fin_cases edge <;> subst hedge <;> simp [G, T]
    · fin_cases vertex
      · exact le_iSup_of_le (⟨0, rfl⟩ : IncomingAt (G := G) 0) le_rfl
      · exact le_iSup_of_le (⟨1, rfl⟩ : IncomingAt (G := G) 1) le_rfl
      · exact sup_le (le_iSup_of_le (⟨2, rfl⟩ : IncomingAt (G := G) 2) le_rfl)
          (le_iSup_of_le (⟨3, rfl⟩ : IncomingAt (G := G) 2) le_rfl)
  have hinf : ∀ family : Fin 3 → ℝ≥0∞,
      T.incomingInf family = ![family 0, family 1, family 0 ⊓ family 1] := by
    intro family
    funext vertex
    refine le_antisymm ?_ (le_iInf fun ⟨edge, hedge⟩ => ?_)
    · fin_cases vertex
      · exact iInf_le_of_le (⟨0, rfl⟩ : IncomingAt (G := G) 0) le_rfl
      · exact iInf_le_of_le (⟨1, rfl⟩ : IncomingAt (G := G) 1) le_rfl
      · exact le_inf (iInf_le_of_le (⟨2, rfl⟩ : IncomingAt (G := G) 2) le_rfl)
          (iInf_le_of_le (⟨3, rfl⟩ : IncomingAt (G := G) 2) le_rfl)
    · fin_cases edge <;> subst hedge <;> simp [G, T]
  have hjoin : ∀ family : Fin 3 → ℝ≥0∞, T.minMaxBellman (fun vertex => vertex ≠ 2) ⊥ 1 family =
      ![family 0, family 1, 1 ⊓ (family 0 ⊓ family 1)] := by
    intro family
    funext vertex
    fin_cases vertex <;> simp [minMaxBellman, bellman, hsup, hinf]
  have hmeet : ∀ family : Fin 3 → ℝ≥0∞, T.minMaxBellman (fun vertex => vertex = 2) ⊥ 1 family =
      ![1 ⊓ family 0, 1 ⊓ family 1, family 0 ⊔ family 1] := by
    intro family
    funext vertex
    fin_cases vertex <;> simp [minMaxBellman, bellman, hsup, hinf]
  refine ⟨G, T, fun _ _ _ hle => hle, ⟨fun vertex => vertex ≠ 2, 1, ![1, 0, 0], ![0, 1, 0],
    ?_, ?_, ?_⟩, ⟨fun vertex => vertex = 2, 1, ![1, 0, 1], ![0, 1, 1], ?_, ?_, ?_⟩⟩
  all_goals first
    | (rw [hjoin]; funext vertex; fin_cases vertex <;> simp)
    | (rw [hmeet]; funext vertex; fin_cases vertex <;> simp)
    | (rw [hjoin]; intro h; simpa using congrFun h 2)
    | (rw [hmeet]; intro h; simpa using congrFun h 2)

/-- **Descent can stall at an infinite fixed point.**  Take one minimizing vertex with upper data
`∞` and two loops, with edge maps `y ↦ 2 y + 1` and `y ↦ y / 2 + 1`.  Every real holonomy `h` of
a nonempty closed walk has `0 < h 0`.  Started on the first loop, whose operator has least fixed
point `∞`, strategy descent with the rule that keeps a strategy tight at the current value never
moves: both options have value `∞` at `∞`.  The least fixed point of the min-max operator is
`2`. -/
theorem exists_minStrategyDescentValue_eq_top :
    ∃ (G : EdgeGraph Unit Bool) (T : Transport G fun _ => ℝ≥0∞) (R : Transport G fun _ => ℝ)
      (hmono : T.IsMonotone), IsConcaveOnFinite T R ∧
      (∀ (base : Unit) (cycle : G.Walk base base), 0 < cycle.length →
        0 < R.holonomy cycle 0) ∧
      ∃ (upper : Unit → ℝ≥0∞) (maxStrategy : MaxStrategy G)
        (next : MinStrategy G → (Unit → ℝ≥0∞) → MinStrategy G) (start : MinStrategy G),
        (∀ minStrategy family,
          T.IsTightStrategy (fun _ => False) upper (next minStrategy family) family) ∧
        (∀ k, T.minStrategyDescentValue hmono (fun _ => False) ⊥ upper maxStrategy next start k =
          ⊤) ∧
        OrderHom.lfp (T.maxStrategyMinMaxBellmanOrderHom hmono (fun _ => False) ⊥ upper
          maxStrategy) = fun _ => 2 := by
  classical
  let G : EdgeGraph Unit Bool := ⟨fun _ => (), fun _ => ()⟩
  let T : Transport G fun _ => ℝ≥0∞ :=
    ⟨fun edge x => if edge then 2 * x + 1 else x / 2 + 1⟩
  let R : Transport G fun _ => ℝ := ⟨fun edge x => if edge then 2 * x + 1 else x / 2 + 1⟩
  have hmono : T.IsMonotone := fun edge x y hle => by
    cases edge
    · change x / 2 + 1 ≤ y / 2 + 1
      gcongr
    · change 2 * x + 1 ≤ 2 * y + 1
      gcongr
  have hT : IsConcaveOnFinite T R := by
    refine ⟨fun edge => ?_, fun edge x hx => ?_⟩
    · cases edge
      · refine ⟨⟨convex_Ici 0, fun x _ y _ a b _ _ hab => ?_⟩, fun x _ y _ hxy => ?_,
          fun x hx => ?_⟩
        · change a • (x / 2 + 1) + b • (y / 2 + 1) ≤ (a • x + b • y) / 2 + 1
          simp only [smul_eq_mul]
          linear_combination (le_of_eq hab)
        · change x / 2 + 1 ≤ y / 2 + 1
          linarith
        · change 0 ≤ x / 2 + 1
          have : 0 ≤ x := hx
          linarith
      · refine ⟨⟨convex_Ici 0, fun x _ y _ a b _ _ hab => ?_⟩, fun x _ y _ hxy => ?_,
          fun x hx => ?_⟩
        · change a • (2 * x + 1) + b • (2 * y + 1) ≤ 2 * (a • x + b • y) + 1
          simp only [smul_eq_mul]
          linear_combination (le_of_eq hab)
        · change 2 * x + 1 ≤ 2 * y + 1
          linarith
        · change 0 ≤ 2 * x + 1
          have : 0 ≤ x := hx
          linarith
    · cases edge
      · change ENNReal.ofReal x / 2 + 1 = ENNReal.ofReal (x / 2 + 1)
        rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_div_of_pos two_pos,
          ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      · change 2 * ENNReal.ofReal x + 1 = ENNReal.ofReal (2 * x + 1)
        rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hnonneg : ∀ {start finish : Unit} (walk : G.Walk start finish), 0 ≤ R.walkMap walk 0 := by
    intro start finish walk
    induction walk with
    | nil => exact le_rfl
    | concat edge walk ih =>
        rw [walkMap_concat]
        cases edge
        · change 0 ≤ R.walkMap walk 0 / 2 + 1
          linarith
        · change 0 ≤ 2 * R.walkMap walk 0 + 1
          linarith
  have hK : ∀ (base : Unit) (cycle : G.Walk base base), 0 < cycle.length →
      0 < R.holonomy cycle 0 := by
    intro base cycle hpos
    cases cycle with
    | nil => exact absurd hpos (lt_irrefl 0)
    | concat edge walk =>
        rw [holonomy, walkMap_concat]
        have := hnonneg walk
        cases edge
        · change 0 < R.walkMap walk 0 / 2 + 1
          linarith
        · change 0 < 2 * R.walkMap walk 0 + 1
          linarith
  have hinf : ∀ family : Unit → ℝ≥0∞,
      T.incomingInf family () = (2 * family () + 1) ⊓ (family () / 2 + 1) := fun family =>
    le_antisymm (le_inf (incomingInf_le_edgeMap (T := T) family true)
        (incomingInf_le_edgeMap (T := T) family false))
      (le_iInf fun ⟨edge, _⟩ => by
        cases edge
        · exact inf_le_right
        · exact inf_le_left)
  let start : MinStrategy G := fun _ => some ⟨true, rfl⟩
  let maxStrategy : MaxStrategy G := fun _ => none
  have htight : T.IsTightStrategy (fun _ => False) ⊤ start ⊤ := fun vertex _ => by
    cases vertex
    change 2 * (⊤ : ℝ≥0∞) + 1 = ⊤ ⊓ T.incomingInf ⊤ ()
    rw [hinf]
    simp [ENNReal.top_div]
  have hlfp : OrderHom.lfp
      (T.strategyPairBellmanOrderHom hmono (fun _ => False) ⊥ ⊤ maxStrategy start) = ⊤ := by
    refine top_unique (OrderHom.le_lfp _ fun family hfamily vertex => ?_)
    cases vertex
    have h := hfamily ()
    change T.strategyPairBellman (fun _ => False) ⊥ ⊤ maxStrategy start family () ≤ _ at h
    rw [strategyPairBellman_of_not_isMax _ _ not_false] at h
    change 2 * family () + 1 ≤ family () at h
    have htop : family () = ⊤ := by
      by_contra hne
      exact absurd h (not_le.2 (lt_of_lt_of_le (ENNReal.lt_add_right hne one_ne_zero)
        (by gcongr; exact le_mul_of_one_le_left zero_le one_le_two)))
    rw [htop]
    exact le_top
  let next : MinStrategy G → (Unit → ℝ≥0∞) → MinStrategy G := fun minStrategy family =>
    if T.IsTightStrategy (fun _ => False) ⊤ minStrategy family then minStrategy
    else Classical.choose (T.exists_isTightStrategy (fun _ => False) ⊤ family)
  have hdescent : ∀ k,
      T.minStrategyDescent hmono (fun _ => False) ⊥ ⊤ maxStrategy next start k = start := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [minStrategyDescent, ih, hlfp]
        exact ite_eq_left htight
  have hfix : T.maxStrategyMinMaxBellman (fun _ => False) ⊥ ⊤ maxStrategy (fun _ => 2) =
      fun _ => 2 := by
    funext vertex
    cases vertex
    rw [maxStrategyMinMaxBellman_of_not_isMax _ not_false, minMaxBellman_of_not_isMax not_false,
      hinf, ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top]
    norm_num
  refine ⟨G, T, R, hmono, hT, hK, ⊤, maxStrategy, next, start, fun minStrategy family => ?_,
    fun k => ?_, (hT.eq_lfp_of_maxStrategyMinMaxBellman_eq hmono
      (fun base cycle hpos => Or.inl (hK base cycle hpos)) hfix
      fun _ => ENNReal.ofNat_ne_top).symm⟩
  · dsimp only [next]
    split_ifs with h
    · exact h
    · exact Classical.choose_spec (T.exists_isTightStrategy (fun _ => False) ⊤ family)
  · rw [minStrategyDescentValue, hdescent, hlfp]

end Transport

end Maths
