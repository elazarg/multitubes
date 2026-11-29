/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.MinMaxStrategyGerm

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Counterexamples for germs of min-max fixed points

The germ theorems for fixed points of the real min-max operator
(`Maths.exists_realMinMax_branch_higherOrder`, `Maths.eventually_eq_ciInf_ciSup_strategyPair`)
assume the cycle condition on the tight edges and range over tight strategies.  The examples here
show what fails without these hypotheses, and which facts of the max-only case do not survive in
the min-max case.  Most live on one vertex with two loops (`Maths.twoLoops`), where the real
min-max operator is the larger or the smaller of the two loop values
(`Maths.realMinMax_twoLoops_of_isMax`, `Maths.realMinMax_twoLoops_of_not_isMax`).

**Strategies must be tight.**  A minimizing vertex with ceiling `1` and the loop `(1 - θ) y + 1`
(`Maths.nonTightLoopMap`) has `1` as its only nonnegative fixed point for `θ ≤ 1`
(`Maths.realMinMax_nonTightLoopMap_eq_iff`), and the loop is not tight there.  The pair following
the loop has the fixed point `1 / θ` for `θ ≠ 0` and none at `0`
(`Maths.realMinMax_trueLoopChoice_nonTightLoopMap_eq_iff`), and `1 / θ` has no right germ of any
order (`Maths.not_hasRightGerm_one_div`).

**The cycle condition cannot be dropped.**  A maximizing vertex with bottom `0` and the loop
`(y + θ²) / (y + 1)` (`Maths.degenerateLoopMap`) has the unique fixed point `|θ|`
(`Maths.realMinMax_degenerateLoopMap_eq_iff`), with right germ `(0, 1)` and left germ `(0, -1)`.
At `θ = 0` both loops are tight at `0` and the loop has slope `1`, and the first-order system
`z = max 0 z` is solved by every `z ≥ 0` (`Maths.realMinMax_firstOrder_degenerateLoopMap_eq_iff`):
the germs exist, but the recursion does not determine them.

**Condition (K) at `θ₀` does not persist.**  A minimizing vertex with ceiling `1` and the
loop `(1 + θ) y / (y + 1)` (`Maths.unstableLoopMap`) satisfies (K) at `θ = 0`
(`Maths.unstableLoopMap_zero_lt`), but for `0 < θ` the loop fixes `0` and `θ`, so (K) fails
(`Maths.not_unstableLoopMap_holonomyCondition`), and for `0 < θ ≤ 1` the vertex has the two finite
fixed points `0` and `θ` (`Maths.exists_ne_realMinMax_unstableLoopMap`).

**Facts of the max-only case that fail.**  In the *designer link*, a maximizing vertex `A`
with floor `1 / 2` is fed by a minimizing vertex `B` through `((1 + θ) / 2) y + (1 + θ)`, and `B`
takes the better of the routes `y / 2 + 1` and `2 y / 3 + 2 / 3` from `A`.  The values of the two
strategy pairs at `A` are `6 (1 + θ) / (3 - θ)` and `4 (1 + θ) / (2 - θ)`, their minimum solves the
network equations near `θ = 0` (`Maths.designerA_eq`), and it has right germ `(2, 8 / 3)` and left
germ `(2, 3)` (`Maths.hasRightGerm_designerA`, `Maths.hasLeftGerm_designerA`): a concave kink at
a maximizing vertex, impossible when every vertex maximizes.  The fast pair is tight at `θ = 0`,
but its right germ `(2, 3)` is not the right germ of `A` (`Maths.hasRightGerm_designerFast`), so
one tight pair does not determine the germ.  Finally, a minimizing vertex with ceiling
`1 + θ + θ²` fed by a maximizing vertex of value `max (1 + θ) (1 - θ)` has the value
`Maths.orderTwoValue`, differentiable at `0` with right germ `(1, 1, 0)` and left germ `(1, 1, 1)`
(`Maths.hasRightGerm_orderTwoValue`, `Maths.hasLeftGerm_orderTwoValue`): its two sides differ at
order two.

## Main definitions

* `Maths.twoLoops`: one vertex with two loops.
* `Maths.nonTightLoopMap`, `Maths.degenerateLoopMap`, `Maths.unstableLoopMap`: the loop maps of the
  examples.
* `Maths.trueLoopChoice`: the strategy choosing the second loop.
* `Maths.designerSlow`, `Maths.designerFast`, `Maths.designerA`, `Maths.designerB`: the designer
  link.
* `Maths.orderTwoValue`: the vertex whose sides differ at order two.

## Main results

* `Maths.realMinMax_trueLoopChoice_nonTightLoopMap_eq_iff`, `Maths.not_hasRightGerm_one_div`: a
  strategy pair with an option that is not tight has no germ.
* `Maths.realMinMax_degenerateLoopMap_eq_iff`, `Maths.hasStrictFDerivAt_degenerateLoopMap`,
  `Maths.realMinMax_firstOrder_degenerateLoopMap_eq_iff`, `Maths.hasRightGerm_abs`,
  `Maths.hasLeftGerm_abs`: a degenerate tight closed walk.
* `Maths.exists_ne_realMinMax_unstableLoopMap`, `Maths.unstableLoopMap_zero_lt`,
  `Maths.not_unstableLoopMap_holonomyCondition`, `Maths.hasDerivAt_unstableLoopMap`: condition (K)
  does not persist.
* `Maths.designerA_eq`, `Maths.hasRightGerm_designerA`, `Maths.hasLeftGerm_designerA`,
  `Maths.hasRightGerm_designerFast`, `Maths.hasRightGerm_orderTwoValue`,
  `Maths.hasLeftGerm_orderTwoValue`: a concave kink at a maximizing vertex, and a differentiable
  vertex whose sides differ at order two.

## Implementation notes

The designer link and the order-two example are stated through their explicit values: the
designer link through the network equations they satisfy, the order-two example, whose graph has
no closed walks other than constant loops, through its value.

## Tags

counterexample, min-max function, germ, one-sided derivative, kink, degenerate cycle, condition (K)
-/

@[expose] public section

noncomputable section

open Filter Topology Asymptotics Set

namespace Maths

open Transport

/-! ### One vertex with two loops -/

/-- The graph with one vertex and two loops, `false` and `true`. -/
def twoLoops : EdgeGraph Unit Bool := ⟨fun _ => (), fun _ => ()⟩

/-- At the vertex of `Maths.twoLoops` the incoming edges are the two loops. -/
private def twoLoopsIncoming : IncomingAt (G := twoLoops) () ≃ Bool where
  toFun e := e.1
  invFun b := ⟨b, rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A join over `Bool` is the larger of the two values. -/
private theorem ciSup_bool_eq (f : Bool → ℝ) : ⨆ b, f b = max (f false) (f true) :=
  le_antisymm (ciSup_le fun b => by cases b <;> simp)
    (max_le (le_ciSup (Finite.bddAbove_range f) false) (le_ciSup (Finite.bddAbove_range f) true))

/-- A meet over `Bool` is the smaller of the two values. -/
private theorem ciInf_bool_eq (f : Bool → ℝ) : ⨅ b, f b = min (f false) (f true) :=
  le_antisymm
    (le_min (ciInf_le (Finite.bddBelow_range f) false) (ciInf_le (Finite.bddBelow_range f) true))
    (le_ciInf fun b => by cases b <;> simp)

/-- If the vertex of `Maths.twoLoops` is maximizing, the real min-max operator takes the larger of
the values of the two loops. -/
theorem realMinMax_twoLoops_of_isMax (T : Transport twoLoops fun _ => ℝ) {isMax : Unit → Prop}
    (h : isMax ()) (y : Unit → ℝ) :
    T.realMinMax isMax y () = max (T.edgeMap false (y ())) (T.edgeMap true (y ())) := by
  rw [realMinMax_of_isMax h, ← twoLoopsIncoming.symm.iSup_comp, ciSup_bool_eq]
  rfl

/-- If the vertex of `Maths.twoLoops` is minimizing, the real min-max operator takes the smaller of
the values of the two loops. -/
theorem realMinMax_twoLoops_of_not_isMax (T : Transport twoLoops fun _ => ℝ)
    {isMax : Unit → Prop} (h : ¬isMax ()) (y : Unit → ℝ) :
    T.realMinMax isMax y () = min (T.edgeMap false (y ())) (T.edgeMap true (y ())) := by
  rw [realMinMax_of_not_isMax h, ← twoLoopsIncoming.symm.iInf_comp, ciInf_bool_eq]
  rfl

/-- A family on one vertex is determined by its value. -/
private theorem unit_family_eq_iff {y z : Unit → ℝ} : y = z ↔ y () = z () :=
  ⟨fun h => congrFun h (), fun h => funext fun u => by cases u; exact h⟩

/-! ### Strategies with options that are not tight -/

/-- A minimizing vertex with ceiling `1`, the loop `false`, and the loop `y ↦ (1 - θ) y + 1`, the
loop `true`. -/
def nonTightLoopMap : Bool → ℝ × ℝ → ℝ
  | false => fun _ => 1
  | true => fun p => (1 - p.2) * p.1 + 1

/-- For `θ ≤ 1` the only nonnegative fixed point of the minimizing vertex with ceiling `1` and the
loop `(1 - θ) y + 1` is `1`. -/
theorem realMinMax_nonTightLoopMap_eq_iff {θ : ℝ} (hθ : θ ≤ 1) {y : Unit → ℝ} (hy : 0 ≤ y ()) :
    (parametricTransport twoLoops nonTightLoopMap θ).realMinMax (fun _ => False) y = y ↔
      y = 1 := by
  rw [unit_family_eq_iff, unit_family_eq_iff,
    realMinMax_twoLoops_of_not_isMax _ (isMax := fun _ => False) not_false]
  change min 1 ((1 - θ) * y () + 1) = y () ↔ y () = 1
  constructor
  · intro h
    have hle : y () ≤ 1 := h ▸ min_le_left _ _
    by_contra hne
    have hlt : y () < 1 := lt_of_le_of_ne hle hne
    have h2 : (1 - θ) * y () + 1 = y () := by
      rcases min_choice (1 : ℝ) ((1 - θ) * y () + 1) with h' | h'
      · rw [h'] at h
        exact absurd h.symm hne
      · rw [← h', h]
    nlinarith
  · intro h
    rw [h]
    exact min_eq_left (by nlinarith)

/-- The loop `(1 - θ) y + 1` is not tight at the fixed point `1` at `θ = 0`. -/
theorem true_not_mem_tightEdges_nonTightLoopMap :
    true ∉ tightEdges twoLoops nonTightLoopMap 0 1 := by
  rw [mem_tightEdges]
  norm_num [nonTightLoopMap]

/-- The strategy choosing the loop `true`, among strategies made of arbitrary options. -/
def trueLoopChoice : EdgeChoice twoLoops (univ : Set Bool) := fun _ => ⟨⟨true, trivial⟩, rfl⟩

/-- The operator of the pair following the loop `true` at the vertex of `Maths.twoLoops`. -/
theorem realMinMax_trueLoopChoice (F : Bool → ℝ × ℝ → ℝ) (θ : ℝ) (isMax : Unit → Prop)
    (y : Unit → ℝ) :
    ((parametricTransport twoLoops F θ).restrictEdges
      (strategyPairEdges twoLoops isMax trueLoopChoice trueLoopChoice)).realMinMax isMax y () =
      F true (y (), θ) := by
  rw [Transport.realMinMax_restrictEdges_strategyPairEdges, strategyPairEdge_self]
  rfl

/-- **The pair following the option that is not tight.**  For `θ ≠ 0` its only fixed point is
`1 / θ`; at `θ = 0` it has none. -/
theorem realMinMax_trueLoopChoice_nonTightLoopMap_eq_iff {θ : ℝ} (hθ : θ ≠ 0)
    (y : Unit → ℝ) :
    ((parametricTransport twoLoops nonTightLoopMap θ).restrictEdges
      (strategyPairEdges twoLoops (fun _ => False) trueLoopChoice trueLoopChoice)).realMinMax
        (fun _ => False) y = y ↔ y = fun _ => 1 / θ := by
  rw [unit_family_eq_iff, unit_family_eq_iff, realMinMax_trueLoopChoice]
  change (1 - θ) * y () + 1 = y () ↔ y () = 1 / θ
  rw [eq_div_iff hθ]
  constructor <;> intro h <;> linarith

/-- At `θ = 0` the pair following the loop `y ↦ y + 1` has no fixed point. -/
theorem realMinMax_trueLoopChoice_nonTightLoopMap_zero_ne (y : Unit → ℝ) :
    ((parametricTransport twoLoops nonTightLoopMap 0).restrictEdges
      (strategyPairEdges twoLoops (fun _ => False) trueLoopChoice trueLoopChoice)).realMinMax
        (fun _ => False) y ≠ y := by
  rw [Ne, unit_family_eq_iff, realMinMax_trueLoopChoice]
  change ¬(1 - 0) * y () + 1 = y ()
  intro h
  linarith

/-- **`1 / θ` has no right germ at `0`**, of any order: a function with a right germ is bounded on
a right neighbourhood. -/
theorem not_hasRightGerm_one_div {k : ℕ} (c : Fin (k + 1) → ℝ) :
    ¬HasRightGerm (fun θ => 1 / θ) 0 c := by
  intro h
  unfold HasRightGerm at h
  have hpow : Tendsto (fun θ : ℝ => (θ - 0) ^ k) (𝓝[>] 0) (𝓝 ((0 - 0) ^ k)) :=
    (((continuous_id.sub continuous_const).pow k).tendsto 0).mono_left nhdsWithin_le_nhds
  have hpoly : Tendsto (fun θ : ℝ => ∑ j, c j * (θ - 0) ^ (j : ℕ)) (𝓝[>] 0)
      (𝓝 (∑ j, c j * (0 - 0) ^ (j : ℕ))) :=
    ((by fun_prop : Continuous fun θ : ℝ => ∑ j, c j * (θ - 0) ^ (j : ℕ)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have hbig : (fun θ : ℝ => 1 / θ) =O[𝓝[>] 0] fun _ => (1 : ℝ) :=
    ((h.isBigO.trans (hpow.isBigO_one ℝ)).add (hpoly.isBigO_one ℝ)).congr_left fun θ => by ring
  have htop : Tendsto (fun θ : ℝ => 1 / θ) (𝓝[>] 0) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  obtain ⟨C, hC⟩ := hbig.bound
  obtain ⟨θ, hθC, hθ⟩ := (hC.and (htop.eventually_ge_atTop (C + 1))).exists
  rw [norm_one, mul_one, Real.norm_eq_abs] at hθC
  linarith [le_abs_self (1 / θ)]

/-! ### A degenerate tight closed walk -/

/-- A maximizing vertex with the bottom `0`, the loop `false`, and the loop
`y ↦ (y + θ²) / (y + 1)`, the loop `true`. -/
def degenerateLoopMap : Bool → ℝ × ℝ → ℝ
  | false => fun _ => 0
  | true => fun p => (p.1 + p.2 ^ 2) / (p.1 + 1)

/-- **The fixed point is `|θ|`.**  For every `θ`, the only real fixed point of the maximizing
vertex with bottom `0` and loop `(y + θ²) / (y + 1)` is `|θ|`. -/
theorem realMinMax_degenerateLoopMap_eq_iff (θ : ℝ) (y : Unit → ℝ) :
    (parametricTransport twoLoops degenerateLoopMap θ).realMinMax (fun _ => True) y = y ↔
      y = fun _ => |θ| := by
  rw [unit_family_eq_iff, unit_family_eq_iff,
    realMinMax_twoLoops_of_isMax _ (isMax := fun _ => True) trivial]
  change max 0 ((y () + θ ^ 2) / (y () + 1)) = y () ↔ y () = |θ|
  constructor
  · intro h
    have ha : 0 ≤ y () := h ▸ le_max_left _ _
    have hpos : 0 < y () + 1 := by linarith
    rw [max_eq_right (div_nonneg (by positivity) hpos.le), div_eq_iff hpos.ne'] at h
    refine (pow_left_inj₀ ha (abs_nonneg θ) two_ne_zero).1 ?_
    rw [sq_abs]
    nlinarith
  · intro h
    rw [h, ← sq_abs, max_eq_right (by positivity)]
    field_simp
    ring

/-- At `θ = 0` both loops are tight at the fixed point `0`. -/
theorem tightEdges_degenerateLoopMap : tightEdges twoLoops degenerateLoopMap 0 0 = univ :=
  eq_univ_of_forall fun b => by
    rw [mem_tightEdges]
    cases b <;> simp [degenerateLoopMap]

/-- The derivatives at `(0, 0)` of the maps of the two loops: `0` and `(y, θ) ↦ y`. -/
def degenerateLoopDeriv : Bool → ℝ × ℝ →L[ℝ] ℝ
  | false => 0
  | true => ContinuousLinearMap.fst ℝ ℝ ℝ

/-- The maps of the two loops are strictly differentiable at `(0, 0)`. -/
theorem hasStrictFDerivAt_degenerateLoopMap (b : Bool) :
    HasStrictFDerivAt (degenerateLoopMap b) (degenerateLoopDeriv b) ((0 : ℝ), (0 : ℝ)) := by
  cases b with
  | false => exact hasStrictFDerivAt_const _ _
  | true =>
    have hsnd := hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((0 : ℝ), (0 : ℝ)))
    have hnum := (hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)
      (p := ((0 : ℝ), (0 : ℝ)))).add (hsnd.fun_mul hsnd)
    have hfst := hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((0 : ℝ), (0 : ℝ)))
    have hden := (hasStrictDerivAt_inv (𝕜 := ℝ) (x := (0 : ℝ) + 1)
      (by norm_num)).comp_hasStrictFDerivAt ((0 : ℝ), (0 : ℝ)) (hfst.add_const 1)
    have h := hnum.fun_mul hden
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
    · ext <;> simp [degenerateLoopDeriv]
    · simp [degenerateLoopMap, div_eq_mul_inv, sq]

/-- The tight loop has slope `1`, so the cycle condition fails. -/
theorem degenerateLoopDeriv_true_apply : degenerateLoopDeriv true (1, 0) = 1 := rfl

/-- **The first-order system has a ray of solutions.**  On the tight loops at `(0, 0)` the
first-order system of the maximizing vertex is `z = max 0 z`, solved by every `z ≥ 0`. -/
theorem realMinMax_firstOrder_degenerateLoopMap_eq_iff (z : Unit → ℝ) :
    ((firstOrderTransport twoLoops degenerateLoopDeriv).restrictEdges
      (tightEdges twoLoops degenerateLoopMap 0 0)).realMinMax (fun _ => True) z = z ↔
      0 ≤ z () := by
  rw [Transport.realMinMax_restrictEdges_of_forall_mem _
    (fun b => by rw [tightEdges_degenerateLoopMap]; trivial), unit_family_eq_iff,
    realMinMax_twoLoops_of_isMax _ (isMax := fun _ => True) trivial]
  change max (degenerateLoopDeriv false (z (), 1)) (degenerateLoopDeriv true (z (), 1)) = z () ↔ _
  simp only [degenerateLoopDeriv, zero_apply, ContinuousLinearMap.coe_fst']
  exact max_eq_right_iff

/-- The right germ of `|θ|` at `0` is `(0, 1)`. -/
theorem hasRightGerm_abs : HasRightGerm (fun θ : ℝ => |θ|) 0 ![0, 1] := by
  unfold HasRightGerm
  refine (isLittleO_zero _ _).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
  simp [Fin.sum_univ_two, abs_of_pos hθ]

/-- The left germ of `|θ|` at `0` is `(0, -1)`. -/
theorem hasLeftGerm_abs : HasLeftGerm (fun θ : ℝ => |θ|) 0 ![0, -1] := by
  unfold HasLeftGerm
  refine (isLittleO_zero _ _).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with θ (hθ : θ < 0)
  simp [Fin.sum_univ_two, abs_of_neg hθ]

/-! ### Condition (K) does not persist -/

/-- A minimizing vertex with ceiling `1`, the loop `false`, and the loop `y ↦ (1 + θ) y / (y + 1)`,
the loop `true`. -/
def unstableLoopMap : Bool → ℝ × ℝ → ℝ
  | false => fun _ => 1
  | true => fun p => (1 + p.2) * p.1 / (p.1 + 1)

/-- For every `θ` the family `0` is a fixed point. -/
theorem realMinMax_unstableLoopMap_zero (θ : ℝ) :
    (parametricTransport twoLoops unstableLoopMap θ).realMinMax (fun _ => False) 0 = 0 := by
  rw [unit_family_eq_iff, realMinMax_twoLoops_of_not_isMax _ (isMax := fun _ => False) not_false]
  change min 1 ((1 + θ) * 0 / (0 + 1)) = 0
  norm_num

/-- For `0 ≤ θ ≤ 1` the family `θ` is a fixed point. -/
theorem realMinMax_unstableLoopMap_self {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (parametricTransport twoLoops unstableLoopMap θ).realMinMax (fun _ => False)
      (fun _ => θ) = fun _ => θ := by
  rw [unit_family_eq_iff, realMinMax_twoLoops_of_not_isMax _ (isMax := fun _ => False) not_false]
  change min 1 ((1 + θ) * θ / (θ + 1)) = θ
  rw [add_comm θ 1, mul_div_cancel_left₀ _ (by linarith : (1 : ℝ) + θ ≠ 0)]
  exact min_eq_right h1

/-- **Two finite fixed points.**  For `0 < θ ≤ 1` the minimizing vertex with ceiling `1` and loop
`(1 + θ) y / (y + 1)` has the two distinct nonnegative fixed points `0` and `θ`. -/
theorem exists_ne_realMinMax_unstableLoopMap {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) :
    ∃ y y' : Unit → ℝ, y ≠ y' ∧ (∀ u, 0 ≤ y u) ∧ (∀ u, 0 ≤ y' u) ∧
      (parametricTransport twoLoops unstableLoopMap θ).realMinMax (fun _ => False) y = y ∧
      (parametricTransport twoLoops unstableLoopMap θ).realMinMax (fun _ => False) y' = y' :=
  ⟨0, fun _ => θ, fun h => h0.ne (congrFun h ()), fun _ => le_rfl, fun _ => h0.le,
    realMinMax_unstableLoopMap_zero θ, realMinMax_unstableLoopMap_self h0.le h1⟩

/-- **(K) at `θ = 0`.**  The loop map `y ↦ y / (y + 1)` lies strictly below the diagonal on
`(0, ∞)`. -/
theorem unstableLoopMap_zero_lt {y : ℝ} (hy : 0 < y) : unstableLoopMap true (y, 0) < y := by
  change (1 + 0) * y / (y + 1) < y
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- **(K) fails for `θ > 0`.**  The loop map fixes `0` and the positive point `θ`, so it neither
is positive at `0` nor lies below the diagonal on `(0, ∞)`. -/
theorem not_unstableLoopMap_holonomyCondition {θ : ℝ} (hθ : 0 < θ) :
    ¬(0 < unstableLoopMap true (0, θ) ∨ ∀ y > 0, unstableLoopMap true (y, θ) < y) := by
  rintro (h | h)
  · simp [unstableLoopMap] at h
  · have := h θ hθ
    change (1 + θ) * θ / (θ + 1) < θ at this
    rw [add_comm θ 1, mul_div_cancel_left₀ _ (by linarith : (1 : ℝ) + θ ≠ 0)] at this
    exact lt_irrefl _ this

/-- At `θ = 0` the tight loop at the fixed point `0` has slope `1`. -/
theorem hasDerivAt_unstableLoopMap : HasDerivAt (fun y => unstableLoopMap true (y, 0)) 1 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).const_mul (1 + 0)).div ((hasDerivAt_id (0 : ℝ)).add_const 1)
    (by norm_num)
  convert h using 1
  · funext y
    simp [unstableLoopMap]
  · norm_num

/-! ### Facts of the max-only case that fail -/

/-- A one-sided first-order germ from a derivative, on the right. -/
private theorem hasRightGerm_of_hasDerivAt {f : ℝ → ℝ} {f' θ₀ : ℝ} (hf : HasDerivAt f f' θ₀) :
    HasRightGerm f θ₀ ![f θ₀, f'] := by
  unfold HasRightGerm
  refine ((hasDerivAt_iff_isLittleO.1 hf).mono nhdsWithin_le_nhds).congr'
    (Eventually.of_forall fun θ => ?_) (Eventually.of_forall fun θ => ?_)
  · simp [Fin.sum_univ_two, smul_eq_mul]
    ring
  · simp

/-- A one-sided first-order germ from a derivative, on the left. -/
private theorem hasLeftGerm_of_hasDerivAt {f : ℝ → ℝ} {f' θ₀ : ℝ} (hf : HasDerivAt f f' θ₀) :
    HasLeftGerm f θ₀ ![f θ₀, f'] := by
  unfold HasLeftGerm
  refine ((hasDerivAt_iff_isLittleO.1 hf).mono nhdsWithin_le_nhds).congr'
    (Eventually.of_forall fun θ => ?_) (Eventually.of_forall fun θ => ?_)
  · simp [Fin.sum_univ_two, smul_eq_mul]
    ring
  · simp

/-- The value at the maximizing vertex `A` of the designer link along the pair taking the slow
route `y / 2 + 1` at `B`: `6 (1 + θ) / (3 - θ)`. -/
def designerSlow (θ : ℝ) : ℝ := 6 * (1 + θ) / (3 - θ)

/-- The value at `A` along the pair taking the fast route `2 y / 3 + 2 / 3` at `B`:
`4 (1 + θ) / (2 - θ)`. -/
def designerFast (θ : ℝ) : ℝ := 4 * (1 + θ) / (2 - θ)

/-- The value of the designer link at the maximizing vertex `A`, the smaller of the two pair
values. -/
def designerA (θ : ℝ) : ℝ := min (designerSlow θ) (designerFast θ)

/-- The value of the designer link at the minimizing vertex `B`, the better of the two routes from
`A`. -/
def designerB (θ : ℝ) : ℝ := min (designerA θ / 2 + 1) (2 * designerA θ / 3 + 2 / 3)

/-- The slow pair value is the fixed point of `A = ((1 + θ) / 2) (A / 2 + 1) + (1 + θ)`. -/
theorem designerSlow_eq {θ : ℝ} (hθ : θ ≠ 3) :
    designerSlow θ = (1 + θ) / 2 * (designerSlow θ / 2 + 1) + (1 + θ) := by
  have : 3 - θ ≠ 0 := sub_ne_zero.2 (Ne.symm hθ)
  unfold designerSlow
  field_simp
  ring

/-- The fast pair value is the fixed point of `A = ((1 + θ) / 2) (2 A / 3 + 2 / 3) + (1 + θ)`. -/
theorem designerFast_eq {θ : ℝ} (hθ : θ ≠ 2) :
    designerFast θ = (1 + θ) / 2 * (2 * designerFast θ / 3 + 2 / 3) + (1 + θ) := by
  have : 2 - θ ≠ 0 := sub_ne_zero.2 (Ne.symm hθ)
  unfold designerFast
  field_simp
  ring

/-- **The designer link is a min-max fixed point.**  For `|θ| < 1 / 2`, the values `designerA` and
`designerB` satisfy the equations of the network: `A` is the maximizing vertex with floor `1 / 2`
fed by `B` through `((1 + θ) / 2) y + (1 + θ)`, and `B` is the minimizing vertex fed by `A` through
the routes `y / 2 + 1` and `2 y / 3 + 2 / 3`. -/
theorem designerA_eq {θ : ℝ} (hθ : |θ| < 1 / 2) :
    designerA θ = max (1 / 2) ((1 + θ) / 2 * designerB θ + (1 + θ)) := by
  obtain ⟨hlo, hhi⟩ := abs_lt.1 hθ
  have h3 : 0 < 3 - θ := by linarith
  have h2 : 0 < 2 - θ := by linarith
  rcases le_or_gt 0 θ with hθ0 | hθ0
  · have hsf : designerSlow θ ≤ designerFast θ := by
      unfold designerSlow designerFast
      rw [div_le_div_iff₀ h3 h2]
      nlinarith
    have hs2 : 2 ≤ designerSlow θ := by
      unfold designerSlow
      rw [le_div_iff₀ h3]
      linarith
    have hA : designerA θ = designerSlow θ := min_eq_left hsf
    have hB : designerB θ = designerSlow θ / 2 + 1 := by
      unfold designerB
      rw [hA]
      exact min_eq_left (by linarith)
    rw [hB, hA, ← designerSlow_eq (by linarith)]
    exact (max_eq_right (by linarith)).symm
  · have hfs : designerFast θ ≤ designerSlow θ := by
      unfold designerSlow designerFast
      rw [div_le_div_iff₀ h2 h3]
      nlinarith
    have hf2 : designerFast θ ≤ 2 := by
      unfold designerFast
      rw [div_le_iff₀ h2]
      linarith
    have hf1 : 1 / 2 ≤ designerFast θ := by
      unfold designerFast
      rw [le_div_iff₀ h2]
      linarith
    have hA : designerA θ = designerFast θ := min_eq_right hfs
    have hB : designerB θ = 2 * designerFast θ / 3 + 2 / 3 := by
      unfold designerB
      rw [hA]
      exact min_eq_right (by linarith)
    rw [hB, hA, ← designerFast_eq (by linarith)]
    exact (max_eq_right hf1).symm

/-- The slow pair value has derivative `8 / 3` at `0`. -/
theorem hasDerivAt_designerSlow : HasDerivAt designerSlow (8 / 3) 0 := by
  have h := (((hasDerivAt_id (0 : ℝ)).const_add 1).const_mul 6).div
    ((hasDerivAt_id (0 : ℝ)).const_sub 3) (by norm_num)
  convert h using 1
  · funext y
    simp [designerSlow]
  · norm_num

/-- The fast pair value has derivative `3` at `0`. -/
theorem hasDerivAt_designerFast : HasDerivAt designerFast 3 0 := by
  have h := (((hasDerivAt_id (0 : ℝ)).const_add 1).const_mul 4).div
    ((hasDerivAt_id (0 : ℝ)).const_sub 2) (by norm_num)
  convert h using 1
  · funext y
    simp [designerFast]
  · norm_num

/-- **A concave kink at a maximizing vertex.**  The right germ of the value at the maximizing
vertex `A` of the designer link is `(2, 8 / 3)`. -/
theorem hasRightGerm_designerA : HasRightGerm designerA 0 ![2, 8 / 3] := by
  have h := hasRightGerm_of_hasDerivAt hasDerivAt_designerSlow
  rw [show designerSlow 0 = 2 by norm_num [designerSlow]] at h
  refine h.congr ?_
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
    with θ (hθ : 0 < θ) hθ1
  refine (min_eq_left ?_).symm
  unfold designerSlow designerFast
  rw [div_le_div_iff₀ (by linarith [hθ1.2]) (by linarith [hθ1.2])]
  nlinarith

/-- **A concave kink at a maximizing vertex.**  The left germ of the value at `A` is `(2, 3)`, so
the right slope `8 / 3` is below the left slope `3`. -/
theorem hasLeftGerm_designerA : HasLeftGerm designerA 0 ![2, 3] := by
  have h := hasLeftGerm_of_hasDerivAt hasDerivAt_designerFast
  rw [show designerFast 0 = 2 by norm_num [designerFast]] at h
  refine h.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num)]
    with θ (hθ : θ < 0) hθ1
  have hfs : designerFast θ ≤ designerSlow θ := by
    unfold designerSlow designerFast
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_pos (neg_pos.2 hθ) (by linarith [hθ1.1] : (0 : ℝ) < 1 + θ)]
  simp only [designerA, min_eq_right hfs]

/-- **One tight pair is not enough.**  The fast pair is tight at `θ = 0`, but its right germ
`(2, 3)` is not the right germ `(2, 8 / 3)` of the value at `A`. -/
theorem hasRightGerm_designerFast : HasRightGerm designerFast 0 ![2, 3] := by
  have h := hasRightGerm_of_hasDerivAt hasDerivAt_designerFast
  rwa [show designerFast 0 = 2 by norm_num [designerFast]] at h

/-- The value at the minimizing vertex `b` of the second-order example: `b` has ceiling
`1 + θ + θ²` and is fed by the identity from the maximizing vertex `a`, whose value
`max (1 + θ) ((1 - θ) * 1)` is the larger of its floor `1 + θ` and the value `(1 - θ) * 1`
transported from the maximizing vertex `s` with floor `1`. -/
def orderTwoValue (θ : ℝ) : ℝ := min (1 + θ + θ ^ 2) (max (1 + θ) ((1 - θ) * 1))

/-- **The right germ of order two.**  The value at `b` has right germ `(1, 1, 0)`. -/
theorem hasRightGerm_orderTwoValue : HasRightGerm orderTwoValue 0 ![1, 1, 0] := by
  unfold HasRightGerm
  refine (isLittleO_zero _ _).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
  have h1 : max (1 + θ) ((1 - θ) * 1) = 1 + θ := max_eq_left (by linarith)
  have h2 : min (1 + θ + θ ^ 2) (1 + θ) = 1 + θ := min_eq_right (by nlinarith)
  rw [orderTwoValue, h1, h2]
  simp [Fin.sum_univ_succ]

/-- **The left germ of order two.**  The value at `b` has left germ `(1, 1, 1)`: it is
differentiable at `0`, with derivative `1`, and its two sides differ at order two. -/
theorem hasLeftGerm_orderTwoValue : HasLeftGerm orderTwoValue 0 ![1, 1, 1] := by
  unfold HasLeftGerm
  refine (isLittleO_zero _ _).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num)]
    with θ (hθ : θ < 0) hθ1
  have h1 : max (1 + θ) ((1 - θ) * 1) = (1 - θ) * 1 := max_eq_right (by linarith)
  have h2 : min (1 + θ + θ ^ 2) ((1 - θ) * 1) = 1 + θ + θ ^ 2 :=
    min_eq_left (by nlinarith [hθ1.1])
  rw [orderTwoValue, h1, h2]
  simp [Fin.sum_univ_succ]
  ring

end Maths
