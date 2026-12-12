/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.Closure
public import Maths.Recursion.Subhomogeneous
public import Mathlib.Dynamics.FixedPoints.Defs

import Mathlib.Data.Set.Card

/-!
# Fixed points of independent subhomogeneous loops

Take two self-loops at each of `k` vertices, with edge maps `x ↦ 2 * x / (1 + x)` and
`x ↦ x / 2` on `[0, ∞]`. At infinity the first map takes the value `2`. Both maps are
continuous, nondecreasing, and subhomogeneous. The Bellman operator with zero lower data
acts independently at each vertex, where the maximum fixes exactly `0`, `1`, and `∞`.

## Main definitions

* `Maths.EquilibriumExamples.saturatingLoop`: the continuous extension of `2 * x / (1 + x)`.
* `Maths.EquilibriumExamples.loopMaximum`: the scalar Bellman operator.
* `Maths.EquilibriumExamples.independentLoops`: the transport with these two loops at each vertex.

## Main results

* `Maths.EquilibriumExamples.loopMaximum_eq_self_iff`: the three scalar fixed points.
* `Maths.EquilibriumExamples.card_fixedPoints_independentLoops`: there are `3 ^ k` fixed points.
* `Maths.EquilibriumExamples.card_finite_fixedPoints_independentLoops`: `2 ^ k` of them have
  finite values at every vertex.
-/

@[expose] public section

noncomputable section

namespace Maths.EquilibriumExamples

open Subhomogeneous
open scoped ENNReal

/-- The loop map `x ↦ 2 * x / (1 + x)` extended continuously to infinity. -/
def saturatingLoop (x : ℝ≥0∞) : ℝ≥0∞ := 2 * (1 + x⁻¹)⁻¹

/-- The finite-input formula for the saturating loop. -/
theorem saturatingLoop_of_ne_top {x : ℝ≥0∞} (hx : x ≠ ∞) :
    saturatingLoop x = 2 * x / (1 + x) := by
  obtain rfl | hx₀ := eq_or_ne x 0
  · simp [saturatingLoop]
  rw [saturatingLoop, mul_div_assoc]
  congr 1
  rw [← one_div, ENNReal.div_eq_div_iff (by simp) (by simp [hx]) (by simp)
    (by simp [hx₀]), mul_one, add_mul, one_mul, ENNReal.inv_mul_cancel hx₀ hx, add_comm]

/-- The saturating loop takes the value `2` at infinity. -/
@[simp] theorem saturatingLoop_top : saturatingLoop ∞ = 2 := by simp [saturatingLoop]

private theorem monotone_saturatingLoop : Monotone saturatingLoop := fun _ _ hxy =>
  mul_le_mul_right (ENNReal.inv_le_inv.2 (add_le_add (le_refl 1) (ENNReal.inv_le_inv.2 hxy))) 2

private theorem continuous_saturatingLoop : Continuous saturatingLoop := by
  have hadd := (continuous_const (X := ℝ≥0∞) (y := (1 : ℝ≥0∞))).add continuous_inv
  have hinv : Continuous fun x : ℝ≥0∞ => (1 + x⁻¹)⁻¹ := hadd.inv
  exact (ENNReal.continuous_const_mul (a := 2) (by simp)).comp hinv

private theorem isSubhomogeneous_saturatingLoop : IsSubhomogeneous saturatingLoop := by
  intro c hc hct x
  obtain rfl | hxt := eq_or_ne x ∞
  · rw [ENNReal.mul_top (zero_lt_one.trans_le hc).ne']
    exact le_mul_of_one_le_left zero_le hc
  have hden : 1 + x ≤ 1 + c * x := add_le_add (le_refl 1) (le_mul_of_one_le_left zero_le hc)
  rw [saturatingLoop_of_ne_top (ENNReal.mul_ne_top hct hxt), saturatingLoop_of_ne_top hxt]
  calc 2 * (c * x) / (1 + c * x) = c * (2 * x) / (1 + c * x) := by rw [mul_left_comm 2 c x]
    _ ≤ c * (2 * x) / (1 + x) := ENNReal.div_le_div_left hden _
    _ = c * (2 * x / (1 + x)) := mul_div_assoc _ _ _

private theorem monotone_halving : Monotone fun x : ℝ≥0∞ => x / 2 := fun _ _ hxy =>
  ENNReal.div_le_div_right hxy 2

private theorem isSubhomogeneous_halving : IsSubhomogeneous fun x : ℝ≥0∞ => x / 2 :=
  fun c _ _ x => (mul_div_assoc c x 2).le

/-- The scalar Bellman operator of the saturating loop and the halving loop. -/
def loopMaximum (x : ℝ≥0∞) : ℝ≥0∞ := saturatingLoop x ⊔ x / 2

/-- The scalar Bellman operator is nondecreasing. -/
theorem monotone_loopMaximum : Monotone loopMaximum := monotone_saturatingLoop.sup monotone_halving

/-- The scalar Bellman operator is continuous. -/
theorem continuous_loopMaximum : Continuous loopMaximum :=
  continuous_saturatingLoop.sup (ENNReal.continuous_div_const 2 (by simp))

/-- The scalar Bellman operator is subhomogeneous. -/
theorem isSubhomogeneous_loopMaximum : IsSubhomogeneous loopMaximum :=
  isSubhomogeneous_saturatingLoop.sup isSubhomogeneous_halving

/-- The scalar Bellman operator fixes exactly `0`, `1`, and `∞`. -/
theorem loopMaximum_eq_self_iff (x : ℝ≥0∞) :
    loopMaximum x = x ↔ x = 0 ∨ x = 1 ∨ x = ∞ := by
  constructor
  · intro hfix
    obtain rfl | hx₀ := eq_or_ne x 0
    · exact Or.inl rfl
    obtain rfl | hxt := eq_or_ne x ∞
    · exact Or.inr (Or.inr rfl)
    have hhalf : x / 2 < x := ENNReal.half_lt_self hx₀ hxt
    have hsat : saturatingLoop x = x := by
      rcases max_choice (saturatingLoop x) (x / 2) with h | h
      · exact h.symm.trans hfix
      · exact (hhalf.ne (h.symm.trans hfix)).elim
    rw [saturatingLoop_of_ne_top hxt, eq_comm, ENNReal.eq_div_iff (by simp) (by simp [hxt]),
      ENNReal.mul_left_inj hx₀ hxt, ← one_add_one_eq_two, ENNReal.add_right_inj (by simp)] at hsat
    exact Or.inr (Or.inl hsat)
  · rintro (rfl | rfl | rfl)
    · simp [loopMaximum, saturatingLoop]
    · rw [loopMaximum, saturatingLoop_of_ne_top (by simp), mul_one, one_add_one_eq_two,
        ENNReal.div_self (by simp) (by simp), sup_eq_left.2 ENNReal.half_le_self]
    · simp [loopMaximum, ENNReal.top_div_of_ne_top]

/-- The directed multigraph with two self-loops at each vertex. -/
def independentLoopGraph (k : ℕ) : EdgeGraph (Fin k) (Fin k × Bool) where
  source := Prod.fst
  target := Prod.fst

/-- At each vertex one loop saturates and the other halves its input. -/
def independentLoops (k : ℕ) : Transport (independentLoopGraph k) fun _ => ℝ≥0∞ where
  edgeMap edge := if edge.2 then saturatingLoop else fun x => x / 2

/-- Both edge maps of the independent-loop transport are nondecreasing. -/
theorem isMonotone_independentLoops (k : ℕ) : (independentLoops k).IsMonotone := by
  rintro ⟨vertex, flag⟩
  cases flag
  · exact monotone_halving
  · exact monotone_saturatingLoop

/-- Both edge maps of the independent-loop transport are continuous. -/
theorem continuous_independentLoops_edgeMap (k : ℕ) (edge : Fin k × Bool) :
    Continuous ((independentLoops k).edgeMap edge) := by
  rcases edge with ⟨vertex, flag⟩
  cases flag
  · exact ENNReal.continuous_div_const 2 (by simp)
  · exact continuous_saturatingLoop

/-- Both edge maps of the independent-loop transport are subhomogeneous. -/
theorem isSubhomogeneous_independentLoops_edgeMap (k : ℕ) (edge : Fin k × Bool) :
    IsSubhomogeneous ((independentLoops k).edgeMap edge) := by
  rcases edge with ⟨vertex, flag⟩
  cases flag
  · exact isSubhomogeneous_halving
  · exact isSubhomogeneous_saturatingLoop

/-- The network Bellman operator applies the scalar Bellman operator to each coordinate. -/
theorem bellman_independentLoops (k : ℕ) (x : Fin k → ℝ≥0∞) :
    (independentLoops k).bellman ⊥ x = loopMaximum ∘ x := by
  rw [Transport.bellman, bot_sup_eq]
  apply le_antisymm
  · apply Transport.incomingSup_le_iff.mpr
    rintro ⟨vertex, flag⟩
    cases flag
    · exact le_sup_right
    · exact le_sup_left
  · intro vertex
    exact sup_le (Transport.edgeMap_le_incomingSup (T := independentLoops k) x (vertex, true))
      (Transport.edgeMap_le_incomingSup (T := independentLoops k) x (vertex, false))

private theorem card_scalarChoices (k : ℕ) (s : Set ℝ≥0∞) :
    Nat.card {x : Fin k → ℝ≥0∞ // ∀ i, x i ∈ s} = s.ncard ^ k := by
  rw [Nat.card_congr Equiv.subtypePiEquivPi, Nat.card_fun, Nat.card_fin]
  rfl

/-- The independent-loop network has exactly `3 ^ k` Bellman fixed points. -/
theorem card_fixedPoints_independentLoops (k : ℕ) :
    Nat.card (Function.fixedPoints ((independentLoops k).bellman ⊥)) = 3 ^ k := by
  have hfixed : Function.fixedPoints ((independentLoops k).bellman ⊥) =
      {x | ∀ i, x i ∈ ({0, 1, ∞} : Set ℝ≥0∞)} := by
    ext x
    simp only [Function.mem_fixedPoints_iff, bellman_independentLoops, funext_iff,
      Function.comp_apply, loopMaximum_eq_self_iff, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff]
  rw [hfixed]
  change Nat.card {x : Fin k → ℝ≥0∞ // ∀ i, x i ∈ ({0, 1, ∞} : Set ℝ≥0∞)} = 3 ^ k
  rw [card_scalarChoices, Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by simp)]

/-- Exactly `2 ^ k` Bellman fixed points of the network are finite at every vertex. -/
theorem card_finite_fixedPoints_independentLoops (k : ℕ) :
    Nat.card {x : Fin k → ℝ≥0∞ //
      (independentLoops k).bellman ⊥ x = x ∧ ∀ i, x i ≠ ∞} = 2 ^ k := by
  have hfixed (x : Fin k → ℝ≥0∞) :
      ((independentLoops k).bellman ⊥ x = x ∧ ∀ i, x i ≠ ∞) ↔
        ∀ i, x i ∈ ({0, 1} : Set ℝ≥0∞) := by
    simp only [bellman_independentLoops, funext_iff, Function.comp_apply, loopMaximum_eq_self_iff,
      ← forall_and, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine forall_congr' fun i => ⟨?_, ?_⟩
    · rintro ⟨h₀ | h₁ | htop, ht⟩
      · exact Or.inl h₀
      · exact Or.inr h₁
      · exact (ht htop).elim
    · rintro (h₀ | h₁)
      · simp [h₀]
      · simp [h₁]
  rw [Nat.card_congr (Equiv.subtypeEquivRight hfixed), card_scalarChoices,
    Set.ncard_pair zero_ne_one]

end Maths.EquilibriumExamples
