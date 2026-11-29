/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Recursion.Subhomogeneous

/-!
# Upper-clamped affine maps of `[0, ∞]` and their thresholds

An upper-clamped affine map of `[0, ∞]` is `y ↦ min cap (shift + slope * y)`, with a cap in
`[0, ∞]` and a finite nonnegative slope and shift.  With the conventions of `ℝ≥0∞` its value at `∞`
is the cap when the slope is positive, and `min cap shift` when it vanishes.  These maps are closed
under composition, with coefficients
`(K, a, b) ∘ (M, A, B) = (min K (b + a * M), a * A, b + a * B)`
(`Maths.UpperClampedLine.apply_comp`), and they are nondecreasing, continuous, subhomogeneous, and
finite on finite inputs, the hypotheses of the threshold theory of
`Maths.Recursion.Subhomogeneous`.

**The threshold.**  The threshold of `y ↦ min K (b + a * y)`, the infimum of its positive
pre-fixed points, is `min K τ`, where `τ = b / (1 - a)` when `a < 1`, `τ = 0` when `a = 1` and
`b = 0`, and `τ = ∞` otherwise (`Maths.UpperClampedLine.threshold_apply`).  In particular the
threshold is `∞` exactly when the map is uncapped and *amplifies*: its slope exceeds `1`, or equals
`1` with a positive shift (`Maths.UpperClampedLine.threshold_apply_eq_top_iff`).  The map fixes `∞`
exactly when it is uncapped with a positive slope (`Maths.UpperClampedLine.apply_top_eq_top_iff`).

## Main definitions

* `Maths.UpperClampedLine`: the coefficients `cap`, `slope`, `shift`.
* `Maths.UpperClampedLine.apply`: the map `y ↦ min cap (shift + slope * y)` of `[0, ∞]`.
* `Maths.UpperClampedLine.comp`: the coefficients of a composite.
* `Maths.UpperClampedLine.lineThreshold`: the threshold `τ` of the unclamped line.

## Main results

* `Maths.UpperClampedLine.apply_comp`: the composition law.
* `Maths.UpperClampedLine.monotone_apply`, `Maths.UpperClampedLine.continuous_apply`,
  `Maths.UpperClampedLine.isSubhomogeneous_apply`, `Maths.UpperClampedLine.apply_ne_top`: the
  hypotheses of the threshold theory.
* `Maths.UpperClampedLine.apply_top_eq_top_iff`: the map fixes `∞` exactly when it is uncapped
  with a positive slope.
* `Maths.UpperClampedLine.threshold_apply`: **the threshold formula**.
* `Maths.UpperClampedLine.threshold_apply_eq_top_iff`: the threshold is `∞` exactly for uncapped
  amplifying maps.

## Tags

upper-clamped affine map, capped affine map, saturation, threshold, loop residue,
subhomogeneous map
-/

@[expose] public section

noncomputable section

namespace Maths

open Subhomogeneous
open scoped ENNReal NNReal

/-- The coefficients of the upper-clamped affine map `y ↦ min cap (shift + slope * y)` of
`[0, ∞]`: a cap in `[0, ∞]` and a finite nonnegative slope and shift. -/
@[ext] structure UpperClampedLine where
  /-- The upper clamp, possibly `∞`. -/
  cap : ℝ≥0∞
  /-- The multiplicative part of the affine branch. -/
  slope : ℝ≥0
  /-- The additive part of the affine branch. -/
  shift : ℝ≥0

namespace UpperClampedLine

/-- The map `y ↦ min cap (shift + slope * y)` of `[0, ∞]`. -/
def apply (f : UpperClampedLine) (y : ℝ≥0∞) : ℝ≥0∞ :=
  min f.cap (f.shift + f.slope * y)

/-- The coefficients of the composite `outer.apply ∘ inner.apply`
(`Maths.UpperClampedLine.apply_comp`). -/
def comp (outer inner : UpperClampedLine) : UpperClampedLine where
  cap := min outer.cap (outer.shift + outer.slope * inner.cap)
  slope := outer.slope * inner.slope
  shift := outer.shift + outer.slope * inner.shift

/-- The coefficients of the identity: no cap, slope `1`, shift `0`. -/
protected def id : UpperClampedLine where
  cap := ∞
  slope := 1
  shift := 0

/-- The identity coefficients act as the identity. -/
@[simp] theorem apply_id (y : ℝ≥0∞) : UpperClampedLine.id.apply y = y := by
  simp [apply, UpperClampedLine.id]

/-- **The composition law.** -/
theorem apply_comp (outer inner : UpperClampedLine) (y : ℝ≥0∞) :
    (outer.comp inner).apply y = outer.apply (inner.apply y) := by
  have hmul : Monotone fun z : ℝ≥0∞ => (outer.slope : ℝ≥0∞) * z := fun _ _ h => mul_le_mul_right h _
  have hadd : Monotone fun z : ℝ≥0∞ => (outer.shift : ℝ≥0∞) + z := fun _ _ h => add_le_add_right h _
  simp only [apply, comp, ENNReal.coe_mul, ENNReal.coe_add]
  rw [hmul.map_min, hadd.map_min, min_assoc, mul_add, ← add_assoc, mul_assoc]

/-- Upper-clamped affine maps are nondecreasing. -/
theorem monotone_apply (f : UpperClampedLine) : Monotone f.apply :=
  fun _ _ h => min_le_min le_rfl (add_le_add_right (mul_le_mul_right h _) _)

/-- Upper-clamped affine maps are continuous on `[0, ∞]`. -/
theorem continuous_apply (f : UpperClampedLine) : Continuous f.apply :=
  continuous_const.min (continuous_const.add (ENNReal.continuous_const_mul ENNReal.coe_ne_top))

/-- Upper-clamped affine maps are subhomogeneous. -/
theorem isSubhomogeneous_apply (f : UpperClampedLine) : IsSubhomogeneous f.apply := by
  refine IsSubhomogeneous.const_inf (fun c hc _ y => ?_) f.cap
  calc (f.shift : ℝ≥0∞) + f.slope * (c * y) ≤ c * f.shift + c * (f.slope * y) := by
        rw [mul_left_comm]
        exact add_le_add_left (le_mul_of_one_le_left zero_le hc) _
    _ = c * (f.shift + f.slope * y) := (mul_add _ _ _).symm

/-- Upper-clamped affine maps send finite values to finite values. -/
theorem apply_ne_top (f : UpperClampedLine) {y : ℝ≥0∞} (hy : y ≠ ∞) : f.apply y ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top,
    ENNReal.mul_ne_top ENNReal.coe_ne_top hy⟩) (min_le_right _ _)

/-- An upper-clamped affine map fixes `∞` exactly when it is uncapped with a positive slope. -/
theorem apply_top_eq_top_iff (f : UpperClampedLine) :
    f.apply ∞ = ∞ ↔ f.cap = ∞ ∧ 0 < f.slope := by
  rcases eq_or_ne f.slope 0 with h0 | h0
  · simp only [apply, h0, ENNReal.coe_zero, zero_mul, add_zero, lt_irrefl, and_false, iff_false]
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)
  · have hmul : (f.slope : ℝ≥0∞) * ∞ = ∞ := ENNReal.mul_top (by exact_mod_cast h0)
    simp only [apply, hmul, add_top, min_top_right, pos_iff_ne_zero.2 h0, and_true]

/-! ### The threshold formula -/

/-- The threshold of the unclamped line `y ↦ shift + slope * y`: `shift / (1 - slope)` when
`slope < 1`, `0` when `slope = 1` and `shift = 0`, and `∞` otherwise. -/
def lineThreshold (slope shift : ℝ≥0) : ℝ≥0∞ :=
  if slope < 1 then ((shift / (1 - slope) : ℝ≥0) : ℝ≥0∞)
  else if slope = 1 ∧ shift = 0 then 0 else ∞

/-- On finite positive inputs, the unclamped line is pre-fixed exactly above its threshold. -/
private theorem line_le_iff {a b s : ℝ≥0} (hs : 0 < s) :
    (b : ℝ≥0∞) + a * s ≤ s ↔ lineThreshold a b ≤ s := by
  rw [← ENNReal.coe_mul, ← ENNReal.coe_add, ENNReal.coe_le_coe]
  unfold lineThreshold
  split_ifs with ha hab
  · rw [ENNReal.coe_le_coe, div_le_iff₀ (tsub_pos_of_lt ha), ← NNReal.coe_le_coe,
      ← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul,
      NNReal.coe_sub ha.le, NNReal.coe_one]
    constructor <;> intro h <;> nlinarith
  · obtain ⟨rfl, rfl⟩ := hab
    simp
  · simp only [top_le_iff, ENNReal.coe_ne_top, iff_false, not_le]
    rw [← NNReal.coe_lt_coe, NNReal.coe_add, NNReal.coe_mul]
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast not_lt.1 ha
    have hs' : (0 : ℝ) < s := by exact_mod_cast hs
    rcases ha'.lt_or_eq with ha1 | ha1
    · nlinarith [b.coe_nonneg]
    · have hb : b ≠ 0 := fun hb => hab ⟨by exact_mod_cast ha1.symm, hb⟩
      have hb' : (0 : ℝ) < b := by exact_mod_cast pos_iff_ne_zero.2 hb
      rw [← ha1]
      linarith

/-- **The threshold formula.**  The threshold of `y ↦ min cap (shift + slope * y)` is the minimum
of the cap and the threshold of the unclamped line. -/
theorem threshold_apply (f : UpperClampedLine) :
    threshold f.apply = min f.cap (lineThreshold f.slope f.shift) := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun t ht => ?_)
    (le_sInf fun t ⟨ht0, hft⟩ => ?_)
  · refine threshold_le (zero_le.trans_lt ht) ?_
    rcases min_lt_iff.1 ht with hcap | hline
    · exact (min_le_left _ _).trans hcap.le
    · refine (min_le_right _ _).trans ?_
      rcases eq_or_ne t ∞ with rfl | htop
      · exact le_top
      · lift t to ℝ≥0 using htop
        exact (line_le_iff (by exact_mod_cast zero_le.trans_lt hline)).2 hline.le
  · rcases min_le_iff.1 hft with hcap | hline
    · exact (min_le_left _ _).trans hcap
    · refine (min_le_right _ _).trans ?_
      rcases eq_or_ne t ∞ with rfl | htop
      · exact le_top
      · lift t to ℝ≥0 using htop
        exact (line_le_iff (by exact_mod_cast ht0)).1 hline

/-- **Amplifying maps.**  The threshold of an upper-clamped affine map is `∞` exactly when the map
is uncapped and its slope exceeds `1`, or equals `1` with a positive shift. -/
theorem threshold_apply_eq_top_iff (f : UpperClampedLine) :
    threshold f.apply = ∞ ↔ f.cap = ∞ ∧ (1 < f.slope ∨ f.slope = 1 ∧ 0 < f.shift) := by
  rw [threshold_apply, min_eq_top]
  refine and_congr_right fun _ => ?_
  unfold lineThreshold
  split_ifs with ha hab
  · simp only [ENNReal.coe_ne_top, false_iff, not_or, not_and, not_lt]
    exact ⟨ha.le, fun h => absurd h ha.ne⟩
  · simp only [ENNReal.zero_ne_top, false_iff, not_or, not_and, not_lt]
    exact ⟨hab.1.le, fun _ => hab.2.le⟩
  · simp only [true_iff]
    rcases (not_lt.1 ha).lt_or_eq with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1.symm, pos_iff_ne_zero.2 fun h0 => hab ⟨h1.symm, h0⟩⟩

end UpperClampedLine

end Maths

end
