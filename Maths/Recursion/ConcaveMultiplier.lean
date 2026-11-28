/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Recursion.ConcaveCrossing
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multipliers at fixed points of concave maps

Let `f` be concave on `[0, ∞)` with a positive fixed point `p`.  The chord of `f` from `0` to `p`
has slope `1 - f 0 / p`, and a left derivative of a concave map at the right end of a chord is at
most the slope of the chord.  So a left derivative `f'` of `f` at `p`, the *multiplier* of the
fixed point, satisfies `f' ≤ 1 - f 0 / p`, and `f' ≤ 1` when `0 ≤ f 0`.  If `0 ≤ f 0`, equality
`f' = 1` holds exactly when `f` is the identity on `[0, p]`: the chord from `0` to `p` lies below
`f` and the tangent at `p` above it, and both are then the diagonal.  A multiplier below `1` at a
positive fixed point therefore excludes the identity below it.

For a nonnegative Möbius map `x ↦ (a x + b) / (c x + d)` the derivative is
`det / (c x + d) ^ 2`, and at a positive fixed point `p` the defect of the bound is
`c p det / (d (c p + d) ^ 2)`.  The bound is attained only by affine maps, `c = 0`, and constant
maps, `det = 0`, and the multiplier equals `1` only for positive multiples of the identity
matrix.  At the fixed point `0` of a map fixing `0`, the multiplier is the ratio `a / d` of the
diagonal entries.

## Main results

* `Maths.ConcaveCrossing.le_one_sub_div_of_hasDerivWithinAt_Iio` and
  `Maths.ConcaveCrossing.le_one_sub_div_of_hasDerivAt`: the **multiplier bound** for a left
  derivative, and for a derivative, at a positive fixed point of a concave map.
* `Maths.ConcaveCrossing.le_one_of_hasDerivWithinAt_Iio`: the multiplier is at most `1` when
  `0 ≤ f 0`.
* `Maths.ConcaveCrossing.eqOn_id_of_hasDerivWithinAt_Iio`,
  `Maths.ConcaveCrossing.eq_one_of_hasDerivWithinAt_Iio_of_eqOn_id`,
  `Maths.ConcaveCrossing.hasDerivWithinAt_Iio_eq_one_iff`, and
  `Maths.ConcaveCrossing.deriv_eq_one_iff_eqOn_id`: **equality in the multiplier bound**, the
  derivative is `1` exactly when the map is the identity below the fixed point.
* `Maths.ConcaveCrossing.hasDerivAt_mobius` and
  `Maths.ConcaveCrossing.IsNonnegMobius.deriv_mobius`: the derivative of a linear-fractional map.
* `Maths.ConcaveCrossing.IsNonnegMobius.one_sub_sub_deriv_mobius` and
  `Maths.ConcaveCrossing.IsNonnegMobius.deriv_mobius_eq_one_sub_iff`: the exact defect of the
  multiplier bound for a nonnegative Möbius map, which vanishes only for affine or constant
  maps.
* `Maths.ConcaveCrossing.IsNonnegMobius.deriv_mobius_le`,
  `Maths.ConcaveCrossing.IsNonnegMobius.deriv_mobius_le_one`, and
  `Maths.ConcaveCrossing.IsNonnegMobius.deriv_mobius_eq_one_iff`: the multiplier bound for
  nonnegative Möbius maps, with derivative `1` only for positive multiples of the identity
  matrix.
* `Maths.ConcaveCrossing.IsNonnegMobius.deriv_mobius_zero`: the derivative at `0` of a map
  fixing `0` is the ratio of the diagonal entries.

## Tags

multiplier, derivative at a fixed point, linear stability, concave map, chord slope, Möbius
transformation, linear-fractional map
-/

@[expose] public section

noncomputable section

namespace Maths.ConcaveCrossing

open Set

/-! ### Concave maps -/

section Concave

variable {f : ℝ → ℝ} {p f' : ℝ}

/-- **Multiplier bound for a left derivative.**  Let `f` be concave on `[0, ∞)` with a positive
fixed point `p` and left derivative `f'` at `p`.  Then `f' ≤ 1 - f 0 / p`: the chord of `f` from
`0` to `p` has slope `1 - f 0 / p`, and a left derivative of a concave map at the right end of a
chord is at most the slope of the chord. -/
theorem le_one_sub_div_of_hasDerivWithinAt_Iio (hf : ConcaveOn ℝ (Ici 0) f) (hp : 0 < p)
    (hfixed : f p = p) (hderiv : HasDerivWithinAt f f' (Iio p) p) : f' ≤ 1 - f 0 / p := by
  have h := hf.le_slope_of_hasDerivWithinAt_Iio (mem_Ici.2 le_rfl) (mem_Ici.2 hp.le) hp hderiv
  rwa [slope_def_field, hfixed, sub_zero, sub_div, div_self hp.ne'] at h

/-- **Multiplier bound for concave maps.**  Let `f` be concave on `[0, ∞)` with a positive fixed
point `p` and derivative `f'` at `p`.  Then `f' ≤ 1 - f 0 / p`: the chord of `f` from `0` to `p`
has slope `1 - f 0 / p`, and the derivative of a concave map at the right end of a chord is at
most the slope of the chord. -/
theorem le_one_sub_div_of_hasDerivAt {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ici 0) f) {p f' : ℝ}
    (hp : 0 < p) (hfixed : f p = p) (hderiv : HasDerivAt f f' p) : f' ≤ 1 - f 0 / p := by
  have h := hf.le_slope_of_hasDerivAt (mem_Ici.2 le_rfl) (mem_Ici.2 hp.le) hp hderiv
  rwa [slope_def_field, hfixed, sub_zero, sub_div, div_self hp.ne'] at h

/-- At a positive fixed point of a map concave on `[0, ∞)` and nonnegative at `0`, a left
derivative is at most `1`. -/
theorem le_one_of_hasDerivWithinAt_Iio (hf : ConcaveOn ℝ (Ici 0) f) (h0 : 0 ≤ f 0) (hp : 0 < p)
    (hfixed : f p = p) (hderiv : HasDerivWithinAt f f' (Iio p) p) : f' ≤ 1 :=
  (le_one_sub_div_of_hasDerivWithinAt_Iio hf hp hfixed hderiv).trans
    (sub_le_self _ (div_nonneg h0 hp.le))

/-- **Multiplier `1` forces the identity.**  Let `f` be concave on `[0, ∞)` with `0 ≤ f 0` and a
positive fixed point `p`.  If `f` has a left derivative `f' ≥ 1` at `p`, then `f` is the identity
on `[0, p]`: the chord from `0` to `p` lies below `f` and the tangent at `p` above it, and both
are the diagonal. -/
theorem eqOn_id_of_hasDerivWithinAt_Iio (hf : ConcaveOn ℝ (Ici 0) f) (h0 : 0 ≤ f 0)
    (hp : 0 < p) (hfixed : f p = p) (hderiv : HasDerivWithinAt f f' (Iio p) p)
    (hone : 1 ≤ f') : EqOn f id (Icc 0 p) := by
  intro x hx
  refine le_antisymm ?_ (le_apply_of_mem_Icc hf h0 hfixed.ge hx)
  rcases hx.2.lt_or_eq with hxp | rfl
  · have h := hf.le_slope_of_hasDerivWithinAt_Iio (mem_Ici.2 hx.1) (mem_Ici.2 hp.le) hxp hderiv
    rw [slope_def_field, hfixed] at h
    have hpos : 0 < p - x := sub_pos.2 hxp
    have hle := (le_div_iff₀ hpos).1 (hone.trans h)
    change f x ≤ x
    linarith
  · exact hfixed.le

/-- A map that is the identity on `[0, p]`, with `0 < p`, has left derivative `1` at `p`. -/
theorem eq_one_of_hasDerivWithinAt_Iio_of_eqOn_id (hp : 0 < p) (hid : EqOn f id (Icc 0 p))
    (hderiv : HasDerivWithinAt f f' (Iio p) p) : f' = 1 := by
  have hev : f =ᶠ[nhdsWithin p (Iio p)] id :=
    Filter.eventually_of_mem (Ioo_mem_nhdsLT hp) fun x hx => hid ⟨hx.1.le, hx.2.le⟩
  have hone : HasDerivWithinAt f 1 (Iio p) p :=
    (hasDerivWithinAt_id p (Iio p)).congr_of_eventuallyEq hev (hid ⟨hp.le, le_rfl⟩)
  exact (uniqueDiffWithinAt_Iio p).eq_deriv _ hderiv hone

/-- **Equality in the multiplier bound.**  At a positive fixed point `p` of a map `f` concave on
`[0, ∞)` with `0 ≤ f 0`, a left derivative of `f` equals `1` exactly when `f` is the identity on
`[0, p]`. -/
theorem hasDerivWithinAt_Iio_eq_one_iff (hf : ConcaveOn ℝ (Ici 0) f) (h0 : 0 ≤ f 0)
    (hp : 0 < p) (hfixed : f p = p) (hderiv : HasDerivWithinAt f f' (Iio p) p) :
    f' = 1 ↔ EqOn f id (Icc 0 p) :=
  ⟨fun hone => eqOn_id_of_hasDerivWithinAt_Iio hf h0 hp hfixed hderiv hone.ge,
    fun hid => eq_one_of_hasDerivWithinAt_Iio_of_eqOn_id hp hid hderiv⟩

/-- **Equality in the multiplier bound, for differentiable maps.**  At a positive fixed point `p`
of a map `f` concave on `[0, ∞)` with `0 ≤ f 0` and differentiable at `p`, the derivative is at
most `1`, and it equals `1` exactly when `f` is the identity on `[0, p]`.  For a nonnegative
Möbius map this is `Maths.ConcaveCrossing.IsNonnegMobius.deriv_mobius_eq_one_iff`. -/
theorem deriv_eq_one_iff_eqOn_id (hf : ConcaveOn ℝ (Ici 0) f) (h0 : 0 ≤ f 0) (hp : 0 < p)
    (hfixed : f p = p) (hdiff : DifferentiableAt ℝ f p) :
    deriv f p = 1 ↔ EqOn f id (Icc 0 p) :=
  hasDerivWithinAt_Iio_eq_one_iff hf h0 hp hfixed hdiff.hasDerivAt.hasDerivWithinAt

end Concave

/-! ### Nonnegative Möbius maps -/

/-- The derivative of a linear-fractional map: wherever its denominator does not vanish,
`mobius M` has derivative `det M / (M 1 0 * x + M 1 1) ^ 2`. -/
theorem hasDerivAt_mobius (M : Matrix (Fin 2) (Fin 2) ℝ) {x : ℝ}
    (hx : M 1 0 * x + M 1 1 ≠ 0) :
    HasDerivAt (mobius M) (M.det / (M 1 0 * x + M 1 1) ^ 2) x := by
  have hnum : HasDerivAt (fun y => M 0 0 * y + M 0 1) (M 0 0) x := by
    simpa using ((hasDerivAt_id x).const_mul (M 0 0)).add_const (M 0 1)
  have hden : HasDerivAt (fun y => M 1 0 * y + M 1 1) (M 1 0) x := by
    simpa using ((hasDerivAt_id x).const_mul (M 1 0)).add_const (M 1 1)
  exact (hnum.div hden hx).congr_deriv (by rw [Matrix.det_fin_two]; ring)

namespace IsNonnegMobius

variable {M : Matrix (Fin 2) (Fin 2) ℝ}

/-- The derivative of a nonnegative Möbius map on `[0, ∞)`. -/
theorem deriv_mobius (hM : IsNonnegMobius M) {x : ℝ} (hx : 0 ≤ x) :
    deriv (mobius M) x = M.det / (M 1 0 * x + M 1 1) ^ 2 :=
  (hasDerivAt_mobius M (hM.denom_pos hx).ne').deriv

/-- The fixed-point equation of a linear-fractional map at a point of positive denominator. -/
private theorem mobius_eq_self_iff' (hM : IsNonnegMobius M) {p : ℝ} (hp : 0 ≤ p) :
    mobius M p = p ↔ M 0 0 * p + M 0 1 = p * (M 1 0 * p + M 1 1) := by
  rw [mobius, div_eq_iff (hM.denom_pos hp).ne']

/-- **The defect of the multiplier bound.**  At a positive fixed point `p` of a nonnegative
Möbius map, `1 - f 0 / p - f' p = c p det / (d (c p + d) ^ 2)`. -/
theorem one_sub_sub_deriv_mobius (hM : IsNonnegMobius M) {p : ℝ} (hp : 0 < p)
    (hfixed : mobius M p = p) :
    1 - mobius M 0 / p - deriv (mobius M) p =
      M 1 0 * p * M.det / (M 1 1 * (M 1 0 * p + M 1 1) ^ 2) := by
  have hD := hM.denom_pos hp.le
  have hd := hM.pos_11
  have hfix := (hM.mobius_eq_self_iff' hp.le).1 hfixed
  rw [hM.deriv_mobius hp.le, Matrix.det_fin_two]
  simp only [mobius, mul_zero, zero_add]
  generalize hDdef : M 1 0 * p + M 1 1 = D at hD hfix ⊢
  field_simp
  linear_combination (-(M 1 1) * (M 1 1 + M 1 0 * p)) * hfix +
    (M 0 1 * (D + M 1 1 + M 1 0 * p) - M 1 1 * p * D) * hDdef

/-- **Multiplier bound.**  At a positive fixed point `p` of a nonnegative Möbius map, the
derivative is at most `1 - f 0 / p`. -/
theorem deriv_mobius_le (hM : IsNonnegMobius M) {p : ℝ} (hp : 0 < p)
    (hfixed : mobius M p = p) : deriv (mobius M) p ≤ 1 - mobius M 0 / p :=
  le_one_sub_div_of_hasDerivAt hM.concaveOn hp hfixed
    (hasDerivAt_mobius M (hM.denom_pos hp.le).ne').differentiableAt.hasDerivAt

/-- **Equality in the bound `1 - f 0 / p`.**  At a positive fixed point `p` of a nonnegative
Möbius map, the derivative equals `1 - f 0 / p` exactly when the map is affine, `c = 0`, or
constant, `det = 0`. -/
theorem deriv_mobius_eq_one_sub_iff (hM : IsNonnegMobius M) {p : ℝ} (hp : 0 < p)
    (hfixed : mobius M p = p) :
    deriv (mobius M) p = 1 - mobius M 0 / p ↔ M 1 0 = 0 ∨ M.det = 0 := by
  rw [eq_comm, ← sub_eq_zero, hM.one_sub_sub_deriv_mobius hp hfixed, div_eq_zero_iff,
    mul_eq_zero, mul_eq_zero, or_iff_left (mul_ne_zero hM.pos_11.ne'
      (pow_ne_zero 2 (hM.denom_pos hp.le).ne')), or_iff_left hp.ne']

/-- At a positive fixed point of a nonnegative Möbius map, the derivative is at most `1`. -/
theorem deriv_mobius_le_one (hM : IsNonnegMobius M) {p : ℝ} (hp : 0 < p)
    (hfixed : mobius M p = p) : deriv (mobius M) p ≤ 1 :=
  (hM.deriv_mobius_le hp hfixed).trans
    (sub_le_self _ (div_nonneg (hM.mapsTo (mem_Ici.2 le_rfl)) hp.le))

/-- **Equality in the multiplier bound.**  At a positive fixed point of a nonnegative Möbius
map, the derivative is `1` exactly when the matrix is a positive multiple of the identity
matrix. -/
theorem deriv_mobius_eq_one_iff (hM : IsNonnegMobius M) {p : ℝ} (hp : 0 < p)
    (hfixed : mobius M p = p) :
    deriv (mobius M) p = 1 ↔ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 = M 1 1 := by
  have hD := hM.denom_pos hp.le
  have hd := hM.pos_11
  have hfix := (hM.mobius_eq_self_iff' hp.le).1 hfixed
  constructor
  · intro hone
    have hle := hM.deriv_mobius_le hp hfixed
    rw [hone] at hle
    simp only [mobius, mul_zero, zero_add] at hle
    have hb : M 0 1 = 0 := by
      refine le_antisymm (not_lt.1 fun hpos => ?_) hM.nonneg_01
      have := div_pos (div_pos hpos hd) hp
      linarith
    rw [hM.deriv_mobius hp.le, Matrix.det_fin_two, div_eq_one_iff_eq (pow_pos hD 2).ne', hb,
      zero_mul, sub_zero] at hone
    rw [hb, add_zero] at hfix
    have ha : M 0 0 = M 1 0 * p + M 1 1 := mul_right_cancel₀ hp.ne' (by linarith)
    rw [ha] at hone
    have hc : (M 1 0 * p + M 1 1) * (M 1 0 * p) = 0 := by linear_combination (-1 : ℝ) * hone
    have hc' : M 1 0 = 0 :=
      (mul_eq_zero.1 ((mul_eq_zero.1 hc).resolve_left hD.ne')).resolve_right hp.ne'
    exact ⟨hb, hc', by rw [ha, hc', zero_mul, zero_add]⟩
  · rintro ⟨hb, hc, ha⟩
    have hne : (0 * p + M 1 1) ^ 2 ≠ 0 := by
      rw [zero_mul, zero_add]
      exact pow_ne_zero 2 hd.ne'
    rw [hM.deriv_mobius hp.le, Matrix.det_fin_two, hb, hc, ha, div_eq_one_iff_eq hne]
    ring

/-- At `0`, a nonnegative Möbius map fixing `0` has derivative `M 0 0 / M 1 1`, the ratio of the
diagonal entries. -/
theorem deriv_mobius_zero (hM : IsNonnegMobius M) (h01 : M 0 1 = 0) :
    deriv (mobius M) 0 = M 0 0 / M 1 1 := by
  have hd := hM.pos_11
  rw [hM.deriv_mobius le_rfl, Matrix.det_fin_two, h01, mul_zero, zero_add, zero_mul, sub_zero]
  field_simp

end IsNonnegMobius

end Maths.ConcaveCrossing
