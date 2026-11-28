/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Recursion.ConcaveCrossing
public import Mathlib.LinearAlgebra.Matrix.Adjugate

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conjugation of Möbius maps to normal form

A linear-fractional map `x ↦ (a * x + b) / (c * x + d)` is the map `Maths.ConcaveCrossing.mobius`
of its matrix, and composition is matrix multiplication wherever the denominators do not vanish
(`Maths.ConcaveCrossing.mobius_mul`). Scaling the matrix by a nonzero factor leaves the map
unchanged (`Maths.ConcaveCrossing.mobius_smul`), and the map of the adjugate inverts the map of
an invertible matrix (`Maths.ConcaveCrossing.mobius_adjugate_mobius`,
`Maths.ConcaveCrossing.mobius_mobius_adjugate`). So the conjugate `ψ⁻¹ ∘ T ∘ φ` of a Möbius map
`T` by Möbius bijections `φ`, `ψ` is the Möbius map of `adjugate Ψ * A * Φ`
(`Maths.ConcaveCrossing.mobius_mul_mul`).

The normal form: a composite `S` of three Möbius maps whose denominators do not vanish on
`[0, ∞)`, with `0 ≤ S 0 ≤ S 1`, is after a choice of sign a nonnegative Möbius map
(`Maths.ConcaveCrossing.isNonnegMobius_or_neg_of_denom_ne_zero`). Here a nonnegative Möbius map
has `a, b, c ≥ 0`, `d > 0` and `a * d - b * c ≥ 0`. For a bounded interval `[l, h)` the chart
`y ↦ (h * y + l) / (y + 1)` is an increasing Möbius bijection from `[0, ∞)` onto `[l, h)`, and a
nondecreasing Möbius map of `[l_u, h_u)` into `[l_v, h_v)` conjugates to a nonnegative Möbius map
of `[0, ∞)` (`Maths.ConcaveCrossing.isNonnegMobius_conj_intervalChart`). A nondecreasing Möbius
map of `[l_u, h_u)` into the closed interval `[l_v, h_v]` either avoids `h_v` or is the constant
`h_v` (`Maths.ConcaveCrossing.mapsTo_Ico_or_eqOn_const`); in the chart the constant `h_v` is the
point at infinity, which this real-valued statement leaves out. For example `x ↦ x / (2 - x)`
on `[0, 1)` conjugates to `y ↦ y / 2` (`Maths.ConcaveCrossing.conj_example`).

In normal form the fixed points are read off the matrix: with `b = 0 < c` and `d ≤ a` they are
`0` and `(a - d) / c`
(`Maths.ConcaveCrossing.IsNonnegMobius.fixedPoints_eq_of_upperRight_eq_zero`), and with
`b = c = 0` every point is fixed when `a = d` and only `0` otherwise
(`Maths.ConcaveCrossing.IsNonnegMobius.mobius_eq_self_iff_of_affine`).

## Main definitions

* `Maths.ConcaveCrossing.intervalChart` - the matrix of `y ↦ (h * y + l) / (y + 1)`.

## Main results

* `Maths.ConcaveCrossing.mobius_smul`, `Maths.ConcaveCrossing.mobius_neg` - scaling invariance.
* `Maths.ConcaveCrossing.mobius_sub_mobius` - the difference of two values through the
  determinant.
* `Maths.ConcaveCrossing.denom_mul` - the denominator of a product.
* `Maths.ConcaveCrossing.mobius_adjugate_mobius`, `Maths.ConcaveCrossing.mobius_mobius_adjugate`
  - the adjugate inverts.
* `Maths.ConcaveCrossing.mobius_mul_mul` - a conjugate is the map of the product matrix.
* `Maths.ConcaveCrossing.monotoneOn_mobius_of_denom_pos` - a nonnegative determinant makes the
  map nondecreasing where the denominator is positive.
* `Maths.ConcaveCrossing.isNonnegMobius_or_neg_of_denom_ne_zero` - the normal form.
* `Maths.ConcaveCrossing.isNonnegMobius_conj` - a nondecreasing conjugate is in normal form.
* `Maths.ConcaveCrossing.isNonnegMobius_conj_intervalChart`,
  `Maths.ConcaveCrossing.mobius_conj_intervalChart` - the normal form on bounded intervals.
* `Maths.ConcaveCrossing.mapsTo_Ico_or_eqOn_const` - the excluded case is a constant map.
* `Maths.ConcaveCrossing.conj_example` - `x / (2 - x)` on `[0, 1)` becomes `y / 2`.
* `Maths.ConcaveCrossing.IsNonnegMobius.fixedPoints_eq_of_upperRight_eq_zero`,
  `Maths.ConcaveCrossing.IsNonnegMobius.mobius_eq_self_iff_of_affine` - fixed points in normal
  form.

## Tags

Möbius transformation, linear-fractional map, conjugation, normal form, chart, adjugate
-/

@[expose] public section

noncomputable section

namespace Maths.ConcaveCrossing

open Set Matrix

/-! ## Algebra of the linear-fractional map -/

/-- Scaling the matrix by a nonzero factor leaves the linear-fractional map unchanged. -/
theorem mobius_smul (M : Matrix (Fin 2) (Fin 2) ℝ) {r : ℝ} (hr : r ≠ 0) (x : ℝ) :
    mobius (r • M) x = mobius M x := by
  simp only [mobius, Matrix.smul_apply, smul_eq_mul]
  rw [show r * M 0 0 * x + r * M 0 1 = r * (M 0 0 * x + M 0 1) by ring,
    show r * M 1 0 * x + r * M 1 1 = r * (M 1 0 * x + M 1 1) by ring]
  exact mul_div_mul_left _ _ hr

/-- Negating the matrix leaves the linear-fractional map unchanged. -/
theorem mobius_neg (M : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) : mobius (-M) x = mobius M x := by
  rw [← neg_one_smul ℝ M, mobius_smul M (by norm_num)]

/-- The difference of two values of a linear-fractional map is the determinant times the
difference of the arguments, over the product of the denominators. -/
theorem mobius_sub_mobius (M : Matrix (Fin 2) (Fin 2) ℝ) {x y : ℝ}
    (hx : M 1 0 * x + M 1 1 ≠ 0) (hy : M 1 0 * y + M 1 1 ≠ 0) :
    mobius M y - mobius M x =
      M.det * (y - x) / ((M 1 0 * y + M 1 1) * (M 1 0 * x + M 1 1)) := by
  rw [mobius, mobius, div_sub_div _ _ hy hx, det_fin_two]
  congr 1
  ring

/-- The denominator of a product matrix factors through the inner map. -/
theorem denom_mul (B C : Matrix (Fin 2) (Fin 2) ℝ) {x : ℝ} (hx : C 1 0 * x + C 1 1 ≠ 0) :
    (B * C) 1 0 * x + (B * C) 1 1 =
      (C 1 0 * x + C 1 1) * (B 1 0 * mobius C x + B 1 1) := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two, mobius]
  field_simp
  ring

/-- The map of the adjugate inverts the map of an invertible matrix. -/
theorem mobius_adjugate_mobius {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det ≠ 0) {x : ℝ}
    (hx : M 1 0 * x + M 1 1 ≠ 0) : mobius (adjugate M) (mobius M x) = x := by
  rw [← mobius_mul _ _ hx, adjugate_mul, mobius_smul _ hM, mobius_one]

/-- The map of an invertible matrix inverts the map of its adjugate. -/
theorem mobius_mobius_adjugate {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det ≠ 0) {x : ℝ}
    (hx : adjugate M 1 0 * x + adjugate M 1 1 ≠ 0) : mobius M (mobius (adjugate M) x) = x := by
  rw [← mobius_mul _ _ hx, mul_adjugate, mobius_smul _ hM, mobius_one]

/-- **Conjugation.** The composite `mobius B ∘ mobius A ∘ mobius Q` is the map of
`B * A * Q`, wherever the inner denominators do not vanish. With `B = adjugate P` the left
factor is the inverse of `mobius P`, so a conjugate of a Möbius map by Möbius bijections is a
Möbius map. -/
theorem mobius_mul_mul (B A Q : Matrix (Fin 2) (Fin 2) ℝ) {x : ℝ}
    (hQ : Q 1 0 * x + Q 1 1 ≠ 0) (hA : A 1 0 * mobius Q x + A 1 1 ≠ 0) :
    mobius (B * A * Q) x = mobius B (mobius A (mobius Q x)) := by
  rw [mobius_mul _ _ hQ, mobius_mul _ _ hA]

/-- A linear-fractional map with nonnegative determinant is nondecreasing on a set where its
denominator is positive. -/
theorem monotoneOn_mobius_of_denom_pos {M : Matrix (Fin 2) (Fin 2) ℝ} {s : Set ℝ}
    (hden : ∀ x ∈ s, 0 < M 1 0 * x + M 1 1) (hdet : 0 ≤ M.det) : MonotoneOn (mobius M) s := by
  intro x hx y hy hxy
  have h := mobius_sub_mobius M (hden x hx).ne' (hden y hy).ne'
  have : 0 ≤ M.det * (y - x) / ((M 1 0 * y + M 1 1) * (M 1 0 * x + M 1 1)) :=
    div_nonneg (mul_nonneg hdet (sub_nonneg.2 hxy)) (mul_pos (hden y hy) (hden x hx)).le
  linarith

/-! ## The normal form -/

/-- The normal form with a positive lower right entry. -/
private theorem isNonnegMobius_of_denom_ne_zero {N : Matrix (Fin 2) (Fin 2) ℝ}
    (hden : ∀ y : ℝ, 0 ≤ y → N 1 0 * y + N 1 1 ≠ 0) (h0 : 0 ≤ mobius N 0)
    (h01 : mobius N 0 ≤ mobius N 1) (hd : 0 < N 1 1) : IsNonnegMobius N := by
  have hc : 0 ≤ N 1 0 := by
    refine le_of_not_gt fun hc => ?_
    have hc0 : N 1 0 ≠ 0 := hc.ne
    refine hden (-N 1 1 / N 1 0) (div_nonneg_of_nonpos (by linarith) hc.le) ?_
    field_simp
    ring
  have hb : 0 ≤ N 0 1 := by
    simp only [mobius, mul_zero, zero_add] at h0
    simpa using (le_div_iff₀ hd).1 h0
  have hden1 : 0 < N 1 0 * 1 + N 1 1 := by linarith
  have hdet : 0 ≤ N.det := by
    have h := mobius_sub_mobius N (x := 0) (y := 1) (by simpa using hd.ne') hden1.ne'
    have hpos : 0 < (N 1 0 * 1 + N 1 1) * (N 1 0 * 0 + N 1 1) := by
      rw [mul_zero, zero_add]
      positivity
    have : 0 ≤ N.det * (1 - 0) / ((N 1 0 * 1 + N 1 1) * (N 1 0 * 0 + N 1 1)) := by linarith
    rw [sub_zero, mul_one] at this
    simpa using (le_div_iff₀ hpos).1 this
  have hdet' : 0 ≤ N 0 0 * N 1 1 - N 0 1 * N 1 0 := by rwa [det_fin_two] at hdet
  refine ⟨le_of_not_gt fun ha => ?_, hb, hc, hd, hdet⟩
  nlinarith [mul_nonneg hb hc, mul_neg_of_neg_of_pos ha hd]

/-- **Normal form.** A linear-fractional map whose denominator does not vanish on `[0, ∞)` and
which satisfies `0 ≤ S 0 ≤ S 1` is a nonnegative Möbius map after a choice of sign of its
matrix. -/
theorem isNonnegMobius_or_neg_of_denom_ne_zero {N : Matrix (Fin 2) (Fin 2) ℝ}
    (hden : ∀ y : ℝ, 0 ≤ y → N 1 0 * y + N 1 1 ≠ 0) (h0 : 0 ≤ mobius N 0)
    (h01 : mobius N 0 ≤ mobius N 1) : IsNonnegMobius N ∨ IsNonnegMobius (-N) := by
  have hd : N 1 1 ≠ 0 := by simpa using hden 0 le_rfl
  rcases hd.lt_or_gt with hd | hd
  · refine Or.inr (isNonnegMobius_of_denom_ne_zero (fun y hy => ?_) ?_ ?_ ?_)
    · simp only [Matrix.neg_apply]
      intro h
      exact hden y hy (by linarith)
    · rwa [mobius_neg]
    · rwa [mobius_neg, mobius_neg]
    · simpa using hd
  · exact Or.inl (isNonnegMobius_of_denom_ne_zero hden h0 h01 hd)

/-- **Conjugates in normal form.** Let `mobius Q` map `[0, ∞)` monotonically into `I`, let
`mobius A` map `I` monotonically into `J`, and let `mobius B` be nondecreasing and nonnegative
on `J`, all with nonvanishing denominators. Then `B * A * Q` is a nonnegative Möbius matrix
after a choice of sign. -/
theorem isNonnegMobius_conj {A B Q : Matrix (Fin 2) (Fin 2) ℝ} {I J : Set ℝ}
    (hQden : ∀ y : ℝ, 0 ≤ y → Q 1 0 * y + Q 1 1 ≠ 0) (hQmaps : MapsTo (mobius Q) (Ici 0) I)
    (hQmono : MonotoneOn (mobius Q) (Ici 0)) (hAden : ∀ x ∈ I, A 1 0 * x + A 1 1 ≠ 0)
    (hAmaps : MapsTo (mobius A) I J) (hAmono : MonotoneOn (mobius A) I)
    (hBden : ∀ x ∈ J, B 1 0 * x + B 1 1 ≠ 0) (hBnonneg : ∀ x ∈ J, 0 ≤ mobius B x)
    (hBmono : MonotoneOn (mobius B) J) :
    IsNonnegMobius (B * A * Q) ∨ IsNonnegMobius (-(B * A * Q)) := by
  have hI : ∀ y : ℝ, 0 ≤ y → mobius Q y ∈ I := fun y hy => hQmaps (mem_Ici.2 hy)
  have hJ : ∀ y : ℝ, 0 ≤ y → mobius A (mobius Q y) ∈ J := fun y hy => hAmaps (hI y hy)
  have heq : ∀ y : ℝ, 0 ≤ y → mobius (B * A * Q) y = mobius B (mobius A (mobius Q y)) :=
    fun y hy => mobius_mul_mul B A Q (hQden y hy) (hAden _ (hI y hy))
  refine isNonnegMobius_or_neg_of_denom_ne_zero (fun y hy => ?_) ?_ ?_
  · rw [denom_mul _ _ (hQden y hy), denom_mul _ _ (hAden _ (hI y hy))]
    exact mul_ne_zero (hQden y hy) (mul_ne_zero (hAden _ (hI y hy)) (hBden _ (hJ y hy)))
  · rw [heq 0 le_rfl]
    exact hBnonneg _ (hJ 0 le_rfl)
  · rw [heq 0 le_rfl, heq 1 zero_le_one]
    have h01 : mobius Q 0 ≤ mobius Q 1 :=
      hQmono (mem_Ici.2 le_rfl) (mem_Ici.2 zero_le_one) zero_le_one
    exact hBmono (hJ 0 le_rfl) (hJ 1 zero_le_one)
      (hAmono (hI 0 le_rfl) (hI 1 zero_le_one) h01)

/-! ## Bounded intervals -/

/-- The matrix of the chart `y ↦ (h * y + l) / (y + 1)`, an increasing bijection from `[0, ∞)`
onto `[l, h)` when `l < h`. -/
def intervalChart (l h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![h, l; 1, 1]

/-- The chart in coordinates. -/
theorem mobius_intervalChart (l h y : ℝ) :
    mobius (intervalChart l h) y = (h * y + l) / (y + 1) := by
  simp [mobius, intervalChart]

/-- The adjugate of the chart, the matrix of `x ↦ (x - l) / (h - x)`. -/
theorem adjugate_intervalChart (l h : ℝ) : adjugate (intervalChart l h) = !![1, -l; -1, h] := by
  rw [intervalChart, adjugate_fin_two_of]

/-- The inverse chart in coordinates. -/
theorem mobius_adjugate_intervalChart (l h x : ℝ) :
    mobius (adjugate (intervalChart l h)) x = (x - l) / (h - x) := by
  rw [adjugate_intervalChart]
  simp only [mobius, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one]
  congr 1 <;> ring

/-- The determinant of the chart is `h - l`. -/
theorem det_intervalChart (l h : ℝ) : (intervalChart l h).det = h - l := by
  simp [intervalChart, det_fin_two]

/-- The denominator of the chart is positive on `[0, ∞)`. -/
theorem denom_intervalChart_pos (l h : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    0 < intervalChart l h 1 0 * y + intervalChart l h 1 1 := by
  simp only [intervalChart, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one]
  linarith

/-- The denominator of the inverse chart is positive below `h`. -/
theorem denom_adjugate_intervalChart_pos (l h : ℝ) {x : ℝ} (hx : x < h) :
    0 < adjugate (intervalChart l h) 1 0 * x + adjugate (intervalChart l h) 1 1 := by
  rw [adjugate_intervalChart]
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  linarith

/-- The chart maps `[0, ∞)` into `[l, h)`. -/
theorem mapsTo_mobius_intervalChart {l h : ℝ} (hlh : l < h) :
    MapsTo (mobius (intervalChart l h)) (Ici 0) (Ico l h) := by
  intro y (hy : 0 ≤ y)
  rw [mobius_intervalChart]
  have hy1 : 0 < y + 1 := by linarith
  refine ⟨(le_div_iff₀ hy1).2 (by nlinarith), (div_lt_iff₀ hy1).2 (by nlinarith)⟩

/-- The chart is nondecreasing on `[0, ∞)`. -/
theorem monotoneOn_mobius_intervalChart {l h : ℝ} (hlh : l ≤ h) :
    MonotoneOn (mobius (intervalChart l h)) (Ici 0) :=
  monotoneOn_mobius_of_denom_pos (fun _ hy => denom_intervalChart_pos l h hy)
    (by rw [det_intervalChart]; linarith)

/-- The inverse chart is nondecreasing on `[l, h)`. -/
theorem monotoneOn_mobius_adjugate_intervalChart {l h : ℝ} (hlh : l ≤ h) :
    MonotoneOn (mobius (adjugate (intervalChart l h))) (Ico l h) :=
  monotoneOn_mobius_of_denom_pos (fun _ hx => denom_adjugate_intervalChart_pos l h hx.2)
    (by rw [det_adjugate, det_intervalChart]; simp; linarith)

/-- The inverse chart inverts the chart on `[0, ∞)`. -/
theorem mobius_adjugate_intervalChart_mobius {l h : ℝ} (hlh : l < h) {y : ℝ} (hy : 0 ≤ y) :
    mobius (adjugate (intervalChart l h)) (mobius (intervalChart l h) y) = y :=
  mobius_adjugate_mobius (by rw [det_intervalChart]; linarith)
    (denom_intervalChart_pos l h hy).ne'

/-- The chart inverts the inverse chart on `[l, h)`. -/
theorem mobius_intervalChart_mobius_adjugate {l h : ℝ} (hlh : l < h) {x : ℝ} (hx : x < h) :
    mobius (intervalChart l h) (mobius (adjugate (intervalChart l h)) x) = x :=
  mobius_mobius_adjugate (by rw [det_intervalChart]; linarith)
    (denom_adjugate_intervalChart_pos l h hx).ne'

/-- **Conjugation on bounded intervals.** For `T = mobius A` with nonvanishing denominator on
`[l_u, h_u)` and values in `[l_v, h_v)`, the conjugate by the interval charts is the map of
`adjugate (intervalChart l_v h_v) * A * intervalChart l_u h_u` on `[0, ∞)`. -/
theorem mobius_conj_intervalChart {A : Matrix (Fin 2) (Fin 2) ℝ} {lu hu lv hv : ℝ}
    (hlhu : lu < hu) (hden : ∀ x ∈ Ico lu hu, A 1 0 * x + A 1 1 ≠ 0) {y : ℝ} (hy : 0 ≤ y) :
    mobius (adjugate (intervalChart lv hv) * A * intervalChart lu hu) y =
      mobius (adjugate (intervalChart lv hv)) (mobius A (mobius (intervalChart lu hu) y)) :=
  mobius_mul_mul _ _ _ (denom_intervalChart_pos lu hu hy).ne'
    (hden _ (mapsTo_mobius_intervalChart hlhu (mem_Ici.2 hy)))

/-- **Normal form on bounded intervals.** A nondecreasing Möbius map of `[l_u, h_u)` into
`[l_v, h_v)`, with nonvanishing denominator there, conjugates by the interval charts to a
nonnegative Möbius map of `[0, ∞)`, after a choice of sign of the matrix. -/
theorem isNonnegMobius_conj_intervalChart {A : Matrix (Fin 2) (Fin 2) ℝ} {lu hu lv hv : ℝ}
    (hlhu : lu < hu) (hlhv : lv < hv) (hden : ∀ x ∈ Ico lu hu, A 1 0 * x + A 1 1 ≠ 0)
    (hmaps : MapsTo (mobius A) (Ico lu hu) (Ico lv hv))
    (hmono : MonotoneOn (mobius A) (Ico lu hu)) :
    IsNonnegMobius (adjugate (intervalChart lv hv) * A * intervalChart lu hu) ∨
      IsNonnegMobius (-(adjugate (intervalChart lv hv) * A * intervalChart lu hu)) := by
  refine isNonnegMobius_conj (fun y hy => (denom_intervalChart_pos lu hu hy).ne')
    (mapsTo_mobius_intervalChart hlhu) (monotoneOn_mobius_intervalChart hlhu.le) hden hmaps
    hmono (fun x hx => (denom_adjugate_intervalChart_pos lv hv hx.2).ne') (fun x hx => ?_)
    (monotoneOn_mobius_adjugate_intervalChart hlhv.le)
  rw [mobius_adjugate_intervalChart]
  exact div_nonneg (sub_nonneg.2 hx.1) (sub_pos.2 hx.2).le

/-- **The excluded case is constant.** A nondecreasing Möbius map of `[l_u, h_u)` into the
closed interval `[l_v, h_v]`, with nonvanishing denominator, either maps into `[l_v, h_v)` or is
the constant `h_v`. In chart coordinates the constant `h_v` is the point at infinity. -/
theorem mapsTo_Ico_or_eqOn_const {A : Matrix (Fin 2) (Fin 2) ℝ} {lu hu lv hv : ℝ}
    (hden : ∀ x ∈ Ico lu hu, A 1 0 * x + A 1 1 ≠ 0)
    (hmaps : MapsTo (mobius A) (Ico lu hu) (Icc lv hv))
    (hmono : MonotoneOn (mobius A) (Ico lu hu)) :
    MapsTo (mobius A) (Ico lu hu) (Ico lv hv) ∨ EqOn (mobius A) (fun _ => hv) (Ico lu hu) := by
  by_cases hlt : ∀ x ∈ Ico lu hu, mobius A x < hv
  · exact Or.inl fun x hx => ⟨(hmaps hx).1, hlt x hx⟩
  simp only [not_forall, not_lt] at hlt
  obtain ⟨x₀, hx₀, hx₀v⟩ := hlt
  have hx₀v : mobius A x₀ = hv := le_antisymm (hmaps hx₀).2 hx₀v
  obtain ⟨x₁, hx₁def⟩ : ∃ x₁ : ℝ, x₁ = (x₀ + hu) / 2 := ⟨_, rfl⟩
  have hx₁ : x₁ ∈ Ico lu hu := ⟨by linarith [hx₀.1, hx₀.2], by linarith [hx₀.2]⟩
  have hx₀₁ : x₀ < x₁ := by linarith [hx₀.2]
  have hx₁v : mobius A x₁ = hv :=
    le_antisymm (hmaps hx₁).2 (hx₀v ▸ hmono hx₀ hx₁ hx₀₁.le)
  have hdet : A.det = 0 := by
    have h := mobius_sub_mobius A (hden x₀ hx₀) (hden x₁ hx₁)
    rw [hx₀v, hx₁v, sub_self, eq_comm, div_eq_zero_iff] at h
    rcases h with h | h
    · exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 hx₀₁.ne')
    · exact absurd h (mul_ne_zero (hden x₁ hx₁) (hden x₀ hx₀))
  refine Or.inr fun x hx => ?_
  have h := mobius_sub_mobius A (hden x₀ hx₀) (hden x hx)
  rw [hdet, zero_mul, zero_div, sub_eq_zero, hx₀v] at h
  exact h

/-- **Example.** The convex map `x ↦ x / (2 - x)` of `[0, 1)` into itself, of matrix
`!![1, 0; -1, 2]`, conjugates by the chart `y ↦ y / (y + 1)` to `y ↦ y / 2`, of matrix
`!![1, 0; 0, 2]`. -/
theorem conj_example :
    adjugate (intervalChart 0 1) * !![1, 0; -1, 2] * intervalChart 0 1 = !![1, 0; 0, 2] ∧
      ∀ x y : ℝ, mobius !![1, 0; -1, 2] x = x / (2 - x) ∧ mobius !![1, 0; 0, 2] y = y / 2 := by
  refine ⟨?_, fun x y => ⟨?_, ?_⟩⟩
  · rw [adjugate_intervalChart, intervalChart]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · simp only [mobius, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
      cons_val_fin_one]
    congr 1 <;> ring
  · simp [mobius]

/-! ## Fixed points in normal form -/

namespace IsNonnegMobius

variable {M : Matrix (Fin 2) (Fin 2) ℝ}

/-- **Fixed points through the origin.** A nonnegative Möbius map with `b = 0 < c` and
`d ≤ a` has exactly the fixed points `0` and `(a - d) / c` on `[0, ∞)`. -/
theorem fixedPoints_eq_of_upperRight_eq_zero (hM : IsNonnegMobius M) (h01 : M 0 1 = 0)
    (h10 : 0 < M 1 0) (hda : M 1 1 ≤ M 0 0) :
    {x : ℝ | 0 ≤ x ∧ mobius M x = x} = {0, (M 0 0 - M 1 1) / M 1 0} := by
  ext x
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hx, hfix⟩
    rw [mobius, div_eq_iff (hM.denom_pos hx).ne', h01, add_zero] at hfix
    have hprod : x * (M 1 0 * x + M 1 1 - M 0 0) = 0 := by linear_combination -hfix
    rcases mul_eq_zero.1 hprod with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      field_simp
      linarith
  · rintro (rfl | rfl)
    · simp [mobius, h01]
    · have hx : 0 ≤ (M 0 0 - M 1 1) / M 1 0 := div_nonneg (sub_nonneg.2 hda) h10.le
      refine ⟨hx, ?_⟩
      rw [mobius, div_eq_iff (hM.denom_pos hx).ne', h01, add_zero]
      field_simp
      ring

/-- **Fixed points of a linear map.** A nonnegative Möbius map with `b = c = 0`, the map
`x ↦ (a / d) * x`, fixes `x` exactly when `x = 0` or `a = d`. -/
theorem mobius_eq_self_iff_of_affine (hM : IsNonnegMobius M) (h01 : M 0 1 = 0)
    (h10 : M 1 0 = 0) (x : ℝ) : mobius M x = x ↔ x = 0 ∨ M 0 0 = M 1 1 := by
  rw [mobius, h01, h10, zero_mul, zero_add, add_zero, div_eq_iff hM.pos_11.ne']
  constructor
  · intro h
    have hprod : x * (M 0 0 - M 1 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 hprod with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.1 h)
  · rintro (rfl | h)
    · simp
    · rw [h, mul_comm]

end IsNonnegMobius

end Maths.ConcaveCrossing
