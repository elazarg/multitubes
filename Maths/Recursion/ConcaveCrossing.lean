/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Crossing and fixed points of concave maps on the half-line

A map `f` concave on `[0, ∞)` with `0 ≤ f 0` lies above every chord from the origin. Two order
consequences follow, and both are used to locate fixed points of composites without computing
them.

* **Initial positive set.** The set of positive `y` with `y < f y` is an initial segment of
  `(0, ∞)`: if `0 < y ≤ y'` and `y' < f y'`, then `y < f y`
  (`Maths.ConcaveCrossing.lt_apply_of_le_of_lt_apply`). Precomposed with a monotone map `P`, the
  inputs at which `P x < G (P x)` and `0 < P x` again form an initial segment
  (`Maths.ConcaveCrossing.lt_apply_comp_of_le`). Read with `P` a running composite `P_i` and
  `P_j = G ∘ P_i` the next one, the comparison `P_i x < P_j x` crosses at most once as `x`
  increases (`Maths.ConcaveCrossing.lt_of_le_of_lt_of_eq_comp`). This single-crossing property is
  what a window peak index over running composites needs.
* **Post-fixed points below pre-fixed points.** If moreover `0 < f 0`, every
  post-fixed point lies below every nonnegative pre-fixed point
  (`Maths.ConcaveCrossing.le_of_le_apply_of_apply_le`), so `f` has at most one fixed point in
  `[0, ∞)` (`Maths.ConcaveCrossing.subsingleton_fixedPoints_inter_Ici`). This is the scalar form
  of the uniqueness theorem for concave maps of Krause, and of the uniqueness of the fixed point
  of a standard interference function of Yates. Applied to the holonomy of a closed walk, it
  says the holonomy has at most one nonnegative fixed point. Without `0 < f 0`, the comparison
  still holds against a positive pre-fixed point unless `f` is the identity on the interval
  from `0` to the post-fixed point
  (`Maths.ConcaveCrossing.le_of_le_apply_of_apply_le_of_not_eqOn`).

Concave nondecreasing self-maps of `[0, ∞)` are closed under composition
(`Maths.ConcaveCrossing.IsConcaveMonotoneSelfMap.comp`). Two composition-closed families are
given explicit composition laws, in the manner of the transfer summaries:

* upper-clamped affine maps `x ↦ min cap (shift + slope * x)`, closed under composition with
  coefficients `Maths.ConcaveCrossing.UpperClampedAffine.comp`;
* nonnegative Möbius maps `x ↦ (a * x + b) / (c * x + d)` with `a, b, c ≥ 0`, `d > 0` and
  `a * d - b * c ≥ 0`, whose composition is multiplication of the coefficient matrices
  (`Maths.ConcaveCrossing.mobius_mul`). The family contains the scalar Riccati covariance update
  of a Kalman filter (`Maths.ConcaveCrossing.mobius_riccatiMatrix`) and the Beverton–Holt
  population map with constant stocking (`Maths.ConcaveCrossing.mobius_bevertonHoltMatrix`).

## Main definitions

* `Maths.ConcaveCrossing.IsConcaveMonotoneSelfMap` - a concave, nondecreasing self-map of
  `[0, ∞)`.
* `Maths.ConcaveCrossing.UpperClampedAffine` - the coefficients of
  `x ↦ min cap (shift + slope * x)`, with `Maths.ConcaveCrossing.UpperClampedAffine.apply` and
  `Maths.ConcaveCrossing.UpperClampedAffine.comp`.
* `Maths.ConcaveCrossing.mobius` - the linear-fractional map of a `2 × 2` matrix.
* `Maths.ConcaveCrossing.IsNonnegMobius` - the coefficient conditions of a nonnegative Möbius map.
* `Maths.ConcaveCrossing.riccatiMatrix`, `Maths.ConcaveCrossing.bevertonHoltMatrix` - the two
  worked members of the Möbius family.

## Main results

* `Maths.ConcaveCrossing.lt_apply_of_le_of_lt_apply` - the initial positive set.
* `Maths.ConcaveCrossing.lt_apply_comp_of_le`, `Maths.ConcaveCrossing.lt_of_le_of_lt_of_eq_comp` -
  single crossing of a concave map precomposed with a monotone one.
* `Maths.ConcaveCrossing.eq_zero_of_apply_eq_zero` and
  `Maths.ConcaveCrossing.lt_of_lt_of_eq_comp`: a concave nondecreasing self-map vanishing at a
  positive input vanishes on `[0, ∞)`, so single crossing holds at every positive input.
* `Maths.ConcaveCrossing.concaveOn_comp` - concavity of a composite whose outer map is concave
  and nondecreasing.
* `Maths.ConcaveCrossing.IsConcaveMonotoneSelfMap.comp` - composition closure.
* `Maths.ConcaveCrossing.le_of_le_apply_of_apply_le` - post-fixed points lie below pre-fixed
  points.
* `Maths.ConcaveCrossing.eq_of_isFixedPt`,
  `Maths.ConcaveCrossing.subsingleton_fixedPoints_inter_Ici` - at most one nonnegative fixed point.
* `Maths.ConcaveCrossing.le_apply_of_mem_Icc`, `Maths.ConcaveCrossing.eqOn_id_of_apply_le_of_lt`,
  `Maths.ConcaveCrossing.le_of_le_apply_of_apply_le_of_not_eqOn` - without `0 < f 0`, a
  post-fixed point exceeds a positive pre-fixed point only when `f` is the identity below it.
* `Maths.ConcaveCrossing.UpperClampedAffine.apply_comp`,
  `Maths.ConcaveCrossing.UpperClampedAffine.isConcaveMonotoneSelfMap` - the clamped affine family;
  `Maths.ConcaveCrossing.UpperClampedAffine.antitone_apply_sub` - at slope at most `1`, the map
  minus the identity is nonincreasing.
* `Maths.ConcaveCrossing.mobius_mul`, `Maths.ConcaveCrossing.IsNonnegMobius.mul`,
  `Maths.ConcaveCrossing.IsNonnegMobius.isConcaveMonotoneSelfMap` - the Möbius family.
* `Maths.ConcaveCrossing.IsNonnegMobius.mobius_zero_pos_iff`,
  `Maths.ConcaveCrossing.IsNonnegMobius.forall_pos_mobius_ne_iff`,
  `Maths.ConcaveCrossing.IsNonnegMobius.eqOn_id_Icc_iff` - the hypotheses of the fixed-point
  comparisons, read off the matrix entries.

## Implementation notes

Concavity is mathlib's `ConcaveOn ℝ (Set.Ici 0)`. The crossing results need only `0 ≤ f 0`; the
fixed-point comparison needs `0 < f 0`, or else a positive pre-fixed point and an `f` that is not
the identity below the post-fixed point; it fails without them (the pre-fixed point `0` of a map
with `f 0 = 0`, and the identity map). Neither uses monotonicity of `f`. Mathlib's `ConcaveOn.comp`
asks for concavity of the outer map on the image of the inner one;
`Maths.ConcaveCrossing.concaveOn_comp` asks instead for concavity on a convex set that the inner map
maps into, which is the form a self-map of `[0, ∞)` supplies.

## References

* U. Krause, *Concave Perron–Frobenius theory and applications*, Nonlinear Anal. 47 (2001),
  1457-1466.
* R. D. Yates, *A framework for uplink power control in cellular radio systems*, IEEE J. Sel.
  Areas Commun. 13 (1995), 1341-1347.

## Tags

concave map, single crossing, fixed point uniqueness, standard interference function, Möbius
transformation, linear-fractional map, Riccati equation, Beverton–Holt, peak index
-/

@[expose] public section

noncomputable section

namespace Maths.ConcaveCrossing

open Set

/-! ## Chords from the origin -/

/-- A concave map on `[0, ∞)` lies above its chord from `0` to `y'`. -/
private theorem chord_le {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ici 0) f) {y y' : ℝ} (hy : 0 ≤ y)
    (hyy' : y ≤ y') (hy' : 0 < y') :
    (1 - y / y') * f 0 + y / y' * f y' ≤ f y := by
  have ht0 : 0 ≤ y / y' := div_nonneg hy hy'.le
  have ht1 : 0 ≤ 1 - y / y' := sub_nonneg.2 ((div_le_one hy').2 hyy')
  have h := hf.2 (show (0 : ℝ) ∈ Ici 0 from le_rfl) (show y' ∈ Ici (0 : ℝ) from hy'.le) ht1 ht0
    (by ring)
  have hpt : (1 - y / y') * 0 + y / y' * y' = y := by
    field_simp
    ring
  rwa [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hpt] at h

/-! ## The initial positive set -/

/-- For `f` concave on `[0, ∞)` with `0 ≤ f 0`, the positive points strictly below their image
form an initial segment of `(0, ∞)`. -/
theorem lt_apply_of_le_of_lt_apply {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ici 0) f) (h0 : 0 ≤ f 0)
    {y y' : ℝ} (hy : 0 < y) (hyy' : y ≤ y') (hy' : y' < f y') : y < f y := by
  have hy'0 : 0 < y' := hy.trans_le hyy'
  have ht0 : 0 < y / y' := div_pos hy hy'0
  have ht1 : 0 ≤ 1 - y / y' := sub_nonneg.2 ((div_le_one hy'0).2 hyy')
  have hchord := chord_le hf hy.le hyy' hy'0
  have hy_eq : y / y' * y' = y := by field_simp
  nlinarith [mul_nonneg ht1 h0, mul_lt_mul_of_pos_left hy' ht0]

/-- Single crossing of a concave map precomposed with a monotone one: for `G` concave on
`[0, ∞)` with `0 ≤ G 0` and `P` monotone on `s`, the points `x ∈ s` with `0 < P x` and
`P x < G (P x)` form an initial segment of `{x ∈ s | 0 < P x}`. -/
theorem lt_apply_comp_of_le {α : Type*} [Preorder α] {P : α → ℝ} {G : ℝ → ℝ} {s : Set α}
    (hG : ConcaveOn ℝ (Ici 0) G) (hG0 : 0 ≤ G 0) (hP : MonotoneOn P s) {x x' : α} (hx : x ∈ s)
    (hx' : x' ∈ s) (hxx' : x ≤ x') (hPx : 0 < P x) (hPx' : P x' < G (P x')) :
    P x < G (P x) :=
  lt_apply_of_le_of_lt_apply hG hG0 hPx (hP hx hx' hxx') hPx'

/-- Single crossing of consecutive running composites: if `Pj = G ∘ Pi` on `s`, with `G` concave
on `[0, ∞)`, `0 ≤ G 0` and `Pi` monotone on `s`, then `Pi x < Pj x` at a larger input `x'`
forces it at every smaller input `x` where `Pi` is positive. -/
theorem lt_of_le_of_lt_of_eq_comp {α : Type*} [Preorder α] {Pi Pj : α → ℝ} {G : ℝ → ℝ}
    {s : Set α} (hG : ConcaveOn ℝ (Ici 0) G) (hG0 : 0 ≤ G 0) (hPi : MonotoneOn Pi s)
    (hPj : ∀ x ∈ s, Pj x = G (Pi x)) {x x' : α} (hx : x ∈ s) (hx' : x' ∈ s) (hxx' : x ≤ x')
    (hPx : 0 < Pi x) (hPx' : Pi x' < Pj x') : Pi x < Pj x := by
  rw [hPj x hx]
  rw [hPj x' hx'] at hPx'
  exact lt_apply_comp_of_le hG hG0 hPi hx hx' hxx' hPx hPx'

/-! ## Composition closure -/

/-- A composite `g ∘ f` is concave on `s` when `f` is concave on `s` and maps `s` into a set
`t` on which `g` is concave and nondecreasing. -/
theorem concaveOn_comp {s t : Set ℝ} {f g : ℝ → ℝ} (hg : ConcaveOn ℝ t g)
    (hg' : MonotoneOn g t) (hf : ConcaveOn ℝ s f) (hst : MapsTo f s t) :
    ConcaveOn ℝ s (g ∘ f) := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab => ?_⟩
  have hfx := hst hx
  have hfy := hst hy
  exact (hg.2 hfx hfy ha hb hab).trans
    (hg' (hg.1 hfx hfy ha hb hab) (hst (hf.1 hx hy ha hb hab)) (hf.2 hx hy ha hb hab))

/-- A concave, nondecreasing self-map of `[0, ∞)`. -/
structure IsConcaveMonotoneSelfMap (f : ℝ → ℝ) : Prop where
  /-- The map is concave on `[0, ∞)`. -/
  concaveOn : ConcaveOn ℝ (Ici 0) f
  /-- The map is nondecreasing on `[0, ∞)`. -/
  monotoneOn : MonotoneOn f (Ici 0)
  /-- The map sends `[0, ∞)` into itself. -/
  mapsTo : MapsTo f (Ici 0) (Ici 0)

namespace IsConcaveMonotoneSelfMap

/-- The identity is a concave, nondecreasing self-map of `[0, ∞)`. -/
theorem id : IsConcaveMonotoneSelfMap _root_.id :=
  ⟨concaveOn_id (convex_Ici 0), monotoneOn_id, mapsTo_id _⟩

/-- Concave, nondecreasing self-maps of `[0, ∞)` are closed under composition. -/
theorem comp {f g : ℝ → ℝ} (hg : IsConcaveMonotoneSelfMap g) (hf : IsConcaveMonotoneSelfMap f) :
    IsConcaveMonotoneSelfMap (g ∘ f) :=
  ⟨concaveOn_comp hg.concaveOn hg.monotoneOn hf.concaveOn hf.mapsTo,
    hg.monotoneOn.comp hf.monotoneOn hf.mapsTo, hg.mapsTo.comp hf.mapsTo⟩

end IsConcaveMonotoneSelfMap

/-- A concave nondecreasing self-map of `[0, ∞)` vanishing at a positive input vanishes on all of
`[0, ∞)`. -/
theorem eq_zero_of_apply_eq_zero {P : ℝ → ℝ} (hP : IsConcaveMonotoneSelfMap P) {x : ℝ}
    (hx : 0 < x) (hPx : P x = 0) {z : ℝ} (hz : 0 ≤ z) : P z = 0 := by
  have hnonneg : ∀ y, 0 ≤ y → 0 ≤ P y := fun y hy => hP.mapsTo (show y ∈ Ici 0 from hy)
  rcases le_or_gt z x with hzx | hxz
  · exact le_antisymm (hPx ▸ hP.monotoneOn (show z ∈ Ici 0 from hz)
      (show x ∈ Ici 0 from hx.le) hzx) (hnonneg z hz)
  · have hz0 : 0 < z := hx.trans hxz
    have ht0 : 0 ≤ x / z := div_nonneg hx.le hz0.le
    have ht1 : 0 ≤ 1 - x / z := sub_nonneg.2 ((div_le_one hz0).2 hxz.le)
    have h := hP.concaveOn.2 (show (0 : ℝ) ∈ Ici 0 from le_rfl) (show z ∈ Ici (0 : ℝ) from hz)
      ht1 ht0 (by ring)
    have hpt : (1 - x / z) * 0 + x / z * z = x := by field_simp; ring
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hpt, hPx] at h
    have hP0 := hnonneg 0 le_rfl
    have hxz' : 0 < x / z := div_pos hx hz0
    refine le_antisymm ?_ (hnonneg z hz)
    by_contra hpos
    push Not at hpos
    nlinarith [mul_nonneg ht1 hP0, mul_pos hxz' hpos]

/-- **Single crossing at positive inputs.**  Let `P` be a concave nondecreasing self-map of
`[0, ∞)` and `Q = G ∘ P` on `[0, ∞)` with `G` concave on `[0, ∞)` and `0 ≤ G 0`.  If `P x' < Q x'`
and `0 < x ≤ x'`, then `P x < Q x`. -/
theorem lt_of_lt_of_eq_comp {P Q G : ℝ → ℝ} (hP : IsConcaveMonotoneSelfMap P)
    (hG : ConcaveOn ℝ (Ici 0) G) (hG0 : 0 ≤ G 0) (hQ : ∀ x, 0 ≤ x → Q x = G (P x)) {x x' : ℝ}
    (hx : 0 < x) (hxx' : x ≤ x') (hlt : P x' < Q x') : P x < Q x := by
  have hx' : 0 ≤ x' := hx.le.trans hxx'
  rcases (hP.mapsTo (show x ∈ Ici 0 from hx.le) : 0 ≤ P x).lt_or_eq with hPx | hPx
  · exact lt_of_le_of_lt_of_eq_comp hG hG0 hP.monotoneOn hQ (show x ∈ Ici 0 from hx.le)
      (show x' ∈ Ici 0 from hx') hxx' hPx hlt
  · have hPx' := eq_zero_of_apply_eq_zero hP hx hPx.symm hx'
    rw [hQ x hx.le, ← hPx]
    rw [hQ x' hx', hPx'] at hlt
    simpa [hPx'] using hlt

/-! ## Fixed points -/

/-- For `f` concave on `[0, ∞)` with `0 < f 0`, every post-fixed point lies below every
nonnegative pre-fixed point. -/
theorem le_of_le_apply_of_apply_le {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ici 0) f) (h0 : 0 < f 0)
    {p x : ℝ} (hp : p ≤ f p) (hx : 0 ≤ x) (hfx : f x ≤ x) : p ≤ x := by
  rcases le_or_gt p x with hle | hlt
  · exact hle
  exfalso
  have hp0 : 0 < p := hx.trans_lt hlt
  have ht0 : 0 ≤ x / p := div_nonneg hx hp0.le
  have ht1 : 0 < 1 - x / p := sub_pos.2 ((div_lt_one hp0).2 hlt)
  have hchord := chord_le hf hx hlt.le hp0
  have hx_eq : x / p * p = x := by field_simp
  nlinarith [mul_pos ht1 h0, mul_le_mul_of_nonneg_left hp ht0]

/-- For `f` concave on `[0, ∞)` with `0 < f 0`, two nonnegative fixed points coincide. -/
theorem eq_of_isFixedPt {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ici 0) f) (h0 : 0 < f 0) {p q : ℝ}
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hp : Function.IsFixedPt f p) (hq : Function.IsFixedPt f q) :
    p = q :=
  le_antisymm (le_of_le_apply_of_apply_le hf h0 hp.ge hq0 hq.le)
    (le_of_le_apply_of_apply_le hf h0 hq.ge hp0 hp.le)

/-- A map concave on `[0, ∞)` with `0 < f 0` has at most one fixed point in `[0, ∞)`. -/
theorem subsingleton_fixedPoints_inter_Ici {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ici 0) f)
    (h0 : 0 < f 0) : (Function.fixedPoints f ∩ Ici 0).Subsingleton :=
  fun _ hp _ hq => eq_of_isFixedPt hf h0 hp.2 hq.2 hp.1 hq.1

/-- For `f` concave on `[0, ∞)` with `0 ≤ f 0`, a post-fixed point `y` lies above the
diagonal: `x ≤ f x` for every `x ∈ [0, y]`. -/
theorem le_apply_of_mem_Icc {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ici 0) f) (h0 : 0 ≤ f 0) {y x : ℝ}
    (hy : y ≤ f y) (hx : x ∈ Icc 0 y) : x ≤ f x := by
  rcases hx.1.eq_or_lt with rfl | hx0
  · exact h0
  have hy0 : 0 < y := hx0.trans_le hx.2
  have ht0 : 0 ≤ x / y := div_nonneg hx0.le hy0.le
  have ht1 : 0 ≤ 1 - x / y := sub_nonneg.2 ((div_le_one hy0).2 hx.2)
  have hchord := chord_le hf hx0.le hx.2 hy0
  have hx_eq : x / y * y = x := by field_simp
  nlinarith [mul_nonneg ht1 h0, mul_le_mul_of_nonneg_left hy ht0]

/-- **The degenerate case.**  Let `f` be concave on `[0, ∞)` with `0 ≤ f 0`, let `y` be a
post-fixed point and `z` a positive pre-fixed point with `z < y`.  Then `f` is the identity on
`[0, y]`.  So when `0 < f 0` fails, a post-fixed point can exceed a positive pre-fixed point only
if `f` is the identity on the interval between `0` and the post-fixed point. -/
theorem eqOn_id_of_apply_le_of_lt {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ici 0) f) (h0 : 0 ≤ f 0)
    {y z : ℝ} (hy : y ≤ f y) (hz0 : 0 < z) (hz : f z ≤ z) (hzy : z < y) :
    EqOn f id (Icc 0 y) := by
  intro x hx
  refine le_antisymm ?_ (le_apply_of_mem_Icc hf h0 hy hx)
  rcases lt_or_ge x z with hxz | hzx
  · -- `z` is a convex combination of `x` and `y`.
    have hyx : 0 < y - x := by linarith
    have ha : 0 < (y - z) / (y - x) := div_pos (by linarith) hyx
    have hb : 0 ≤ (z - x) / (y - x) := div_nonneg (by linarith) hyx.le
    have hab : (y - z) / (y - x) + (z - x) / (y - x) = 1 := by field_simp; ring
    have hcomb : (y - z) / (y - x) * x + (z - x) / (y - x) * y = z := by field_simp; ring
    have h := hf.2 (show x ∈ Ici (0 : ℝ) from hx.1) (show y ∈ Ici (0 : ℝ) from hx.1.trans hx.2)
      ha.le hb hab
    simp only [smul_eq_mul, hcomb] at h
    have hlin : (y - z) / (y - x) * f x ≤ (y - z) / (y - x) * x := by
      nlinarith [mul_le_mul_of_nonneg_left hy hb]
    exact le_of_mul_le_mul_left hlin ha
  · -- `z` is a convex combination of `0` and `x`.
    have hx0 : 0 < x := hz0.trans_le hzx
    have ht0 : 0 < z / x := div_pos hz0 hx0
    have ht1 : 0 ≤ 1 - z / x := sub_nonneg.2 ((div_le_one hx0).2 hzx)
    have hchord := chord_le hf hz0.le hzx hx0
    have hz_eq : z / x * x = z := by field_simp
    have hlin : z / x * f x ≤ z / x * x := by nlinarith [mul_nonneg ht1 h0]
    exact le_of_mul_le_mul_left hlin ht0

/-- For `f` concave on `[0, ∞)` with `0 ≤ f 0`, a post-fixed point `p` lies below a positive
pre-fixed point `x` unless `f` is the identity on `[0, p]`.  Both exceptions are genuine: if
`f 0 = 0` then `0` is a pre-fixed point below every positive fixed point, and if `f` is the
identity on `[0, p]` then every point of `[0, p]` is a fixed point. -/
theorem le_of_le_apply_of_apply_le_of_not_eqOn {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ici 0) f)
    (h0 : 0 ≤ f 0) {p x : ℝ} (hp : p ≤ f p) (hx : 0 < x) (hfx : f x ≤ x)
    (hid : ¬EqOn f id (Icc 0 p)) : p ≤ x :=
  not_lt.1 fun hlt => hid (eqOn_id_of_apply_le_of_lt hf h0 hp hx hfx hlt)

/-! ## Upper-clamped affine maps -/

/-- Coefficients of the upper-clamped affine map `x ↦ min cap (shift + slope * x)`. -/
@[ext] structure UpperClampedAffine where
  /-- The upper clamp. -/
  cap : ℝ
  /-- The multiplicative part of the affine branch. -/
  slope : ℝ
  /-- The additive part of the affine branch. -/
  shift : ℝ

namespace UpperClampedAffine

/-- The action of an upper-clamped affine map on the line. -/
def apply (f : UpperClampedAffine) (x : ℝ) : ℝ := min f.cap (f.shift + f.slope * x)

/-- The coefficients of `outer.apply ∘ inner.apply`, valid when `0 ≤ outer.slope`
(`Maths.ConcaveCrossing.UpperClampedAffine.apply_comp`). -/
def comp (outer inner : UpperClampedAffine) : UpperClampedAffine where
  cap := min outer.cap (outer.shift + outer.slope * inner.cap)
  slope := outer.slope * inner.slope
  shift := outer.shift + outer.slope * inner.shift

/-- Composition law of upper-clamped affine maps with a nondecreasing outer map. -/
theorem apply_comp {outer : UpperClampedAffine} (hslope : 0 ≤ outer.slope)
    (inner : UpperClampedAffine) (x : ℝ) :
    (outer.comp inner).apply x = outer.apply (inner.apply x) := by
  simp only [apply, comp]
  rw [mul_min_of_nonneg _ _ hslope, ← min_add_add_left, min_assoc]
  ring_nf

/-- A nonnegative slope is preserved by composition. -/
theorem slope_comp_nonneg {outer inner : UpperClampedAffine} (houter : 0 ≤ outer.slope)
    (hinner : 0 ≤ inner.slope) : 0 ≤ (outer.comp inner).slope :=
  mul_nonneg houter hinner

/-- An upper-clamped affine map is concave on the whole line. -/
theorem concaveOn_apply (f : UpperClampedAffine) : ConcaveOn ℝ univ f.apply := by
  have haff : ConcaveOn ℝ univ fun x : ℝ => f.shift + f.slope * x := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ hab => le_of_eq ?_⟩
    simp only [smul_eq_mul]
    linear_combination f.shift * hab
  exact (concaveOn_const f.cap convex_univ).inf haff

/-- An upper-clamped affine map with nonnegative slope is monotone. -/
theorem monotone_apply {f : UpperClampedAffine} (hslope : 0 ≤ f.slope) : Monotone f.apply :=
  fun _ _ hxy => min_le_min le_rfl (by nlinarith)

/-- For an upper-clamped affine map with slope at most `1`, `y ↦ G y - y` is nonincreasing. -/
theorem antitone_apply_sub {G : UpperClampedAffine} (hslope : G.slope ≤ 1) :
    Antitone fun y => G.apply y - y := by
  intro x y hxy
  have h1 : G.cap - y ≤ G.cap - x := by linarith
  have h3 : G.shift + G.slope * y - y ≤ G.shift + G.slope * x - x := by
    nlinarith [mul_nonneg (sub_nonneg.2 hslope) (sub_nonneg.2 hxy)]
  simp only [apply]
  rw [← min_sub_sub_right, ← min_sub_sub_right]
  exact min_le_min h1 h3

/-- An upper-clamped affine map with nonnegative coefficients is a concave, nondecreasing
self-map of `[0, ∞)`. -/
theorem isConcaveMonotoneSelfMap {f : UpperClampedAffine} (hcap : 0 ≤ f.cap)
    (hslope : 0 ≤ f.slope) (hshift : 0 ≤ f.shift) : IsConcaveMonotoneSelfMap f.apply :=
  ⟨f.concaveOn_apply.subset (subset_univ _) (convex_Ici 0),
    (monotone_apply hslope).monotoneOn _,
    fun x (hx : 0 ≤ x) => le_min hcap (by positivity)⟩

end UpperClampedAffine

/-! ## Nonnegative Möbius maps -/

/-- The linear-fractional map `x ↦ (M 0 0 * x + M 0 1) / (M 1 0 * x + M 1 1)` of a `2 × 2`
matrix. -/
def mobius (M : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) : ℝ :=
  (M 0 0 * x + M 0 1) / (M 1 0 * x + M 1 1)

/-- The linear-fractional map of the identity matrix is the identity. -/
@[simp] theorem mobius_one (x : ℝ) : mobius 1 x = x := by
  simp [mobius]

/-- The composite of two linear-fractional maps is the map of the product matrix, wherever the
inner denominator does not vanish. -/
theorem mobius_mul (M N : Matrix (Fin 2) (Fin 2) ℝ) {x : ℝ} (hx : N 1 0 * x + N 1 1 ≠ 0) :
    mobius (M * N) x = mobius M (mobius N x) := by
  simp only [mobius, Matrix.mul_apply, Fin.sum_univ_two]
  set n := N 0 0 * x + N 0 1
  set m := N 1 0 * x + N 1 1
  have hnum : M 0 0 * (n / m) + M 0 1 = (M 0 0 * n + M 0 1 * m) / m := by field_simp
  have hden : M 1 0 * (n / m) + M 1 1 = (M 1 0 * n + M 1 1 * m) / m := by field_simp
  rw [hnum, hden, div_div_div_cancel_right₀ hx]
  congr 1 <;> ring

/-- The defect of the chord inequality for a linear-fractional map. -/
private theorem mobius_chord_defect (a b c d x y u : ℝ) (hx : c * x + d ≠ 0) (hy : c * y + d ≠ 0)
    (hz : c * (u * x + (1 - u) * y) + d ≠ 0) :
    (a * (u * x + (1 - u) * y) + b) / (c * (u * x + (1 - u) * y) + d)
      - (u * ((a * x + b) / (c * x + d)) + (1 - u) * ((a * y + b) / (c * y + d)))
      = u * (1 - u) * c * (a * d - b * c) * (x - y) ^ 2
        / ((c * x + d) * (c * y + d) * (c * (u * x + (1 - u) * y) + d)) := by
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero hx hy) hz)]
  have hfx := div_mul_cancel₀ (a * x + b) hx
  have hfy := div_mul_cancel₀ (a * y + b) hy
  have hfz := div_mul_cancel₀ (a * (u * x + (1 - u) * y) + b) hz
  generalize (a * x + b) / (c * x + d) = fx at hfx ⊢
  generalize (a * y + b) / (c * y + d) = fy at hfy ⊢
  generalize (a * (u * x + (1 - u) * y) + b) / (c * (u * x + (1 - u) * y) + d) = fz at hfz ⊢
  linear_combination ((c * x + d) * (c * y + d)) * hfz
    - (u * (c * y + d) * (c * (u * x + (1 - u) * y) + d)) * hfx
    - ((1 - u) * (c * x + d) * (c * (u * x + (1 - u) * y) + d)) * hfy

/-- Coefficient conditions of a nonnegative Möbius map: nonnegative entries, a positive lower
right entry, and a nonnegative determinant. -/
structure IsNonnegMobius (M : Matrix (Fin 2) (Fin 2) ℝ) : Prop where
  /-- The upper left entry is nonnegative. -/
  nonneg_00 : 0 ≤ M 0 0
  /-- The upper right entry is nonnegative. -/
  nonneg_01 : 0 ≤ M 0 1
  /-- The lower left entry is nonnegative. -/
  nonneg_10 : 0 ≤ M 1 0
  /-- The lower right entry is positive. -/
  pos_11 : 0 < M 1 1
  /-- The determinant is nonnegative. -/
  det_nonneg : 0 ≤ M.det

namespace IsNonnegMobius

variable {M N : Matrix (Fin 2) (Fin 2) ℝ}

/-- The determinant condition in coordinates. -/
theorem det_nonneg' (hM : IsNonnegMobius M) : 0 ≤ M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
  simpa [Matrix.det_fin_two] using hM.det_nonneg

/-- The denominator of a nonnegative Möbius map is positive on `[0, ∞)`. -/
theorem denom_pos (hM : IsNonnegMobius M) {x : ℝ} (hx : 0 ≤ x) : 0 < M 1 0 * x + M 1 1 := by
  have := hM.nonneg_10
  have := hM.pos_11
  positivity

/-- The identity matrix satisfies the conditions. -/
theorem one : IsNonnegMobius (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
  ⟨by simp, by simp, by simp, by simp, by simp⟩

/-- The conditions are preserved by matrix multiplication; the determinant is multiplicative. -/
theorem mul (hM : IsNonnegMobius M) (hN : IsNonnegMobius N) : IsNonnegMobius (M * N) := by
  have := hM.nonneg_00; have := hM.nonneg_01; have := hM.nonneg_10; have := hM.pos_11
  have := hN.nonneg_00; have := hN.nonneg_01; have := hN.nonneg_10; have := hN.pos_11
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]; positivity
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]; positivity
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]; positivity
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]; positivity
  · rw [Matrix.det_mul]
    exact mul_nonneg hM.det_nonneg hN.det_nonneg

/-- A nonnegative Möbius map sends `[0, ∞)` into itself. -/
theorem mapsTo (hM : IsNonnegMobius M) : MapsTo (mobius M) (Ici 0) (Ici 0) := fun _ hx =>
  div_nonneg (add_nonneg (mul_nonneg hM.nonneg_00 hx) hM.nonneg_01) (hM.denom_pos hx).le

/-- A nonnegative Möbius map is nondecreasing on `[0, ∞)`. -/
theorem monotoneOn (hM : IsNonnegMobius M) : MonotoneOn (mobius M) (Ici 0) := by
  intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  simp only [mobius]
  rw [div_le_div_iff₀ (hM.denom_pos hx) (hM.denom_pos hy)]
  nlinarith [mul_nonneg hM.det_nonneg' (sub_nonneg.2 hxy)]

/-- A nonnegative Möbius map is concave on `[0, ∞)`. The defect of the chord inequality is
`a * b * c * (a d - b c) * (x - y) ^ 2` over the product of the three denominators. -/
theorem concaveOn (hM : IsNonnegMobius M) : ConcaveOn ℝ (Ici 0) (mobius M) := by
  refine ⟨convex_Ici 0, fun x (hx : 0 ≤ x) y (hy : 0 ≤ y) u t hu ht hut => ?_⟩
  obtain rfl : t = 1 - u := by linarith
  simp only [smul_eq_mul, mobius]
  have hDx := hM.denom_pos hx
  have hDy := hM.denom_pos hy
  have hDz := hM.denom_pos (show 0 ≤ u * x + (1 - u) * y by positivity)
  have hDx' := hDx.ne'
  have hDy' := hDy.ne'
  have hDz' := hDz.ne'
  have hdefect := mobius_chord_defect (M 0 0) (M 0 1) (M 1 0) (M 1 1) x y u hDx' hDy' hDz'
  have hnn : 0 ≤ u * (1 - u) * M 1 0 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) * (x - y) ^ 2
      / ((M 1 0 * x + M 1 1) * (M 1 0 * y + M 1 1)
        * (M 1 0 * (u * x + (1 - u) * y) + M 1 1)) := by
    have := hM.nonneg_10
    have := hM.det_nonneg'
    positivity
  linarith

/-- A nonnegative Möbius map is a concave, nondecreasing self-map of `[0, ∞)`. -/
theorem isConcaveMonotoneSelfMap (hM : IsNonnegMobius M) :
    IsConcaveMonotoneSelfMap (mobius M) :=
  ⟨hM.concaveOn, hM.monotoneOn, hM.mapsTo⟩

/-- A nonnegative Möbius map is positive at `0` exactly when its upper right entry is
positive. -/
theorem mobius_zero_pos_iff (hM : IsNonnegMobius M) : 0 < mobius M 0 ↔ 0 < M 0 1 := by
  simp only [mobius, mul_zero, zero_add]
  exact div_pos_iff_of_pos_right hM.pos_11

/-- **Positive fixed points.**  A nonnegative Möbius map vanishing at `0`, that is with
`M 0 1 = 0`, has no positive fixed point exactly when either `M 1 0 = 0` and the map is not the
identity, `M 0 0 ≠ M 1 1`, or `M 1 0 > 0` and its slope `M 0 0 / M 1 1` at `0` is at most `1`.
The positive fixed points are then the solutions `p` of `M 0 0 = M 1 0 * p + M 1 1`. -/
theorem forall_pos_mobius_ne_iff (hM : IsNonnegMobius M) (h01 : M 0 1 = 0) :
    (∀ p : ℝ, 0 < p → mobius M p ≠ p) ↔
      (M 1 0 = 0 → M 0 0 ≠ M 1 1) ∧ (0 < M 1 0 → M 0 0 ≤ M 1 1) := by
  have hfix : ∀ p : ℝ, 0 < p → (mobius M p = p ↔ M 0 0 = M 1 0 * p + M 1 1) := by
    intro p hp
    rw [mobius, div_eq_iff (hM.denom_pos hp.le).ne', h01, add_zero]
    constructor
    · intro h
      refine mul_left_cancel₀ hp.ne' ?_
      linear_combination h
    · intro h
      rw [h]
      ring
  constructor
  · intro H
    refine ⟨fun h10 h => H 1 one_pos ((hfix 1 one_pos).2 (by rw [h10, h]; ring)), fun h10 => ?_⟩
    by_contra hlt
    have hp : 0 < (M 0 0 - M 1 1) / M 1 0 := div_pos (sub_pos.2 (not_le.1 hlt)) h10
    refine H _ hp ((hfix _ hp).2 ?_)
    field_simp
    ring
  · rintro ⟨h0, hpos⟩ p hp h
    have h := (hfix p hp).1 h
    rcases hM.nonneg_10.eq_or_lt with h10 | h10
    · exact h0 h10.symm (by rw [h, ← h10]; ring)
    · nlinarith [hpos h10, mul_pos h10 hp]

/-- **Identity on an interval.**  A nonnegative Möbius map is the identity on `[0, p]` for some
`0 < p` exactly when its matrix is a positive multiple of the identity matrix. -/
theorem eqOn_id_Icc_iff (hM : IsNonnegMobius M) {p : ℝ} (hp : 0 < p) :
    EqOn (mobius M) id (Icc 0 p) ↔ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 = M 1 1 := by
  have hd := hM.pos_11
  constructor
  · intro h
    have h0 := h (left_mem_Icc.2 hp.le)
    have h1 := h (right_mem_Icc.2 hp.le)
    have h2 := h (show p / 2 ∈ Icc 0 p from ⟨by positivity, by linarith⟩)
    simp only [mobius, id, mul_zero, zero_add, div_eq_zero_iff, hd.ne', or_false] at h0
    rw [mobius, id, div_eq_iff (hM.denom_pos hp.le).ne', h0, add_zero] at h1
    rw [mobius, id, div_eq_iff (hM.denom_pos (by positivity)).ne', h0, add_zero] at h2
    have h10 : M 1 0 = 0 := by nlinarith [mul_pos hp hp]
    refine ⟨h0, h10, ?_⟩
    rw [h10] at h1
    nlinarith
  · rintro ⟨h01, h10, h00⟩ x -
    simp only [mobius, id, h01, h10, h00, zero_mul, zero_add, add_zero]
    field_simp

end IsNonnegMobius

/-! ## Worked members of the Möbius family -/

/-- The scalar Riccati covariance update `P ↦ a ^ 2 * P * r / (P + r) + q` of a Kalman filter
with state gain `a`, unit observation gain, process noise `q` and observation noise `r`, as a
matrix. -/
def riccatiMatrix (a q r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a ^ 2 * r + q, q * r; 1, r]

/-- The Möbius map of `Maths.ConcaveCrossing.riccatiMatrix` is the Riccati update. -/
theorem mobius_riccatiMatrix (a q r : ℝ) {P : ℝ} (hP : P + r ≠ 0) :
    mobius (riccatiMatrix a q r) P = a ^ 2 * P * r / (P + r) + q := by
  simp only [mobius, riccatiMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  field_simp
  ring

/-- With nonnegative noise variances and positive observation noise, the Riccati update is a
nonnegative Möbius map. -/
theorem isNonnegMobius_riccatiMatrix (a : ℝ) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 < r) :
    IsNonnegMobius (riccatiMatrix a q r) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [riccatiMatrix, Matrix.det_fin_two] <;> nlinarith [sq_nonneg a, sq_nonneg (a * r)]

/-- The Beverton–Holt map with constant stocking, `x ↦ R * x / (1 + x / K) + s`, as a matrix. -/
def bevertonHoltMatrix (R K s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![R + s / K, s; 1 / K, 1]

/-- The Möbius map of `Maths.ConcaveCrossing.bevertonHoltMatrix` is the stocked Beverton–Holt
map. -/
theorem mobius_bevertonHoltMatrix (R s : ℝ) {K x : ℝ} (hK : K ≠ 0) (hx : 1 + x / K ≠ 0) :
    mobius (bevertonHoltMatrix R K s) x = R * x / (1 + x / K) + s := by
  simp only [mobius, bevertonHoltMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  have h1 : 1 / K * x + 1 = (K + x) / K := by
    field_simp
    ring
  have h2 : 1 + x / K = (K + x) / K := by
    field_simp
  have hKx : K + x ≠ 0 := fun h => hx (by rw [h2, h, zero_div])
  rw [h1]
  field_simp
  ring

/-- With nonnegative growth rate and stocking and positive capacity, the stocked Beverton–Holt
map is a nonnegative Möbius map. -/
theorem isNonnegMobius_bevertonHoltMatrix {R K s : ℝ} (hR : 0 ≤ R) (hK : 0 < K) (hs : 0 ≤ s) :
    IsNonnegMobius (bevertonHoltMatrix R K s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [bevertonHoltMatrix, Matrix.det_fin_two]
  · positivity
  · exact hs
  · exact hK.le
  · field_simp
    nlinarith [mul_nonneg hK.le hR]

end Maths.ConcaveCrossing
