/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.StrategyIteration.MaxStrategyHowardRule
public import Maths.Networks.MeanPayoffEncoding

/-!
# Conjugating affine networks into strictly concave Möbius networks

Take a game graph with an affine network on its reverse (`Maths.Transport.reverseAffine`): every
move `e` carries the map `x ↦ g e * x + b e` with slope `g e ≥ 0` and shift `b e ≥ 0`, and every
vertex a finite floor `ℓ v`.  Let `S > 0` bound the floors with `g e * S + b e ≤ S` on every
move, so that the box `[0, S]` is invariant, and let `0 ≤ λ` with `λ S < 1`.  The *Möbius chart*
`h x = x / (1 - λ x)` (`Maths.Transport.mobiusChart`) is an increasing bijection of `[0, 1 / λ)`
onto `[0, ∞)`, and it conjugates the affine map `x ↦ g x + b` into the Möbius map of
`!![g + λ b, b; λ (1 - g - λ b), 1 - λ b]` (`Maths.Transport.affineConjMatrix`):
`mobius (affineConjMatrix λ g b) (h x) = h (g x + b)` whenever `λ x < 1`
(`Maths.Transport.mobius_affineConjMatrix_mobiusChart`).  Under the box condition this is a
nonnegative Möbius matrix (`Maths.Transport.isNonnegMobius_affineConjMatrix_of_box`).  Its
determinant is `g`, so for `g > 0` and `λ b < 1 - g` the conjugate map is strictly increasing
and strictly concave on `[0, ∞)` (`Maths.Transport.strictMonoOn_mobius_affineConjMatrix`,
`Maths.Transport.strictConcaveOn_mobius_affineConjMatrix`); the choice `λ = 1 / (2 S)` with
`S (1 - g e) > b e` gives both
(`Maths.Transport.strictMonoOn_and_strictConcaveOn_affineConjMatrix_inv_two_mul`).  A matrix with
positive entries and positive determinant `AD > BC` is a positive multiple of a Riccati matrix
`!![r g, r q; g, q + r]`, with `r = A / C`, `k = r / (D - B / r)`, `g = k C` and `q = k B / r`, and
a common factor does not change the Möbius map (`Maths.Transport.exists_riccati_of_pos`).

The *conjugate network* (`Maths.Transport.chartConjugate`) has these Möbius maps, extended to
`[0, ∞]`, and the floors `h (ℓ v)` (`Maths.Transport.chartLower`); zero floors stay zero
(`Maths.Transport.chartLower_zero`).  On the box the chart commutes with every option value
(`Maths.Transport.minOptionValue_chartConjugate`), so it preserves every comparison an
improvement rule makes, equalities included
(`Maths.Transport.minOptionValue_chartConjugate_le_iff`,
`Maths.Transport.isTightMaxStrategy_chartConjugate_iff`), and it carries the value of a strategy
above a post-fixed point in the box to the value of the same strategy above its image
(`Maths.Transport.maxStrategyValue_chartConjugate`), whatever the conjugate maps do outside the
box.  Hence strategy iteration on the conjugate network, with an improvement rule agreeing with
the affine one through the chart, makes the same improvements and has the iterates `h (x_k)`
(`Maths.Transport.maxStrategyIterate_chartConjugate`).  Howard's rule read through the inverse
chart (`Maths.Transport.chartRule`) is such a rule, and is Howard's rule for the conjugate network
at every family the run visits (`Maths.Transport.IsHowardRule.chartRule_chartFamily`,
`Maths.Transport.IsHowardRule.maxStrategyIterate_chartConjugate`).

## Main definitions

* `Maths.Transport.mobiusChart`: the Möbius chart `x ↦ x / (1 - λ x)`.
* `Maths.Transport.affineConjMatrix`: the matrix of the conjugate of an affine map.
* `Maths.Transport.chartValue`, `Maths.Transport.chartFamily`, and `Maths.Transport.chartInv`: the
  chart on `[0, ∞]` and on families, and its inverse.
* `Maths.Transport.chartConjugate` and `Maths.Transport.chartLower`: the conjugate network and its
  floors.
* `Maths.Transport.chartRule`: an improvement rule read through the inverse chart.

## Main results

* `Maths.Transport.mobius_affineConjMatrix_mobiusChart`: **the conjugation identity**.
* `Maths.Transport.exists_riccati_of_pos`: **the Riccati normal form**: a matrix with positive
  off-diagonal entries, a positive upper left entry and a positive determinant has the Möbius map
  of a Riccati matrix `!![r g, r q; g, q + r]` with `g, q, r > 0`; rational when the matrix is
  (`Maths.Transport.exists_rat_riccati_of_pos`).
* `Maths.Transport.isNonnegMobius_affineConjMatrix`,
  `Maths.Transport.strictMonoOn_mobius_affineConjMatrix`,
  `Maths.Transport.strictConcaveOn_mobius_affineConjMatrix`, and
  `Maths.ConcaveCrossing.IsNonnegMobius.strictConcaveOn`: the conjugate maps are nonnegative
  Möbius maps, strictly increasing and strictly concave for positive slopes.
* `Maths.Transport.minOptionValue_chartConjugate`,
  `Maths.Transport.minOptionValue_chartConjugate_le_iff`, and
  `Maths.Transport.isTightMaxStrategy_chartConjugate_iff`: the chart preserves option values and
  their comparisons on the box.
* `Maths.Transport.maxStrategyValue_chartConjugate`: **the chart commutes with evaluation**.
* `Maths.Transport.maxStrategyIterate_chartConjugate` and
  `Maths.Transport.IsHowardRule.maxStrategyIterate_chartConjugate`: **the conjugate network has
  the same strategy-iteration run, with iterates `h (x_k)`**.

## Implementation notes

The conjugate network is defined for every rate, slope and shift, through
`Maths.Transport.ennrealExtension`; only its values on the chart of the box enter the results,
which hold whatever it does elsewhere.

## Tags

Möbius map, Riccati map, linear-fractional map, conjugation, affine map, strategy iteration,
policy iteration, concave map
-/

@[expose] public section

noncomputable section

namespace Maths.Transport

open Set ConcaveCrossing
open scoped ENNReal NNReal

universe uV uE

variable {V : Type uV} {E : Type uE}

/-! ### The Möbius chart and the conjugate matrices -/

/-- The *Möbius chart* `x ↦ x / (1 - λ x)`, an increasing bijection of `[0, 1 / λ)` onto
`[0, ∞)` for `λ > 0`. -/
def mobiusChart (rate x : ℝ) : ℝ :=
  x / (1 - rate * x)

/-- The matrix `!![g + λ b, b; λ (1 - g - λ b), 1 - λ b]` of the conjugate of the affine map
`x ↦ g x + b` by the Möbius chart with rate `λ`. -/
def affineConjMatrix (rate slope shift : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![slope + rate * shift, shift; rate * (1 - slope - rate * shift), 1 - rate * shift]

variable {rate slope shift : ℝ}

/-- The Möbius chart is nonnegative on `[0, 1 / λ)`. -/
theorem mobiusChart_nonneg {x : ℝ} (hx : 0 ≤ x) (hrx : rate * x < 1) : 0 ≤ mobiusChart rate x :=
  div_nonneg hx (by linarith)

/-- The Möbius chart is strictly increasing on `[0, 1 / λ)`. -/
theorem mobiusChart_lt_mobiusChart_iff {x y : ℝ} (hrx : rate * x < 1) (hry : rate * y < 1) :
    mobiusChart rate x < mobiusChart rate y ↔ x < y := by
  rw [mobiusChart, mobiusChart, div_lt_div_iff₀ (by linarith) (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- The inverse of the Möbius chart: `z / (1 + λ z)` is mapped back to `z`. -/
theorem mobiusChart_div (hrate : 0 ≤ rate) {z : ℝ} (hz : 0 ≤ z) :
    mobiusChart rate (z / (1 + rate * z)) = z := by
  have hpos : 0 < 1 + rate * z := by positivity
  rw [mobiusChart]
  field_simp
  ring

/-- The inverse of the Möbius chart lands in `[0, 1 / λ)`. -/
theorem mul_div_lt_one (hrate : 0 ≤ rate) {z : ℝ} (hz : 0 ≤ z) :
    rate * (z / (1 + rate * z)) < 1 := by
  have hpos : 0 < 1 + rate * z := by positivity
  rw [mul_div_assoc', div_lt_one hpos]
  linarith

/-- The entries of the conjugate matrix. -/
theorem affineConjMatrix_apply :
    affineConjMatrix rate slope shift 0 0 = slope + rate * shift ∧
      affineConjMatrix rate slope shift 0 1 = shift ∧
      affineConjMatrix rate slope shift 1 0 = rate * (1 - slope - rate * shift) ∧
      affineConjMatrix rate slope shift 1 1 = 1 - rate * shift := by
  simp [affineConjMatrix]

/-- The determinant of the conjugate matrix is the slope. -/
theorem det_affineConjMatrix : (affineConjMatrix rate slope shift).det = slope := by
  obtain ⟨h00, h01, h10, h11⟩ := affineConjMatrix_apply (rate := rate) (slope := slope)
    (shift := shift)
  rw [Matrix.det_fin_two, h00, h01, h10, h11]
  ring

/-- **The conjugation identity.**  The Möbius map of the conjugate matrix, at the chart of `x`,
is the chart of `g x + b`. -/
theorem mobius_affineConjMatrix_mobiusChart {x : ℝ} (hrx : rate * x < 1) :
    mobius (affineConjMatrix rate slope shift) (mobiusChart rate x) =
      mobiusChart rate (slope * x + shift) := by
  obtain ⟨h00, h01, h10, h11⟩ := affineConjMatrix_apply (rate := rate) (slope := slope)
    (shift := shift)
  have hne : 1 - rate * x ≠ 0 := by linarith
  have hnum : (slope + rate * shift) * (x / (1 - rate * x)) + shift =
      (slope * x + shift) / (1 - rate * x) := by
    field_simp
    ring
  have hden : rate * (1 - slope - rate * shift) * (x / (1 - rate * x)) + (1 - rate * shift) =
      (1 - rate * (slope * x + shift)) / (1 - rate * x) := by
    field_simp
    ring
  rw [mobius, h00, h01, h10, h11, mobiusChart, hnum, hden, div_div_div_cancel_right₀ hne,
    mobiusChart]

/-- The conjugate matrix of a nonnegative slope and shift with `λ b ≤ 1 - g` and `λ b < 1` is a
nonnegative Möbius matrix. -/
theorem isNonnegMobius_affineConjMatrix (hrate : 0 ≤ rate) (hslope : 0 ≤ slope)
    (hshift : 0 ≤ shift) (hle : rate * shift ≤ 1 - slope) (hlt : rate * shift < 1) :
    IsNonnegMobius (affineConjMatrix rate slope shift) := by
  obtain ⟨h00, h01, h10, h11⟩ := affineConjMatrix_apply (rate := rate) (slope := slope)
    (shift := shift)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h00]
    positivity
  · rw [h01]
    exact hshift
  · rw [h10]
    exact mul_nonneg hrate (by linarith)
  · rw [h11]
    linarith
  · rw [det_affineConjMatrix]
    exact hslope

/-- With a positive slope, the conjugate Möbius map is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_mobius_affineConjMatrix (hrate : 0 ≤ rate) (hslope : 0 < slope)
    (hshift : 0 ≤ shift) (hle : rate * shift ≤ 1 - slope) (hlt : rate * shift < 1) :
    StrictMonoOn (mobius (affineConjMatrix rate slope shift)) (Ici 0) := by
  have hM := isNonnegMobius_affineConjMatrix hrate hslope.le hshift hle hlt
  have hdet := det_affineConjMatrix (rate := rate) (slope := slope) (shift := shift)
  intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  have hDx := hM.denom_pos hx
  have hDy := hM.denom_pos hy
  rw [Matrix.det_fin_two] at hdet
  simp only [mobius]
  rw [div_lt_div_iff₀ hDx hDy]
  nlinarith [mul_pos (sub_pos.2 hxy) hslope]

/-- The defect of the chord inequality for a linear-fractional map. -/
private theorem mobius_chord_defect' (a b c d x y u : ℝ) (hx : c * x + d ≠ 0)
    (hy : c * y + d ≠ 0) (hz : c * (u * x + (1 - u) * y) + d ≠ 0) :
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

/-- A nonnegative Möbius map with a positive lower left entry and a positive determinant is
strictly concave on `[0, ∞)`. -/
theorem _root_.Maths.ConcaveCrossing.IsNonnegMobius.strictConcaveOn
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsNonnegMobius M) (h10 : 0 < M 1 0)
    (hdet : 0 < M.det) : StrictConcaveOn ℝ (Ici 0) (mobius M) := by
  refine ⟨convex_Ici 0, fun x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy u t hu ht hut => ?_⟩
  obtain rfl : t = 1 - u := by linarith
  simp only [smul_eq_mul, mobius]
  have hDx := hM.denom_pos hx
  have hDy := hM.denom_pos hy
  have hDz := hM.denom_pos (show 0 ≤ u * x + (1 - u) * y by positivity)
  have hdefect := mobius_chord_defect' (M 0 0) (M 0 1) (M 1 0) (M 1 1) x y u hDx.ne' hDy.ne'
    hDz.ne'
  rw [Matrix.det_fin_two] at hdet
  have hsq : 0 < (x - y) ^ 2 := by
    have : x - y ≠ 0 := sub_ne_zero.2 hxy
    positivity
  have hpos : 0 < u * (1 - u) * M 1 0 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) * (x - y) ^ 2
      / ((M 1 0 * x + M 1 1) * (M 1 0 * y + M 1 1)
        * (M 1 0 * (u * x + (1 - u) * y) + M 1 1)) := by
    have h1u : 0 < 1 - u := by linarith
    positivity
  linarith

/-- **The conjugate maps are strictly concave.**  With a positive rate and slope and
`λ b < 1 - g`, the conjugate Möbius map is strictly concave on `[0, ∞)`. -/
theorem strictConcaveOn_mobius_affineConjMatrix (hrate : 0 < rate) (hslope : 0 < slope)
    (hshift : 0 ≤ shift) (hlt : rate * shift < 1 - slope) :
    StrictConcaveOn ℝ (Ici 0) (mobius (affineConjMatrix rate slope shift)) := by
  have hlt' : rate * shift < 1 := by linarith
  refine (isNonnegMobius_affineConjMatrix hrate.le hslope.le hshift hlt.le hlt').strictConcaveOn
    ?_ (by rw [det_affineConjMatrix]; exact hslope)
  rw [(affineConjMatrix_apply (rate := rate) (slope := slope) (shift := shift)).2.2.1]
  exact mul_pos hrate (by linarith)

/-- **The choice `λ = 1 / (2 S)`.**  If the shift is below `(1 - g) S` and the slope is
positive, the conjugate map for the rate `1 / (2 S)` is strictly increasing and strictly concave
on `[0, ∞)`. -/
theorem strictMonoOn_and_strictConcaveOn_affineConjMatrix_inv_two_mul {bound : ℝ}
    (hbound : 0 < bound) (hslope : 0 < slope) (hshift : 0 ≤ shift)
    (hlt : shift < (1 - slope) * bound) :
    StrictMonoOn (mobius (affineConjMatrix (2 * bound)⁻¹ slope shift)) (Ici 0) ∧
      StrictConcaveOn ℝ (Ici 0) (mobius (affineConjMatrix (2 * bound)⁻¹ slope shift)) := by
  have hrate : 0 < (2 * bound)⁻¹ := by positivity
  have hg1 : 0 < 1 - slope := by
    by_contra hneg
    nlinarith
  have hkey : (2 * bound)⁻¹ * shift < 1 - slope := by
    rw [inv_mul_lt_iff₀ (by positivity)]
    nlinarith
  exact ⟨strictMonoOn_mobius_affineConjMatrix hrate.le hslope hshift hkey.le (by linarith),
    strictConcaveOn_mobius_affineConjMatrix hrate hslope hshift hkey⟩

/-- **The Riccati normal form.**  A matrix `!![A, B; C, D]` with `A, B, C > 0` and positive
determinant `AD - BC`, so that `D > 0` too, has the Möbius map of the Riccati matrix
`!![r g, r q; g, q + r]` for some `g, q, r > 0`: with `r = A / C` and `k = r / (D - B / r)`, the
matrix is `k⁻¹` times the Riccati matrix of `g = k C` and `q = k B / r`. -/
theorem exists_riccati_of_pos {M : Matrix (Fin 2) (Fin 2) ℝ} (h00 : 0 < M 0 0) (h01 : 0 < M 0 1)
    (h10 : 0 < M 1 0) (hdet : M 0 1 * M 1 0 < M 0 0 * M 1 1) :
    ∃ g q r : ℝ, 0 < g ∧ 0 < q ∧ 0 < r ∧ mobius M = mobius !![r * g, r * q; g, q + r] := by
  set A := M 0 0
  set B := M 0 1
  set C := M 1 0
  set D := M 1 1
  set r := A / C with hr_def
  have hr : 0 < r := div_pos h00 h10
  have hrC : r * C = A := div_mul_cancel₀ A h10.ne'
  have hDr : 0 < D - B / r := by
    rw [hr_def, div_div_eq_mul_div, sub_pos, div_lt_iff₀ h00]
    linarith
  set k := r / (D - B / r) with hk_def
  have hk : 0 < k := div_pos hr hDr
  have hkr : k * (D - B / r) = r := div_mul_cancel₀ r hDr.ne'
  refine ⟨k * C, k * B / r, r, mul_pos hk h10, div_pos (mul_pos hk h01) hr, hr,
    funext fun x => ?_⟩
  have e1 : r * (k * C) * x + r * (k * B / r) = k * (A * x + B) := by
    rw [← hrC]
    field_simp
  have e2 : k * C * x + (k * B / r + r) = k * (C * x + D) := by
    linear_combination (-1 : ℝ) * hkr
  change (A * x + B) / (C * x + D) =
    (r * (k * C) * x + r * (k * B / r)) / (k * C * x + (k * B / r + r))
  rw [e1, e2, mul_div_mul_left _ _ hk.ne']

/-- **The Riccati normal form over the rationals.**  Under the hypotheses of
`Maths.Transport.exists_riccati_of_pos`, if the entries are rational then so are `g`, `q` and
`r`. -/
theorem exists_rat_riccati_of_pos {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hrat : ∀ i j, ∃ x : ℚ, M i j = x) (h00 : 0 < M 0 0) (h01 : 0 < M 0 1) (h10 : 0 < M 1 0)
    (hdet : M 0 1 * M 1 0 < M 0 0 * M 1 1) :
    ∃ g q r : ℚ, 0 < g ∧ 0 < q ∧ 0 < r ∧
      mobius M = mobius !![(r : ℝ) * g, r * q; g, q + r] := by
  obtain ⟨A, hA⟩ := hrat 0 0
  obtain ⟨B, hB⟩ := hrat 0 1
  obtain ⟨C, hC⟩ := hrat 1 0
  obtain ⟨D, hD⟩ := hrat 1 1
  rw [hA] at h00
  rw [hB] at h01
  rw [hC] at h10
  rw [hA, hB, hC, hD] at hdet
  have hA0 : 0 < A := by exact_mod_cast h00
  have hB0 : 0 < B := by exact_mod_cast h01
  have hC0 : 0 < C := by exact_mod_cast h10
  have hdet' : B * C < A * D := by exact_mod_cast hdet
  set r : ℚ := A / C with hr_def
  have hr : 0 < r := div_pos hA0 hC0
  have hrC : r * C = A := div_mul_cancel₀ A hC0.ne'
  have hDr : 0 < D - B / r := by
    rw [hr_def, div_div_eq_mul_div, sub_pos, div_lt_iff₀ hA0]
    linarith
  set k : ℚ := r / (D - B / r) with hk_def
  have hk : 0 < k := div_pos hr hDr
  have hkr : k * (D - B / r) = r := div_mul_cancel₀ r hDr.ne'
  refine ⟨k * C, k * B / r, r, mul_pos hk hC0, div_pos (mul_pos hk hB0) hr, hr,
    funext fun x => ?_⟩
  have hrC' : (r : ℝ) * C = A := by exact_mod_cast hrC
  have hkr' : (k : ℝ) * (D - B / r) = r := by exact_mod_cast hkr
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have e1 : (r : ℝ) * ((k * C : ℚ) : ℝ) * x + r * ((k * B / r : ℚ) : ℝ) = k * (A * x + B) := by
    push_cast
    rw [← hrC']
    field_simp
  have e2 : ((k * C : ℚ) : ℝ) * x + ((k * B / r : ℚ) : ℝ) + r = k * (C * x + D) := by
    push_cast
    linear_combination (-1 : ℝ) * hkr'
  change (M 0 0 * x + M 0 1) / (M 1 0 * x + M 1 1) =
    ((r : ℝ) * ((k * C : ℚ) : ℝ) * x + r * ((k * B / r : ℚ) : ℝ)) /
      (((k * C : ℚ) : ℝ) * x + (((k * B / r : ℚ) : ℝ) + r))
  rw [hA, hB, hC, hD, e1, ← add_assoc, e2, mul_div_mul_left _ _ hk']

/-! ### The chart on `[0, ∞]` -/

/-- The Möbius chart on `[0, ∞]`, through the real part. -/
def chartValue (rate : ℝ) (value : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (mobiusChart rate value.toReal)

/-- The Möbius chart applied to a family at every vertex. -/
def chartFamily (rate : ℝ) (family : V → ℝ≥0∞) (vertex : V) : ℝ≥0∞ :=
  chartValue rate (family vertex)

/-- The chart fixes `0`. -/
@[simp] theorem chartValue_zero : chartValue rate 0 = 0 := by
  simp [chartValue, mobiusChart]

variable {bound : ℝ}

/-- Values in the box `[0, S]` are finite, with real part at most `S`. -/
theorem toReal_le_of_le_ofReal (hbound : 0 ≤ bound) {value : ℝ≥0∞}
    (hvalue : value ≤ ENNReal.ofReal bound) : value ≠ ∞ ∧ value.toReal ≤ bound :=
  ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvalue, ENNReal.toReal_le_of_le_ofReal hbound hvalue⟩

/-- On the box `[0, S]` with `λ S < 1` and `λ ≥ 0`, the chart is order-reflecting and
order-preserving. -/
theorem chartValue_le_chartValue_iff (hrate : 0 ≤ rate) (hbound : 0 ≤ bound)
    (hrateS : rate * bound < 1) {value value' : ℝ≥0∞} (hvalue : value ≤ ENNReal.ofReal bound)
    (hvalue' : value' ≤ ENNReal.ofReal bound) :
    chartValue rate value ≤ chartValue rate value' ↔ value ≤ value' := by
  obtain ⟨hne, hle⟩ := toReal_le_of_le_ofReal hbound hvalue
  obtain ⟨hne', hle'⟩ := toReal_le_of_le_ofReal hbound hvalue'
  have hr : rate * value.toReal < 1 := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left hle hrate) hrateS
  have hr' : rate * value'.toReal < 1 := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left hle' hrate) hrateS
  rw [chartValue, chartValue, ENNReal.ofReal_le_ofReal_iff
    (mobiusChart_nonneg ENNReal.toReal_nonneg hr'), ← not_lt,
    mobiusChart_lt_mobiusChart_iff hr' hr, not_lt,
    ENNReal.toReal_le_toReal hne hne']

/-- On the box the chart is injective. -/
theorem chartValue_injOn (hrate : 0 ≤ rate) (hbound : 0 ≤ bound) (hrateS : rate * bound < 1)
    {value value' : ℝ≥0∞} (hvalue : value ≤ ENNReal.ofReal bound)
    (hvalue' : value' ≤ ENNReal.ofReal bound)
    (heq : chartValue rate value = chartValue rate value') : value = value' :=
  le_antisymm ((chartValue_le_chartValue_iff hrate hbound hrateS hvalue hvalue').1 heq.le)
    ((chartValue_le_chartValue_iff hrate hbound hrateS hvalue' hvalue).1 heq.ge)

/-- The inverse chart on `[0, ∞]`, through the real part: `z ↦ z / (1 + λ z)`. -/
def chartInv (rate : ℝ) (value : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (value.toReal / (1 + rate * value.toReal))

/-- The inverse chart inverts the chart on finite values. -/
theorem chartValue_chartInv (hrate : 0 ≤ rate) {value : ℝ≥0∞} (hvalue : value ≠ ∞) :
    chartValue rate (chartInv rate value) = value := by
  have hpos : 0 < 1 + rate * value.toReal := by positivity
  rw [chartValue, chartInv, ENNReal.toReal_ofReal (by positivity),
    mobiusChart_div hrate ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hvalue]

/-- The inverse chart inverts the chart on `[0, 1 / λ)`. -/
theorem chartInv_chartValue {value : ℝ≥0∞} (hvalue : value ≠ ∞)
    (hrv : rate * value.toReal < 1) : chartInv rate (chartValue rate value) = value := by
  have hsub : 0 < 1 - rate * value.toReal := by linarith
  have hnonneg := mobiusChart_nonneg ENNReal.toReal_nonneg hrv
  rw [chartInv, chartValue, ENNReal.toReal_ofReal hnonneg, mobiusChart]
  have hden : 1 + rate * (value.toReal / (1 - rate * value.toReal)) =
      1 / (1 - rate * value.toReal) := by
    field_simp
    ring
  rw [hden, div_div_div_cancel_right₀ hsub.ne', div_one, ENNReal.ofReal_toReal hvalue]

/-- Below the chart of the box, the inverse chart lands in the box. -/
theorem chartInv_le (hrate : 0 ≤ rate) (hbound : 0 ≤ bound) (hrateS : rate * bound < 1)
    {value : ℝ≥0∞} (hvalue : value ≤ chartValue rate (ENNReal.ofReal bound)) :
    chartInv rate value ≤ ENNReal.ofReal bound := by
  have hS1 : 0 < 1 - rate * bound := by linarith
  have hz : value.toReal ≤ bound / (1 - rate * bound) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvalue
    rwa [ENNReal.toReal_ofReal hbound,
      ENNReal.toReal_ofReal (mobiusChart_nonneg hbound hrateS)] at h
  have hpos : 0 < 1 + rate * value.toReal := by
    have := ENNReal.toReal_nonneg (a := value)
    positivity
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ hpos]
  rw [le_div_iff₀ hS1] at hz
  nlinarith

/-! ### The conjugate network -/

section Network

variable (G : EdgeGraph V E) (rate : ℝ) (slope shift : E → ℝ≥0) (lower : V → ℝ≥0)

/-- The *conjugate network* of an affine network on the reverse of a game graph: the Möbius maps
of the conjugate matrices by the Möbius chart with rate `λ`, extended to `[0, ∞]`. -/
def chartConjugate : Transport G.reverse fun _ => ℝ≥0∞ :=
  (ofMobius G.reverse fun edge => affineConjMatrix rate (slope edge) (shift edge)).ennrealExtension

/-- The floors of the conjugate network: the charts of the floors. -/
def chartLower (vertex : V) : ℝ≥0∞ :=
  chartValue rate (lower vertex)

/-- The conjugate network has monotone edge maps. -/
theorem isMonotone_chartConjugate : (chartConjugate G rate slope shift).IsMonotone :=
  isMonotone_ennrealExtension _

variable {G rate slope shift lower}

/-- Zero floors stay zero. -/
theorem chartLower_zero : chartLower rate (0 : V → ℝ≥0) = 0 :=
  funext fun _ => by simp [chartLower]

section Box

variable {bound : ℝ} (hrate : 0 ≤ rate) (hbound : 0 < bound) (hrateS : rate * bound < 1)
  (hlower : ∀ vertex, (lower vertex : ℝ) ≤ bound)
  (hbox : ∀ edge, (slope edge : ℝ) * bound + shift edge ≤ bound)

include hrate hbound hrateS hbox in
/-- Under the box condition the conjugate matrices are nonnegative Möbius matrices. -/
theorem isNonnegMobius_affineConjMatrix_of_box (edge : E) :
    IsNonnegMobius (affineConjMatrix rate (slope edge) (shift edge)) := by
  have hb := hbox edge
  have hg := (slope edge).coe_nonneg
  have hs := (shift edge).coe_nonneg
  have h1 : (shift edge : ℝ) ≤ (1 - slope edge) * bound := by linarith
  have hg1 : 0 ≤ 1 - (slope edge : ℝ) := by
    by_contra hneg
    nlinarith
  refine isNonnegMobius_affineConjMatrix hrate hg hs ?_ ?_
  · calc rate * shift edge ≤ rate * ((1 - slope edge) * bound) :=
          mul_le_mul_of_nonneg_left h1 hrate
      _ = (1 - slope edge) * (rate * bound) := by ring
      _ ≤ (1 - slope edge) * 1 := mul_le_mul_of_nonneg_left hrateS.le hg1
      _ = 1 - slope edge := mul_one _
  · calc rate * shift edge ≤ rate * bound := mul_le_mul_of_nonneg_left (by nlinarith) hrate
      _ < 1 := hrateS

include hbound hbox in
/-- The affine maps keep the box `[0, S]`. -/
theorem affine_le_ofReal {value : ℝ≥0∞} (hvalue : value ≤ ENNReal.ofReal bound) (edge : E) :
    (slope edge : ℝ≥0∞) * value + shift edge ≤ ENNReal.ofReal bound := by
  calc (slope edge : ℝ≥0∞) * value + shift edge
      ≤ (slope edge : ℝ≥0∞) * ENNReal.ofReal bound + shift edge := by gcongr
    _ = ENNReal.ofReal ((slope edge : ℝ) * bound + shift edge) := by
        rw [ENNReal.ofReal_add (mul_nonneg (slope edge).coe_nonneg hbound.le)
          (shift edge).coe_nonneg,
          ENNReal.ofReal_mul (slope edge).coe_nonneg, ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_coe_nnreal]
    _ ≤ ENNReal.ofReal bound := ENNReal.ofReal_le_ofReal (hbox edge)

include hbound hlower hbox in
/-- On the box every option of the affine network has a value in the box. -/
theorem minOptionValue_le_ofReal {family : V → ℝ≥0∞}
    (hfamily : family ≤ fun _ => ENNReal.ofReal bound) (vertex : V)
    (option : Option (IncomingAt (G := G.reverse) vertex)) :
    (reverseAffine G slope shift).minOptionValue (fun vertex => (lower vertex : ℝ≥0∞)) family
      vertex option ≤ ENNReal.ofReal bound := by
  rcases option with _ | ⟨edge, rfl⟩
  · change (lower vertex : ℝ≥0∞) ≤ _
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hlower vertex)
  · exact affine_le_ofReal hbound hbox (hfamily _) edge

include hbound hlower hbox in
/-- On the box every strategy operator of the affine network stays in the box. -/
theorem maxStrategyBellman_le_ofReal {family : V → ℝ≥0∞}
    (hfamily : family ≤ fun _ => ENNReal.ofReal bound) (strategy : MaxStrategy G.reverse) :
    (reverseAffine G slope shift).maxStrategyBellman (fun vertex => (lower vertex : ℝ≥0∞))
      strategy family ≤ fun _ => ENNReal.ofReal bound := fun vertex => by
  rw [maxStrategyBellman_apply]
  exact minOptionValue_le_ofReal hbound hlower hbox hfamily vertex _

include hrate hbound hrateS hbox in
/-- **The chart commutes with the option values.**  On the box, the value of an option of the
conjugate network at the chart of a family is the chart of its value in the affine network. -/
theorem minOptionValue_chartConjugate {family : V → ℝ≥0∞}
    (hfamily : family ≤ fun _ => ENNReal.ofReal bound) (vertex : V)
    (option : Option (IncomingAt (G := G.reverse) vertex)) :
    (chartConjugate G rate slope shift).minOptionValue (chartLower rate lower)
        (chartFamily rate family) vertex option =
      chartValue rate ((reverseAffine G slope shift).minOptionValue
        (fun vertex => (lower vertex : ℝ≥0∞)) family vertex option) := by
  rcases option with _ | ⟨edge, rfl⟩
  · rfl
  · change (chartConjugate G rate slope shift).edgeMap edge
        (chartValue rate (family (G.target edge))) =
      chartValue rate ((slope edge : ℝ≥0∞) * family (G.target edge) + shift edge)
    obtain ⟨hne, hle⟩ := toReal_le_of_le_ofReal hbound.le (hfamily (G.target edge))
    have hrx : rate * (family (G.target edge)).toReal < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle hrate) hrateS
    have hM := isNonnegMobius_affineConjMatrix_of_box hrate hbound hrateS hbox edge
    rw [chartValue, chartConjugate, ennrealExtension_edgeMap_ofReal (by exact hM.monotoneOn)
      (mobiusChart_nonneg ENNReal.toReal_nonneg hrx), ofMobius_edgeMap,
      mobius_affineConjMatrix_mobiusChart hrx, chartValue,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hne) ENNReal.coe_ne_top,
      ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]

include hrate hbound hrateS hbox in
/-- On the box, the chart commutes with every strategy operator. -/
theorem maxStrategyBellman_chartConjugate {family : V → ℝ≥0∞}
    (hfamily : family ≤ fun _ => ENNReal.ofReal bound) (strategy : MaxStrategy G.reverse) :
    (chartConjugate G rate slope shift).maxStrategyBellman (chartLower rate lower) strategy
        (chartFamily rate family) =
      chartFamily rate ((reverseAffine G slope shift).maxStrategyBellman
        (fun vertex => (lower vertex : ℝ≥0∞)) strategy family) := funext fun vertex => by
  rw [chartFamily, maxStrategyBellman_apply, maxStrategyBellman_apply]
  exact minOptionValue_chartConjugate hrate hbound hrateS hbox hfamily vertex _

include hrate hbound hrateS in
/-- On the box the chart of families is order-preserving and order-reflecting. -/
theorem chartFamily_le_chartFamily_iff {family family' : V → ℝ≥0∞}
    (hfamily : family ≤ fun _ => ENNReal.ofReal bound)
    (hfamily' : family' ≤ fun _ => ENNReal.ofReal bound) :
    chartFamily rate family ≤ chartFamily rate family' ↔ family ≤ family' :=
  ⟨fun h vertex => (chartValue_le_chartValue_iff hrate hbound.le hrateS (hfamily vertex)
      (hfamily' vertex)).1 (h vertex),
    fun h vertex => (chartValue_le_chartValue_iff hrate hbound.le hrateS (hfamily vertex)
      (hfamily' vertex)).2 (h vertex)⟩

include hrate hbound hrateS hlower hbox in
/-- **The chart preserves every comparison of options.**  On the box, one option is at most
another in the conjugate network at the chart of a family exactly when it is in the affine
network at the family. -/
theorem minOptionValue_chartConjugate_le_iff {family : V → ℝ≥0∞}
    (hfamily : family ≤ fun _ => ENNReal.ofReal bound) (vertex : V)
    (option option' : Option (IncomingAt (G := G.reverse) vertex)) :
    (chartConjugate G rate slope shift).minOptionValue (chartLower rate lower)
        (chartFamily rate family) vertex option ≤
      (chartConjugate G rate slope shift).minOptionValue (chartLower rate lower)
        (chartFamily rate family) vertex option' ↔
      (reverseAffine G slope shift).minOptionValue (fun vertex => (lower vertex : ℝ≥0∞)) family
          vertex option ≤
        (reverseAffine G slope shift).minOptionValue (fun vertex => (lower vertex : ℝ≥0∞))
          family vertex option' := by
  rw [minOptionValue_chartConjugate hrate hbound hrateS hbox hfamily,
    minOptionValue_chartConjugate hrate hbound hrateS hbox hfamily]
  exact chartValue_le_chartValue_iff hrate hbound.le hrateS
    (minOptionValue_le_ofReal hbound hlower hbox hfamily vertex _)
    (minOptionValue_le_ofReal hbound hlower hbox hfamily vertex _)

include hrate hbound hrateS hlower hbox in
/-- On the box, a strategy is tight in the conjugate network at the chart of a family exactly
when it is tight in the affine network at the family. -/
theorem isTightMaxStrategy_chartConjugate_iff {family : V → ℝ≥0∞}
    (hfamily : family ≤ fun _ => ENNReal.ofReal bound) (strategy : MaxStrategy G.reverse) :
    (chartConjugate G rate slope shift).IsTightMaxStrategy (chartLower rate lower) strategy
        (chartFamily rate family) ↔
      (reverseAffine G slope shift).IsTightMaxStrategy (fun vertex => (lower vertex : ℝ≥0∞))
        strategy family := by
  refine forall_congr' fun vertex => ?_
  rw [minOptionValue_eq_bellman_iff, minOptionValue_eq_bellman_iff]
  exact forall_congr' fun option =>
    minOptionValue_chartConjugate_le_iff hrate hbound hrateS hlower hbox hfamily vertex _ _

include hrate hbound hrateS hlower hbox in
/-- **The chart commutes with evaluation.**  For a family in the box that is a post-fixed point
of the operator of a strategy, the value of the strategy in the conjugate network above the chart
of the family is the chart of its value in the affine network. -/
theorem maxStrategyValue_chartConjugate {family : V → ℝ≥0∞}
    (hfamily : family ≤ fun _ => ENNReal.ofReal bound) {strategy : MaxStrategy G.reverse}
    (hpost : family ≤ (reverseAffine G slope shift).maxStrategyBellman
      (fun vertex => (lower vertex : ℝ≥0∞)) strategy family) :
    (chartConjugate G rate slope shift).maxStrategyValue (chartLower rate lower) strategy
        (chartFamily rate family) =
      chartFamily rate ((reverseAffine G slope shift).maxStrategyValue
        (fun vertex => (lower vertex : ℝ≥0∞)) strategy family) := by
  set T := reverseAffine G slope shift
  set T' := chartConjugate G rate slope shift
  set L : V → ℝ≥0∞ := fun vertex => (lower vertex : ℝ≥0∞)
  set L' := chartLower rate lower
  set box : V → ℝ≥0∞ := fun _ => ENNReal.ofReal bound
  have hmono := isMonotone_reverseAffine G slope shift
  have hmono' := isMonotone_chartConjugate G rate slope shift
  have hboxpre := maxStrategyBellman_le_ofReal hbound hlower hbox (le_refl box) strategy
  set y := T.maxStrategyValue L strategy family
  have hybox : y ≤ box := maxStrategyValue_le_of_maxStrategyBellman_le hfamily hboxpre
  have hyfix : T.maxStrategyBellman L strategy y = y :=
    maxStrategyBellman_maxStrategyValue hmono hpost
  have hxy : family ≤ y := le_maxStrategyValue strategy family
  have hcfix : T'.maxStrategyBellman L' strategy (chartFamily rate y) = chartFamily rate y := by
    rw [maxStrategyBellman_chartConjugate hrate hbound hrateS hbox hybox, hyfix]
  have hle : T'.maxStrategyValue L' strategy (chartFamily rate family) ≤ chartFamily rate y :=
    maxStrategyValue_le_of_maxStrategyBellman_le
      ((chartFamily_le_chartFamily_iff hrate hbound hrateS hfamily hybox).2 hxy) hcfix.le
  refine le_antisymm hle ?_
  set z := T'.maxStrategyValue L' strategy (chartFamily rate family)
  have hpost' : chartFamily rate family ≤
      T'.maxStrategyBellman L' strategy (chartFamily rate family) := by
    rw [maxStrategyBellman_chartConjugate hrate hbound hrateS hbox hfamily]
    exact (chartFamily_le_chartFamily_iff hrate hbound hrateS hfamily
      (maxStrategyBellman_le_ofReal hbound hlower hbox hfamily strategy)).2 hpost
  have hzfix : T'.maxStrategyBellman L' strategy z = z :=
    maxStrategyBellman_maxStrategyValue hmono' hpost'
  have hzfin : ∀ vertex, z vertex ≠ ∞ := fun vertex =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle vertex)
  set w : V → ℝ≥0∞ := fun vertex => chartInv rate (z vertex)
  have hwz : chartFamily rate w = z :=
    funext fun vertex => chartValue_chartInv hrate (hzfin vertex)
  have hwbox : w ≤ box := fun vertex => chartInv_le hrate hbound.le hrateS
    ((hle vertex).trans ((chartValue_le_chartValue_iff hrate hbound.le hrateS (hybox vertex)
      le_rfl).2 (hybox vertex)))
  have hwfix : T.maxStrategyBellman L strategy w = w := by
    funext vertex
    refine chartValue_injOn hrate hbound.le hrateS
      (maxStrategyBellman_le_ofReal hbound hlower hbox hwbox strategy vertex) (hwbox vertex) ?_
    have := congrFun (maxStrategyBellman_chartConjugate (lower := lower) hrate hbound hrateS hbox
      hwbox strategy) vertex
    change chartFamily rate (T.maxStrategyBellman L strategy w) vertex = chartFamily rate w vertex
    rw [← this, hwz, hzfix, ← hwz]
  have hxw : family ≤ w := (chartFamily_le_chartFamily_iff hrate hbound hrateS hfamily hwbox).1
    (hwz ▸ le_maxStrategyValue strategy (chartFamily rate family))
  have hyw : y ≤ w := maxStrategyValue_le_of_maxStrategyBellman_le hxw hwfix.le
  rw [← hwz]
  exact (chartFamily_le_chartFamily_iff hrate hbound hrateS hybox hwbox).2 hyw

include hrate hbound hrateS hlower hbox in
/-- **The conjugate network has the same strategy-iteration run.**  Let `next` be a tight
improvement rule for the affine network, and `next'` an improvement rule for the conjugate
network agreeing with it through the chart on the box: `next' σ (h x) = next σ x` whenever
`x ≤ S`.  Started at a strategy and a family in the box that is a post-fixed point of the Bellman
operator, and at the same strategy with the chart of the family, strategy iteration on the
conjugate network makes the same improvements, and its iterates are the charts of the affine
iterates. -/
theorem maxStrategyIterate_chartConjugate
    {next : MaxStrategy G.reverse → (V → ℝ≥0∞) → MaxStrategy G.reverse}
    (hnext : ∀ strategy family, (reverseAffine G slope shift).IsTightMaxStrategy
      (fun vertex => (lower vertex : ℝ≥0∞)) (next strategy family) family)
    {next' : MaxStrategy G.reverse → (V → ℝ≥0∞) → MaxStrategy G.reverse}
    (hnext' : ∀ strategy family, (family ≤ fun _ => ENNReal.ofReal bound) →
      next' strategy (chartFamily rate family) = next strategy family)
    {start : MaxStrategy G.reverse × (V → ℝ≥0∞)}
    (hstart : start.2 ≤ (reverseAffine G slope shift).bellman
      (fun vertex => (lower vertex : ℝ≥0∞)) start.2)
    (hstart' : start.2 ≤ fun _ => ENNReal.ofReal bound) (k : ℕ) :
    (chartConjugate G rate slope shift).maxStrategyIterate
        (isMonotone_chartConjugate G rate slope shift) (chartLower rate lower) next'
        (start.1, chartFamily rate start.2) k =
      (((reverseAffine G slope shift).maxStrategyIterate (isMonotone_reverseAffine G slope shift)
          (fun vertex => (lower vertex : ℝ≥0∞)) next start k).1,
        chartFamily rate ((reverseAffine G slope shift).maxStrategyIterate
          (isMonotone_reverseAffine G slope shift) (fun vertex => (lower vertex : ℝ≥0∞)) next
          start k).2) := by
  set T := reverseAffine G slope shift
  set L : V → ℝ≥0∞ := fun vertex => (lower vertex : ℝ≥0∞)
  have hmono := isMonotone_reverseAffine G slope shift
  have hmono' := isMonotone_chartConjugate G rate slope shift
  -- The affine iterates stay in the box and are post-fixed points of the Bellman operator.
  have hbox' : ∀ k, (T.maxStrategyIterate hmono L next start k).2 ≤
      fun _ => ENNReal.ofReal bound := by
    intro k
    induction k with
    | zero => exact hstart'
    | succ k ih =>
      rw [maxStrategyIterate_succ hmono k]
      exact maxStrategyValue_le_of_maxStrategyBellman_le ih
        (maxStrategyBellman_le_ofReal hbound hlower hbox le_rfl _)
  have hpost : ∀ k, (T.maxStrategyIterate hmono L next start k).2 ≤
      T.bellman L (T.maxStrategyIterate hmono L next start k).2 :=
    StrategyIteration.le_map_iterate (F := bellmanOrderHom hmono L)
      (fun strategy family => maxStrategyBellman_le_bellman strategy family)
      (maxStrategyBellmanOrderHom_next hmono hnext) hstart
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [maxStrategyIterate_succ hmono' k, ih, maxStrategyIterate_succ hmono k]
    dsimp only
    rw [hnext' _ _ (hbox' k)]
    refine Prod.ext rfl ?_
    exact maxStrategyValue_chartConjugate hrate hbound hrateS hlower hbox (hbox' k)
      ((hnext _ _).le_maxStrategyBellman (hpost k))

variable (rate) in
/-- An improvement rule read through the inverse chart: at a family `z` it applies the rule to
the family `z / (1 + λ z)`. -/
def chartRule (next : MaxStrategy G.reverse → (V → ℝ≥0∞) → MaxStrategy G.reverse)
    (strategy : MaxStrategy G.reverse) (family : V → ℝ≥0∞) : MaxStrategy G.reverse :=
  next strategy fun vertex => chartInv rate (family vertex)

include hrate hbound hrateS in
/-- On the chart of the box, the rule read through the inverse chart is the original rule. -/
theorem chartRule_chartFamily
    (next : MaxStrategy G.reverse → (V → ℝ≥0∞) → MaxStrategy G.reverse)
    (strategy : MaxStrategy G.reverse) {family : V → ℝ≥0∞}
    (hfamily : family ≤ fun _ => ENNReal.ofReal bound) :
    chartRule rate next strategy (chartFamily rate family) = next strategy family := by
  rw [chartRule]
  congr 1
  funext vertex
  obtain ⟨hne, hle⟩ := toReal_le_of_le_ofReal hbound.le (hfamily vertex)
  exact chartInv_chartValue hne (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle hrate) hrateS)

include hrate hbound hrateS hlower hbox in
/-- **Howard's rule through the chart.**  If `next` is Howard's rule for the affine network, then
at the chart of every family in the box the rule read through the inverse chart returns a
strategy tight for the conjugate network, and keeps every option tight there: it is Howard's rule
for the conjugate network at every family the run visits. -/
theorem IsHowardRule.chartRule_chartFamily
    {next : MaxStrategy G.reverse → (V → ℝ≥0∞) → MaxStrategy G.reverse}
    (hnext : (reverseAffine G slope shift).IsHowardRule (fun vertex => (lower vertex : ℝ≥0∞))
      next) (strategy : MaxStrategy G.reverse) {family : V → ℝ≥0∞}
    (hfamily : family ≤ fun _ => ENNReal.ofReal bound) :
    (chartConjugate G rate slope shift).IsTightMaxStrategy (chartLower rate lower)
        (chartRule rate next strategy (chartFamily rate family)) (chartFamily rate family) ∧
      ∀ vertex, (chartConjugate G rate slope shift).minOptionValue (chartLower rate lower)
          (chartFamily rate family) vertex (strategy vertex) =
          (chartConjugate G rate slope shift).bellman (chartLower rate lower)
            (chartFamily rate family) vertex →
        chartRule rate next strategy (chartFamily rate family) vertex = strategy vertex := by
  rw [Transport.chartRule_chartFamily hrate hbound hrateS next strategy hfamily]
  refine ⟨(isTightMaxStrategy_chartConjugate_iff hrate hbound hrateS hlower hbox hfamily _).2
    (hnext.isTightMaxStrategy strategy family), fun vertex htight => ?_⟩
  refine hnext.eq_of_minOptionValue_eq strategy family vertex
    (minOptionValue_eq_bellman_iff.2 fun option => ?_)
  exact (minOptionValue_chartConjugate_le_iff hrate hbound hrateS hlower hbox hfamily vertex _
    _).1 (minOptionValue_eq_bellman_iff.1 htight option)

include hrate hbound hrateS hlower hbox in
/-- **The run of Howard's rule through the chart.**  If `next` is Howard's rule for the affine
network, strategy iteration on the conjugate network with the rule read through the inverse
chart, from the same strategy and the chart of a family in the box that is a post-fixed point of
the Bellman operator, makes the same improvements and has the charts of the affine iterates. -/
theorem IsHowardRule.maxStrategyIterate_chartConjugate
    {next : MaxStrategy G.reverse → (V → ℝ≥0∞) → MaxStrategy G.reverse}
    (hnext : (reverseAffine G slope shift).IsHowardRule (fun vertex => (lower vertex : ℝ≥0∞))
      next) {start : MaxStrategy G.reverse × (V → ℝ≥0∞)}
    (hstart : start.2 ≤ (reverseAffine G slope shift).bellman
      (fun vertex => (lower vertex : ℝ≥0∞)) start.2)
    (hstart' : start.2 ≤ fun _ => ENNReal.ofReal bound) (k : ℕ) :
    (chartConjugate G rate slope shift).maxStrategyIterate
        (isMonotone_chartConjugate G rate slope shift) (chartLower rate lower)
        (chartRule rate next) (start.1, chartFamily rate start.2) k =
      (((reverseAffine G slope shift).maxStrategyIterate (isMonotone_reverseAffine G slope shift)
          (fun vertex => (lower vertex : ℝ≥0∞)) next start k).1,
        chartFamily rate ((reverseAffine G slope shift).maxStrategyIterate
          (isMonotone_reverseAffine G slope shift) (fun vertex => (lower vertex : ℝ≥0∞)) next
          start k).2) :=
  Transport.maxStrategyIterate_chartConjugate hrate hbound hrateS hlower hbox
    hnext.isTightMaxStrategy (fun strategy _ hfamily =>
      Transport.chartRule_chartFamily hrate hbound hrateS next strategy hfamily) hstart hstart' k

end Box

end Network

end Maths.Transport

