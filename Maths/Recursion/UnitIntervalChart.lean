/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Recursion.ConcaveMultiplier
public import Maths.Recursion.MobiusConjugation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Möbius self-maps of the unit interval in normal form

The interval chart `χ = Maths.ConcaveCrossing.intervalChart 0 1`, the map `y ↦ y / (y + 1)`, is
an increasing bijection from `[0, ∞)` onto `[0, 1)`; its inverse `p ↦ p / (1 - p)` (the odds of
`p`) is the map of the adjugate, and the top `1` of the unit interval corresponds to the point at
infinity.  A linear-fractional map `T p = (a p + b) / (c p + d)` of the unit interval conjugates
to the map of

`S = adjugate χ * A * χ = !![a + b, b; c + d - a - b, d - b]`

(`Maths.ConcaveCrossing.adjugate_intervalChart_zero_one_mul_mul`), with the same determinant
(`Maths.ConcaveCrossing.det_adjugate_intervalChart_zero_one_mul_mul`).  The two ends of the unit
interval are read off the matrix `S`.

1. `S` fixes `0`, that is `b_S = 0`, exactly when `T 0 = 0`; and `S` fixes `∞`, that is
   `c_S = 0 < a_S`, exactly when `T 1 = 1`
   (`Maths.ConcaveCrossing.mobius_conj_zero_eq_zero_iff`,
   `Maths.ConcaveCrossing.conj_one_zero_eq_zero_iff`).
2. When `T 0 = 0`, the ratio `a_S / d_S`, which is the derivative of `mobius S` at `0`, is the
   derivative `T' 0` (`Maths.ConcaveCrossing.conj_div_eq_deriv_zero`).
3. When `T 1 = 1`, the inverse ratio `d_S / a_S` is the derivative `T' 1`
   (`Maths.ConcaveCrossing.conj_div_eq_deriv_one`).

A map fixing both ends is linear in the chart, with matrix `!![a, 0; 0, d]`
(`Maths.ConcaveCrossing.adjugate_intervalChart_zero_one_mul_mul_of_fixes_ends`); the Bayes
update `p ↦ L p / ((L - 1) p + 1)` with likelihood ratio `L` becomes `y ↦ L y`.  An affine map
`p ↦ t p + s` of the unit interval with `t, s ≥ 0`, `t + s ≤ 1` and `s < 1`, such as a mixture
`p ↦ t p + (1 - t) a` with a base value `a`, conjugates to a nonnegative Möbius map
(`Maths.ConcaveCrossing.isNonnegMobius_conj_of_affine`); the excluded case `s = 1` is the
constant `1`, the point at infinity of the chart.

## Main results

* `Maths.ConcaveCrossing.adjugate_intervalChart_zero_one_mul_mul` - the conjugate by the chart
  of the unit interval.
* `Maths.ConcaveCrossing.det_adjugate_intervalChart_zero_one_mul_mul` - it has the same
  determinant.
* `Maths.ConcaveCrossing.mobius_conj_zero_eq_zero_iff` - the conjugate fixes `0` exactly when
  `T 0 = 0`.
* `Maths.ConcaveCrossing.conj_one_zero_eq_zero_iff` - the conjugate fixes `∞` exactly when
  `T 1 = 1`.
* `Maths.ConcaveCrossing.conj_div_eq_deriv_zero`, `Maths.ConcaveCrossing.conj_div_eq_deriv_one`
  - the diagonal ratios of the conjugate are the derivatives of `T` at the fixed ends.
* `Maths.ConcaveCrossing.adjugate_intervalChart_zero_one_mul_mul_of_fixes_ends` - a map fixing
  both ends is linear in the chart.
* `Maths.ConcaveCrossing.isNonnegMobius_conj_of_affine` - affine maps of the unit interval
  conjugate to nonnegative Möbius maps.
* `Maths.ConcaveCrossing.mobius_of_one_zero_eq_zero`,
  `Maths.ConcaveCrossing.IsNonnegMobius.continuousOn_mobius` - a linear-fractional map with
  `c = 0` is affine, and a nonnegative Möbius map is continuous on `[0, ∞)`.

## Tags

Möbius transformation, linear-fractional map, odds, Bayes update, likelihood ratio, chart,
normal form
-/

@[expose] public section

noncomputable section

namespace Maths.ConcaveCrossing

open Matrix

/-- **The chart of the unit interval.**  Conjugating `mobius A` by the chart `y ↦ y / (y + 1)`
gives the matrix `!![a + b, b; c + d - a - b, d - b]`. -/
theorem adjugate_intervalChart_zero_one_mul_mul (A : Matrix (Fin 2) (Fin 2) ℝ) :
    adjugate (intervalChart 0 1) * A * intervalChart 0 1 =
      !![A 0 0 + A 0 1, A 0 1; A 1 0 + A 1 1 - A 0 0 - A 0 1, A 1 1 - A 0 1] := by
  rw [adjugate_intervalChart, intervalChart]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> ring

/-- The conjugate by the chart of the unit interval has the same determinant. -/
theorem det_adjugate_intervalChart_zero_one_mul_mul (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (adjugate (intervalChart 0 1) * A * intervalChart 0 1).det = A.det := by
  rw [adjugate_intervalChart_zero_one_mul_mul, det_fin_two_of, det_fin_two]
  ring

/-- The entries of the conjugate by the chart of the unit interval. -/
private theorem conj_entries (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (adjugate (intervalChart 0 1) * A * intervalChart 0 1) 0 0 = A 0 0 + A 0 1 ∧
      (adjugate (intervalChart 0 1) * A * intervalChart 0 1) 0 1 = A 0 1 ∧
      (adjugate (intervalChart 0 1) * A * intervalChart 0 1) 1 0 =
        A 1 0 + A 1 1 - A 0 0 - A 0 1 ∧
      (adjugate (intervalChart 0 1) * A * intervalChart 0 1) 1 1 = A 1 1 - A 0 1 := by
  rw [adjugate_intervalChart_zero_one_mul_mul]
  simp

/-- **The lower end.**  When `d ≠ 0` and `d ≠ b`, the conjugate by the chart of the unit interval
fixes `0` exactly when `T 0 = 0`; in coordinates both say `b = 0`. -/
theorem mobius_conj_zero_eq_zero_iff {A : Matrix (Fin 2) (Fin 2) ℝ} (hd : A 1 1 ≠ 0)
    (hdb : A 1 1 ≠ A 0 1) :
    mobius (adjugate (intervalChart 0 1) * A * intervalChart 0 1) 0 = 0 ↔ mobius A 0 = 0 := by
  obtain ⟨-, h01, -, h11⟩ := conj_entries A
  simp only [mobius, mul_zero, zero_add, h01, h11, div_eq_zero_iff, sub_eq_zero, hd, or_false]
  exact or_iff_left fun h => hdb h

/-- **The upper end.**  When `c + d > 0`, the conjugate by the chart of the unit interval has
`c_S = 0 < a_S`, so that its extension to `[0, ∞]` fixes `∞`, exactly when `T 1 = 1`. -/
theorem conj_one_zero_eq_zero_iff {A : Matrix (Fin 2) (Fin 2) ℝ} (hcd : 0 < A 1 0 + A 1 1) :
    (adjugate (intervalChart 0 1) * A * intervalChart 0 1) 1 0 = 0 ∧
        0 < (adjugate (intervalChart 0 1) * A * intervalChart 0 1) 0 0 ↔
      mobius A 1 = 1 := by
  obtain ⟨h00, -, h10, -⟩ := conj_entries A
  rw [h00, h10, mobius, mul_one, mul_one, div_eq_one_iff_eq hcd.ne']
  constructor
  · rintro ⟨h, -⟩
    linarith
  · intro h
    exact ⟨by linarith, by linarith⟩

/-- **The derivative at `0`.**  When `T 0 = 0`, the ratio `a_S / d_S` of the conjugate by the
chart of the unit interval is the derivative of `T` at `0`. -/
theorem conj_div_eq_deriv_zero {A : Matrix (Fin 2) (Fin 2) ℝ} (h01 : A 0 1 = 0)
    (hd : A 1 1 ≠ 0) :
    (adjugate (intervalChart 0 1) * A * intervalChart 0 1) 0 0 /
        (adjugate (intervalChart 0 1) * A * intervalChart 0 1) 1 1 =
      deriv (mobius A) 0 := by
  obtain ⟨h00, -, -, h11⟩ := conj_entries A
  have hden : A 1 0 * 0 + A 1 1 ≠ 0 := by simpa using hd
  rw [h00, h11, (hasDerivAt_mobius A hden).deriv, det_fin_two, h01]
  simp only [add_zero, sub_zero, zero_mul, mul_zero, zero_add]
  rw [div_eq_div_iff hd (pow_ne_zero 2 hd)]
  ring

/-- **The derivative at `1`.**  When `T 1 = 1` with `c + d ≠ 0`, the inverse ratio `d_S / a_S` of
the conjugate by the chart of the unit interval is the derivative of `T` at `1`. -/
theorem conj_div_eq_deriv_one {A : Matrix (Fin 2) (Fin 2) ℝ} (hcd : A 1 0 + A 1 1 ≠ 0)
    (h1 : mobius A 1 = 1) :
    (adjugate (intervalChart 0 1) * A * intervalChart 0 1) 1 1 /
        (adjugate (intervalChart 0 1) * A * intervalChart 0 1) 0 0 =
      deriv (mobius A) 1 := by
  obtain ⟨h00, -, -, h11⟩ := conj_entries A
  have hden : A 1 0 * 1 + A 1 1 ≠ 0 := by simpa using hcd
  have hab : A 0 0 + A 0 1 = A 1 0 + A 1 1 := by
    rw [mobius, mul_one, mul_one, div_eq_one_iff_eq hcd] at h1
    exact h1
  rw [h00, h11, (hasDerivAt_mobius A hden).deriv, det_fin_two, mul_one, hab,
    div_eq_div_iff hcd (pow_ne_zero 2 hcd)]
  linear_combination (-(A 1 0 + A 1 1) * A 1 1) * hab

/-- **Maps fixing both ends are linear in the chart.**  If `T 0 = 0` and `T 1 = 1`, that is
`b = 0` and `a = c + d`, the conjugate by the chart of the unit interval is the diagonal matrix
`!![a, 0; 0, d]`.  For the Bayes update `!![L, 0; L - 1, 1]` it is `!![L, 0; 0, 1]`. -/
theorem adjugate_intervalChart_zero_one_mul_mul_of_fixes_ends {A : Matrix (Fin 2) (Fin 2) ℝ}
    (h01 : A 0 1 = 0) (hcd : A 0 0 = A 1 0 + A 1 1) :
    adjugate (intervalChart 0 1) * A * intervalChart 0 1 = !![A 0 0, 0; 0, A 1 1] := by
  rw [adjugate_intervalChart_zero_one_mul_mul, h01, hcd]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- **Affine maps of the unit interval.**  The affine map `p ↦ t p + s`, of matrix
`!![t, s; 0, 1]`, with `t, s ≥ 0`, `t + s ≤ 1` and `s < 1`, conjugates by the chart of the unit
interval to the nonnegative Möbius matrix `!![t + s, s; 1 - t - s, 1 - s]`. -/
theorem isNonnegMobius_conj_of_affine {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hts : t + s ≤ 1)
    (hs1 : s < 1) :
    adjugate (intervalChart 0 1) * !![t, s; 0, 1] * intervalChart 0 1 =
        !![t + s, s; 1 - t - s, 1 - s] ∧
      IsNonnegMobius (adjugate (intervalChart 0 1) * !![t, s; 0, 1] * intervalChart 0 1) := by
  have heq : adjugate (intervalChart 0 1) * !![t, s; 0, 1] * intervalChart 0 1 =
      !![t + s, s; 1 - t - s, 1 - s] := by
    rw [adjugate_intervalChart_zero_one_mul_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  refine ⟨heq, ?_⟩
  rw [heq]
  refine ⟨by simp; linarith, by simpa using hs, by simp; linarith, by simp; linarith, ?_⟩
  rw [det_fin_two_of]
  nlinarith

/-! ### Affine and continuous Möbius maps -/

/-- A linear-fractional map with lower left entry `0` is affine, `x ↦ (a / d) x + b / d`. -/
theorem mobius_of_one_zero_eq_zero {A : Matrix (Fin 2) (Fin 2) ℝ} (h10 : A 1 0 = 0) (x : ℝ) :
    mobius A x = A 0 0 / A 1 1 * x + A 0 1 / A 1 1 := by
  rw [mobius, h10, zero_mul, zero_add, add_div, mul_div_right_comm]

/-- A nonnegative Möbius map is continuous on `[0, ∞)`. -/
theorem IsNonnegMobius.continuousOn_mobius {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsNonnegMobius A) :
    ContinuousOn (mobius A) (Set.Ici 0) := fun _ hx =>
  (hasDerivAt_mobius A (hA.denom_pos hx).ne').continuousAt.continuousWithinAt

end Maths.ConcaveCrossing
