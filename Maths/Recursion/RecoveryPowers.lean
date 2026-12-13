/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Power bounds for multiplicative residuals

Bernoulli's inequality at the reciprocal of `r` bounds the growth of `r ^ (2 * n)` when
`r ≥ 1` and `2 * n * (r - 1)` is small. A choice of residual and discount parameters bounds
the resulting multiplicative factor by `1 + 4 * η`.

## Main results

* `Maths.RecoveryPowers.pow_two_mul_le_one_add` bounds a power by `1 + e`.
* `Maths.RecoveryPowers.recoveryParameters` gives the inequalities for the discount and
  multiplicative residual parameters.
-/

@[expose] public section

namespace Maths.RecoveryPowers

/-- A product of `2 * n` factors of `r` is at most `1 + e` if their total excess over `1` is
at most `e / 2` and `e ∈ [0, 1]`. -/
theorem pow_two_mul_le_one_add (n : ℕ) {e r : ℝ} (he : 0 ≤ e) (he₁ : e ≤ 1) (hr : 1 ≤ r)
    (h : (2 * n : ℝ) * (r - 1) ≤ e / 2) : r ^ (2 * n) ≤ 1 + e := by
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  have hdiff : 1 - r⁻¹ ≤ r - 1 := by
    apply (mul_le_mul_iff_right₀ hrpos).1
    rw [mul_sub, mul_one, mul_inv_cancel₀ hrpos.ne']
    nlinarith [sq_nonneg (r - 1)]
  have hInv := one_add_mul_sub_le_pow (a := r⁻¹)
    ((by norm_num : (-1 : ℝ) ≤ 0).trans (inv_nonneg.2 hrpos.le)) (2 * n)
  have hsmall : ((2 * n : ℕ) : ℝ) * (1 - r⁻¹) ≤ e / 2 := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_left hdiff (by positivity)).trans h
  have hpow : 1 - e / 2 ≤ r⁻¹ ^ (2 * n) := by linarith
  have hprod : 1 ≤ (1 + e) * (1 - e / 2) := by
    nlinarith [mul_nonneg he (sub_nonneg.2 he₁)]
  have hone : 1 ≤ (1 + e) / r ^ (2 * n) := by
    rw [div_eq_mul_inv, ← inv_pow]
    exact hprod.trans (mul_le_mul_of_nonneg_left hpow (by linarith))
  simpa only [one_mul] using (le_div_iff₀ (pow_pos hrpos (2 * n))).1 hone

/-- For `0 < η ≤ 1 / 8`, the residual factors are at most `2`, their product with the discount
is strictly below `1`, and their combined factor is bounded by `(1 - η) * (1 + 4 * η)`. -/
theorem recoveryParameters {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1 / 8) :
    let lam := 1 + η / 4
    let a := 1 - η
    let b := 1 + η / 4
    let r := 1 + 4 * η
    lam * a < 1 ∧ b * lam ≤ a * r ∧ 1 ≤ lam ∧ lam ≤ 2 ∧ 0 < a := by
  dsimp
  have hηsq := mul_nonneg hη.le (sub_nonneg.2 hη₁)
  exact ⟨by nlinarith [sq_nonneg η], by nlinarith, by linarith, by linarith, by linarith⟩

end Maths.RecoveryPowers
