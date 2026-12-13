/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Recursion.RecoveryPowers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A common precision bound for multiplicative recovery

For a height bound `N ≥ 1`, put `P = 1024 N⁵`. The short-walk comparison uses the
input `P²` and factor `1 + 1/P`. Choosing a discount loss of at most
`1 / (128 (n+1) P⁴)` leaves enough room for a strict gap even after `2n` steps.

## Main results

* `Maths.RecoveryPowers.budget`: the floor, cap, cycle and separation inequalities
  from the common precision bound.
-/

@[expose] public section

namespace Maths.RecoveryPowers

/-- A single rational precision requirement implies all comparison inequalities.
The parameter `n` bounds the length of a simple cycle. -/
theorem budget (n : ℕ) {N η : ℝ} (hN : 1 ≤ N) (hη : 0 < η)
    (hsmall : η ≤ 1 / (128 * (n + 1 : ℝ) * (1024 * N ^ 5) ^ 4)) :
    let P := 1024 * N ^ 5
    let H := P ^ 2
    let K := 1 + 1 / P
    let R := (1 + 4 * η) ^ (2 * n)
    η ≤ 1 / 8 ∧ 1 ≤ H ∧ 1 ≤ K ∧ K ≤ 2 ∧ R ≤ K ∧
      (1 + η / 4) * H ≤ 1 / η ∧ (1 + η / 4) * η ≤ 1 / (2 * N) ∧
      2 * N ≤ (K - 1) * H ∧ N * (4 * N) ≤ H ∧
      (R - 1) * N ≤ 1 / 2 ∧ (R - 1) * (1 + 4 * H * N) ≤ K - 1 ∧
      K * R < 1 + 1 / (64 * N ^ 5) := by
  intro P H K R
  have hn : 0 ≤ (n : ℝ) := by positivity
  have hn0 : 0 < N := zero_lt_one.trans_le hN
  have hNP : 4 * N ≤ P := by
    have : N ^ 1 ≤ N ^ 5 := pow_le_pow_right₀ hN (by decide)
    rw [pow_one] at this
    unfold P
    linarith
  have hP : 1 ≤ P := by linarith
  have hp : 0 < P := zero_lt_one.trans_le hP
  have hH : 1 ≤ H := one_le_pow₀ hP
  have hPH : P ≤ H := by unfold H; nlinarith
  have hH4 : H ≤ P ^ 4 := pow_le_pow_right₀ hP (by decide : 2 ≤ 4)
  have h4 := hH.trans hH4
  have hη' : η * (128 * (n + 1 : ℝ) * P ^ 4) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp hsmall
  have hη4 : η * (128 * P ^ 4) ≤ 1 := by
    apply le_trans _ hη'
    gcongr
    nlinarith
  have he8 : η ≤ 1 / 8 := by nlinarith [mul_le_mul_of_nonneg_left h4 hη.le]
  have hlam := (recoveryParameters hη he8).2.2.2.1
  let e := 1 / (8 * P ^ 4)
  have he : 0 < e := by unfold e; positivity
  have heP : e ≤ 1 / P := by
    apply one_div_le_one_div_of_le hp
    linarith
  have hp1 : 1 / P ≤ 1 := (div_le_iff₀ hp).mpr (by simpa)
  have hR : R ≤ 1 + e := by
    apply pow_two_mul_le_one_add n he.le (heP.trans hp1) (by linarith)
    unfold e
    field_simp
    nlinarith [show 0 ≤ η * P ^ 4 by positivity]
  have hRK : R ≤ K := hR.trans (add_le_add_right heP 1)
  have hK : 1 ≤ K := by unfold K; linarith
  have hk2 : K ≤ 2 := by unfold K; linarith
  have hcap : (1 + η / 4) * H ≤ 1 / η := by
    rw [le_div_iff₀ hη]
    calc
      _ ≤ 2 * P ^ 4 * η := by gcongr
      _ ≤ 1 := by nlinarith [show 0 ≤ η * P ^ 4 by positivity]
  have hfloor : (1 + η / 4) * η ≤ 1 / (2 * N) := by
    rw [le_div_iff₀ (by positivity : 0 < 2 * N)]
    calc
      _ ≤ 2 * η * P ^ 4 := by gcongr; linarith
      _ ≤ 1 := by nlinarith [show 0 ≤ η * P ^ 4 by positivity]
  have hboost : (R - 1) * (1 + 4 * H * N) ≤ K - 1 := by
    calc
      _ ≤ e * (1 + 4 * P ^ 2 * P) := by gcongr <;> linarith
      _ ≤ K - 1 := by
        unfold e K
        rw [add_sub_cancel_left]
        field_simp
        nlinarith [show 1 ≤ P ^ 3 from one_le_pow₀ hP]
  refine ⟨he8, hH, hK, hk2, hRK, hcap, hfloor, ?_, ?_, ?_, hboost, ?_⟩
  · unfold K H
    rw [add_sub_cancel_left, one_div, inv_mul_eq_div]
    rw [sq, mul_div_cancel_right₀ _ hp.ne']
    linarith
  · exact (mul_le_mul (by linarith : N ≤ P) hNP (by positivity) hp.le).trans_eq (sq P).symm
  · calc
      _ ≤ e * P := by gcongr <;> linarith
      _ ≤ 1 / 2 := by
        unfold e
        field_simp
        linarith [show 1 ≤ P ^ 3 from one_le_pow₀ hP]
  · calc
      _ ≤ K * K := mul_le_mul_of_nonneg_left hRK (by linarith)
      _ < 1 + 16 / P := by
        unfold K
        field_simp
        linarith
      _ = _ := by unfold P; ring

end Maths.RecoveryPowers
