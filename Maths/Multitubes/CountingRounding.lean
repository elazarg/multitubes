/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Tactic.Ring

/-!
# Rounding four counts

Four ordered natural counts with total congruent to two modulo four dominate
the counts obtained by placing the floor of their mean on the two lower
states of a Boolean square and the ceiling on the two upper states.

## Main results

* `Maths.CountingRounding.rounded_weight_le` compares the weighted sums for any
  increasing natural-valued test on the Boolean square.
* `Maths.CountingRounding.two_pow_sum_logConvex` proves the local log-convexity
  inequality for the sum of two geometric sequences.
-/

@[expose] public section

namespace Maths.CountingRounding

/-- Comparing equal totals and the three tail sums suffices to compare the
weighted sums for four test values in increasing order. -/
private theorem weighted_le_of_tail_le
    {a b c d a' b' c' d' A B C D : ℕ}
    (hTotal : a + b + c + d = a' + b' + c' + d')
    (h₁ : b + c + d ≤ b' + c' + d') (h₂ : c + d ≤ c' + d') (h₃ : d ≤ d')
    (hAB : A ≤ B) (hBC : B ≤ C) (hCD : C ≤ D) :
    a * A + b * B + c * C + d * D ≤ a' * A + b' * B + c' * C + d' * D := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hAB
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hBC
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hCD
  calc
    _ = (a + b + c + d) * A + (b + c + d) * x + (c + d) * y + d * z := by ring
    _ ≤ (a' + b' + c' + d') * A + (b' + c' + d') * x + (c' + d') * y + d' * z := by
      rw [hTotal]
      exact Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right x h₁) _)
          (Nat.mul_le_mul_right y h₂)) (Nat.mul_le_mul_right z h₃)
    _ = _ := by ring

/-- If four ordered counts total `4 * r + 2`, then rounding them to
`r, r, r + 1, r + 1` weakly decreases their pairing with every increasing
test on the Boolean square. The middle test values may occur in either order. -/
theorem rounded_weight_le {a b c d r A B C D : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hTotal : a + b + c + d = 4 * r + 2)
    (hAB : A ≤ B) (hAC : A ≤ C) (hBD : B ≤ D) (hCD : C ≤ D) :
    r * A + r * B + (r + 1) * C + (r + 1) * D ≤ a * A + b * B + c * C + d * D := by
  have hTotal' : r + r + (r + 1) + (r + 1) = a + b + c + d := by omega
  have h₁ : r + (r + 1) + (r + 1) ≤ b + c + d := by omega
  have h₃ : r + 1 ≤ d := by omega
  rcases le_total B C with hBC | hCB
  · exact weighted_le_of_tail_le hTotal' h₁ (by omega) h₃ hAB hBC hCD
  · have h := weighted_le_of_tail_le (a := r) (b := r + 1) (c := r) (d := r + 1)
      (a' := a) (b' := c) (c' := b) (d' := d)
      (by omega) (by omega) (by omega) h₃ hAC hCB hBD
    simpa only [add_right_comm (r * A), add_right_comm (a * A)] using h

/-- The sum of two natural geometric sequences satisfies the consecutive
log-convexity inequality, including when either base is zero. -/
theorem two_pow_sum_logConvex (r s n : ℕ) :
    (r ^ (n + 1) + s ^ (n + 1)) ^ 2 ≤
      (r ^ n + s ^ n) * (r ^ (n + 2) + s ^ (n + 2)) := by
  calc
    _ = (r ^ n * r) ^ 2 + (s ^ n * s) ^ 2 + r ^ n * s ^ n * (2 * r * s) := by
      rw [pow_succ r n, pow_succ s n]
      ring
    _ ≤ (r ^ n * r) ^ 2 + (s ^ n * s) ^ 2 + r ^ n * s ^ n * (r ^ 2 + s ^ 2) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (two_mul_le_add_sq r s)) _
    _ = _ := by
      rw [pow_add r n 2, pow_add s n 2]
      ring

end Maths.CountingRounding
