/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Recursion.MobiusField

/-!
# Bounds from the height of a real quadratic root

A root of a nonzero integer quadratic with coefficients of absolute value at most `B`
has absolute value at most `2 * B`. This also converts a lower bound on the difference of
positive numbers to a lower bound on their ratio when the denominator is such a root.

## Main results

* `Maths.MobiusField.IsQuadRoot.abs_le`: the absolute value bound in terms of the height.
* `Maths.MobiusField.IsQuadRoot.one_div_le_abs`: the lower bound on nonzero roots.
* `Maths.MobiusField.IsQuadRoot.one_add_div_le_div`: the ratio bound from a difference bound.
-/

@[expose] public section

namespace Maths.MobiusField

/-- The height bound of a root of a nonzero integer quadratic is at least one. -/
theorem IsQuadRoot.one_le_height {B : ℕ} {x : ℝ} (hx : IsQuadRoot B x) : 1 ≤ B := by
  obtain ⟨a, b, c, hne, ha, hb, hc, _⟩ := hx
  have hB : (1 : ℤ) ≤ B := by
    rcases hne with he | he | he
    · exact (Int.one_le_abs he).trans ha
    · exact (Int.one_le_abs he).trans hb
    · exact (Int.one_le_abs he).trans hc
  exact_mod_cast hB

/-- A root of an integer quadratic of height `B` has absolute value at most `2 * B`. -/
theorem IsQuadRoot.abs_le {B : ℕ} {x : ℝ} (hx : IsQuadRoot B x) : |x| ≤ 2 * (B : ℝ) := by
  have hB : (1 : ℝ) ≤ B := by exact_mod_cast hx.one_le_height
  obtain ⟨a, b, c, hne, _, hb, hc, hroot⟩ := hx
  have hb' : |(b : ℝ)| ≤ B := by exact_mod_cast hb
  have hc' : |(c : ℝ)| ≤ B := by exact_mod_cast hc
  by_cases ha : a = 0
  · rw [ha, Int.cast_zero, zero_mul, zero_add] at hroot
    have hb0 : b ≠ 0 := by
      intro h
      have hc0 : c = 0 := by exact_mod_cast (by simpa [h] using hroot : (c : ℝ) = 0)
      simp [ha, h, hc0] at hne
    have hba : (1 : ℝ) ≤ |(b : ℝ)| := by exact_mod_cast Int.one_le_abs hb0
    have heq : (b : ℝ) * x = -(c : ℝ) := by linarith
    calc
      |x| = 1 * |x| := (one_mul _).symm
      _ ≤ |(b : ℝ)| * |x| := mul_le_mul_of_nonneg_right hba (abs_nonneg _)
      _ = |(c : ℝ)| := by rw [← abs_mul, heq, abs_neg]
      _ ≤ B := hc'
      _ ≤ 2 * (B : ℝ) := by linarith
  · have haa : (1 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast Int.one_le_abs ha
    have heq : (a : ℝ) * x ^ 2 = -((b : ℝ) * x + c) := by linarith
    have hquad : |x| ^ 2 ≤ (B : ℝ) * |x| + B := by
      calc
        |x| ^ 2 = 1 * |x| ^ 2 := (one_mul _).symm
        _ ≤ |(a : ℝ)| * |x| ^ 2 := mul_le_mul_of_nonneg_right haa (sq_nonneg _)
        _ = |(b : ℝ) * x + c| := by rw [← abs_pow, ← abs_mul, heq, abs_neg]
        _ ≤ |(b : ℝ) * x| + |(c : ℝ)| := abs_add_le _ _
        _ ≤ (B : ℝ) * |x| + B := by
          rw [abs_mul]
          exact add_le_add (mul_le_mul_of_nonneg_right hb' (abs_nonneg _)) hc'
    by_contra h
    have hlarge : 2 * (B : ℝ) < |x| := lt_of_not_ge h
    have hx1 : 1 ≤ |x| := by linarith
    have hmul : (B : ℝ) ≤ (B : ℝ) * |x| := le_mul_of_one_le_right (Nat.cast_nonneg _) hx1
    nlinarith [mul_lt_mul_of_pos_right hlarge (zero_lt_one.trans_le hx1)]

/-- The inverse of a nonzero root has the same height bound, by reversing the coefficients. -/
theorem IsQuadRoot.inv {B : ℕ} {x : ℝ} (hx : IsQuadRoot B x) (h0 : x ≠ 0) :
    IsQuadRoot B x⁻¹ := by
  obtain ⟨a, b, c, hne, ha, hb, hc, hroot⟩ := hx
  refine ⟨c, b, a, ?_, hc, hb, ha, ?_⟩
  · rcases hne with h | h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
  · field_simp [h0]
    linear_combination hroot

/-- A nonzero root of height `B` has absolute value at least `1 / (2 * B)`. -/
theorem IsQuadRoot.one_div_le_abs {B : ℕ} {x : ℝ} (hx : IsQuadRoot B x) (h0 : x ≠ 0) :
    1 / (2 * (B : ℝ)) ≤ |x| := by
  have hi := (hx.inv h0).abs_le
  rw [abs_inv] at hi
  simpa only [one_div, inv_inv] using
    one_div_le_one_div_of_le (inv_pos.mpr (abs_pos.mpr h0)) hi

/-- An absolute lower gap above a positive root gives a lower bound on the ratio to that root. -/
theorem IsQuadRoot.one_add_div_le_div {B : ℕ} {x y gap : ℝ} (hx : IsQuadRoot B x) (hpos : 0 < x)
    (hgap0 : 0 ≤ gap) (hgap : gap ≤ y - x) : 1 + gap / (2 * (B : ℝ)) ≤ y / x := by
  have hxB := (le_abs_self x).trans hx.abs_le
  calc
    _ ≤ 1 + gap / x := add_le_add_right (div_le_div_of_nonneg_left hgap0 hpos hxB) _
    _ ≤ 1 + (y - x) / x := add_le_add_right (div_le_div_of_nonneg_right hgap hpos.le) _
    _ = y / x := by rw [sub_div, div_self hpos.ne']; ring

end Maths.MobiusField
