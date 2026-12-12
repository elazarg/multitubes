/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Recursion.QuadRootBounds

/-!
# Separation of roots of integer quadratics

The difference of two roots of height `B` satisfies the quartic obtained by translating
one quadratic and taking the resultant. The sum of the absolute values of its nonconstant
coefficients is at most `32 B⁴`. Even if the quadratics have a common root, removing zero
constant terms gives a lower bound on every nonzero difference.

## Main results

* `Maths.MobiusField.IsQuadRoot.separation`: two distinct roots of height `B` are at least
  `1 / (32 B⁴)` apart.
* `Maths.MobiusField.IsQuadRoot.ratio_separation`: the larger of two distinct positive roots
  is at least `1 + 1 / (64 B⁵)` times the smaller.
-/

@[expose] public section

namespace Maths.MobiusField

private theorem quadratic {B : ℕ} {x : ℝ} (hx : IsQuadRoot B x) :
    ∃ a b c : ℤ, a ≠ 0 ∧ |a| ≤ B ∧ |b| ≤ B ∧ |c| ≤ B ∧
      (a : ℝ) * x ^ 2 + b * x + c = 0 := by
  obtain ⟨a, b, c, hn, ha, hb, hc, hp⟩ := hx
  rcases eq_or_ne a 0 with rfl | h
  · simp only [Int.cast_zero, zero_mul, zero_add] at hp
    have h : b ≠ 0 := by
      rintro rfl
      simp at hp
      simp [hp] at hn
    exact ⟨b, c, 0, h, hb, hc, by simp, by push_cast; linear_combination x * hp⟩
  exact ⟨a, b, c, h, ha, hb, hc, hp⟩

private theorem peel {z t C : ℝ} {a : ℤ} (hz : z ≠ 0)
    (h : (a : ℝ) + z * t = 0) (ht : |t| ≤ C) (hsmall : |z| * C < 1) : t = 0 := by
  have hlt : |(a : ℝ)| < 1 := by
    rw [eq_neg_of_add_eq_zero_left h, abs_neg, abs_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht (abs_nonneg z)) hsmall
  have ha : a = 0 := by
    by_contra hne
    exact hlt.not_ge (by exact_mod_cast Int.one_le_abs hne)
  simpa [ha, hz] using h

private theorem quartic {z : ℝ} {a b c d e : ℤ} (hz : z ≠ 0) (he : e ≠ 0)
    (h : (a : ℝ) + z * (b + z * (c + z * (d + z * e))) = 0) :
    1 ≤ |z| * ((|b| + |c| + |d| + |e| : ℤ) : ℝ) := by
  push_cast
  let C := |(b : ℝ)| + |(c : ℝ)| + |(d : ℝ)| + |(e : ℝ)|
  have he1 : 1 ≤ |(e : ℝ)| := by exact_mod_cast Int.one_le_abs he
  have heC : |(e : ℝ)| ≤ C := le_add_of_nonneg_left (by positivity)
  by_contra! hsmall
  change |z| * C < 1 at hsmall
  have hz1 : |z| ≤ 1 := le_of_not_gt fun hgt =>
    hsmall.not_ge (one_le_mul_of_one_le_of_one_le hgt.le (he1.trans heC))
  have step (u v : ℝ) : |u + z * v| ≤ |u| + |v| := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hz1
  have hd := step d e
  have hc := (step c (d + z * e)).trans (add_le_add le_rfl hd)
  have hb := (step b (c + z * (d + z * e))).trans (add_le_add le_rfl hc)
  have h1 := peel hz h (hb.trans (by unfold C; linarith)) hsmall
  have h2 := peel hz h1 (hc.trans (by unfold C; linarith [abs_nonneg (b : ℝ)])) hsmall
  have h3 := peel hz h2 (hd.trans
    (by unfold C; linarith [abs_nonneg (b : ℝ), abs_nonneg (c : ℝ)])) hsmall
  exact (Int.cast_ne_zero.mpr he) (peel hz h3 heC hsmall)

private theorem resultant {x y a b c d e f : ℝ}
    (hp : a * x ^ 2 + b * x + c = 0) (hq : d * y ^ 2 + e * y + f = 0) :
    let X := a * d
    let Y := a * e - b * d
    let Z := a * f - c * d
    let T := b * f - c * e
    let W := 2 * c * d - b * e
    let z := x - y
    Z ^ 2 - Y * T + z * (2 * X * T - 2 * Z * (a * e) - Y * W +
      z * (2 * X * Z + (a * e) ^ 2 - Y * (b * d) + 2 * X * W +
        z * (2 * X * (b * d - a * e) + z * X ^ 2))) = 0 := by
  dsimp only
  rw [show c = -(a * x ^ 2 + b * x) by linarith,
    show f = -(d * y ^ 2 + e * y) by linarith]
  ring

private theorem product_bound {a b u v : ℤ} (ha : |a| ≤ u) (hb : |b| ≤ v) :
    |a * b| ≤ u * v := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

private theorem difference_bound {a b u v : ℤ} (ha : |a| ≤ u) (hb : |b| ≤ v) :
    |a - b| ≤ u + v := (abs_sub _ _).trans (add_le_add ha hb)

private theorem sum_bound {a b u v : ℤ} (ha : |a| ≤ u) (hb : |b| ≤ v) :
    |a + b| ≤ u + v := (abs_add_le _ _).trans (add_le_add ha hb)

private theorem square_bound {a u : ℤ} (ha : |a| ≤ u) : |a ^ 2| ≤ u * u := by
  rw [sq]
  exact product_bound ha ha

/-- Distinct real roots of integer quadratics of height at most `B` are separated by
at least `1 / (32 B⁴)`, even if the quadratics have a common factor. -/
theorem IsQuadRoot.separation {B : ℕ} {x y : ℝ} (hx : IsQuadRoot B x) (hy : IsQuadRoot B y)
    (hne : x ≠ y) : 1 ≤ |x - y| * (32 * (B : ℝ) ^ 4) := by
  obtain ⟨a, b, c, han, ha, hb, hc, hp⟩ := quadratic hx
  obtain ⟨d, e, f, hdn, hd, he, hf, hq⟩ := quadratic hy
  let X := a * d
  let Y := a * e - b * d
  let Z := a * f - c * d
  let T := b * f - c * e
  let W := 2 * c * d - b * e
  let p := 2 * X * T - 2 * Z * (a * e) - Y * W
  let q := 2 * X * Z + (a * e) ^ 2 - Y * (b * d) + 2 * X * W
  let r := 2 * X * (b * d - a * e)
  have h := quartic (a := Z ^ 2 - Y * T) (b := p) (c := q) (d := r)
    (e := X ^ 2) (sub_ne_zero.mpr hne) (pow_ne_zero _ (mul_ne_zero han hdn)) (by
      dsimp [p, q, r, X, Y, Z, T, W]
      push_cast
      exact resultant hp hq)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  suffices |p| + |q| + |r| + |X ^ 2| ≤ 32 * (B : ℤ) ^ 4 by exact_mod_cast this
  have two : |(2 : ℤ)| ≤ 2 := by decide
  have hX := product_bound ha hd
  have hY := difference_bound (product_bound ha he) (product_bound hb hd)
  have hZ := difference_bound (product_bound ha hf) (product_bound hc hd)
  have hT := difference_bound (product_bound hb hf) (product_bound hc he)
  have hW := difference_bound (product_bound (product_bound two hc) hd) (product_bound hb he)
  have twice := product_bound two hX
  have h1 := difference_bound (difference_bound (product_bound twice hT)
    (product_bound (product_bound two hZ) (product_bound ha he))) (product_bound hY hW)
  have h2 := sum_bound (difference_bound (sum_bound (product_bound twice hZ)
    (square_bound (product_bound ha he))) (product_bound hY (product_bound hb hd)))
    (product_bound twice hW)
  have h3 := product_bound twice (difference_bound (product_bound hb hd) (product_bound ha he))
  exact (add_le_add (add_le_add (add_le_add h1 h2) h3) (square_bound hX)).trans_eq (by ring)

/-- The ratio of two distinct positive roots of height `B`, larger over smaller, is
at least `1 + 1 / (64 B⁵)`. -/
theorem IsQuadRoot.ratio_separation {B : ℕ} {x y : ℝ}
    (hx : IsQuadRoot B x) (hy : IsQuadRoot B y) (hx0 : 0 < x) (hxy : x < y) :
    1 + 1 / (64 * (B : ℝ) ^ 5) ≤ y / x := by
  have hB := hx.one_le_height
  have hgap := hy.separation hx hxy.ne'
  rw [abs_of_pos (sub_pos.mpr hxy)] at hgap
  have h := hx.one_add_div_le_div hx0 (by positivity)
    ((div_le_iff₀ (by positivity)).mpr hgap)
  convert h using 1
  ring

end Maths.MobiusField
