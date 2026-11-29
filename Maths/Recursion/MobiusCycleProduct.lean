/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Recursion.ConcaveCrossing
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Products of nonnegative `2 × 2` matrices and their positive fixed points

Let `!![A, B; C, D]` be the ordered product of finitely many `2 × 2` matrices
`!![a e, b e; c e, d e]` with nonnegative entries and nonnegative determinants, as the walk label
of a closed walk of nonnegative Möbius maps.  This file bounds the diagonal of the product by the
products of the local diagonal entries, and locates the positive fixed point of the product map.

**Diagonals.**  Every entry of the product is nonnegative, and the diagonal entries dominate the
products of the local diagonal entries, `A ≥ A₀ = ∏ a e` and `D ≥ D₀ = ∏ d e`
(`Maths.MobiusCycleProduct.prod_map_apply_zero_zero_le`,
`Maths.MobiusCycleProduct.prod_map_apply_one_one_le`).  The determinant is multiplicative and
`0 ≤ a e * d e - b e * c e ≤ a e * d e`, so `A * D - B * C ≤ A₀ * D₀`
(`Maths.MobiusCycleProduct.det_prod_le`).  Hence the excesses of the diagonal are controlled by
the off-diagonal product: `(A - A₀) * D ≤ B * C` and `(D - D₀) * A ≤ B * C`
(`Maths.MobiusCycleProduct.sub_mul_le_mul`, `Maths.MobiusCycleProduct.sub_mul_le_mul'`).  When
neither diagonal entry exceeds twice the other and `|A - D| > 8 * √(B * C)`, replacing `A, D` by
`A₀, D₀` changes `|A - D|` by at most a factor `2`
(`Maths.MobiusCycleProduct.abs_sub_le_two_mul_abs_sub`); when one is at least twice the other,
`|A - D|` is within a factor `2` of the larger one
(`Maths.MobiusCycleProduct.half_le_abs_sub_of_two_mul_le`).  In logarithms, with
`s = log A₀ - log D₀`, the sum of the local `log (a e / d e)`, `|A₀ - D₀|` is
`max A₀ D₀ * (1 - exp (-|s|))` (`Maths.MobiusCycleProduct.abs_sub_eq_max_mul`), and the last
factor lies between `|s| / (1 + |s|)` and `|s|`
(`Maths.MobiusCycleProduct.div_one_add_le_one_sub_exp_neg`,
`Maths.MobiusCycleProduct.one_sub_exp_neg_le`): within `log 2` of `log |s|` for `|s| ≤ 1`, and
between `-log 2` and `0` for `|s| ≥ 1`.

**Positive fixed points.**  A fixed point `z` of the map `z ↦ (A z + B) / (C z + D)` solves
`C z ^ 2 + (D - A) z - B = 0` (`Maths.MobiusCycleProduct.mobius_eq_self_iff`).  With
`q = √(B * C)` its positive solution is located within absolute factors in three regimes:

* for `|A - D| ≤ 8 q` and `B, C > 0`, between `√(B / C) / 9` and `9 * √(B / C)`
  (`Maths.MobiusCycleProduct.root_mem_Icc_of_abs_sub_le`);
* for `A - D > 8 q`, between `(A - D) / C` and `2 * (A - D) / C`
  (`Maths.MobiusCycleProduct.root_mem_Icc_of_lt_sub`);
* for `D - A > 8 q`, between `B / (2 * (D - A))` and `B / (D - A)`, also when `C = 0`
  (`Maths.MobiusCycleProduct.root_mem_Icc_of_lt_sub'`); for `C = 0` and `B > 0` a positive
  solution forces `D > A` and equals `B / (D - A)`
  (`Maths.MobiusCycleProduct.root_eq_of_eq_zero`).

## Main results

* `Maths.MobiusCycleProduct.prod_apply_nonneg`, `Maths.MobiusCycleProduct.det_prod_nonneg`:
  products of nonnegative matrices are nonnegative, and so are their determinants when the
  factors have nonnegative determinants.
* `Maths.MobiusCycleProduct.prod_map_apply_zero_zero_le`,
  `Maths.MobiusCycleProduct.prod_map_apply_one_one_le`: the diagonal dominates the products of
  the local diagonal entries.
* `Maths.MobiusCycleProduct.det_prod_le`: `A * D - B * C ≤ A₀ * D₀`.
* `Maths.MobiusCycleProduct.sub_mul_le_mul`, `Maths.MobiusCycleProduct.sub_mul_le_mul'`:
  **the diagonal excesses**.
* `Maths.MobiusCycleProduct.abs_sub_le_two_mul_abs_sub`,
  `Maths.MobiusCycleProduct.half_le_abs_sub_of_two_mul_le`: approximating `|A - D|`.
* `Maths.MobiusCycleProduct.abs_sub_eq_max_mul`,
  `Maths.MobiusCycleProduct.div_one_add_le_one_sub_exp_neg`,
  `Maths.MobiusCycleProduct.one_sub_exp_neg_le`: `|A₀ - D₀|` through `log A₀ - log D₀`.
* `Maths.MobiusCycleProduct.mobius_eq_self_iff`: fixed points solve the quadratic.
* `Maths.MobiusCycleProduct.root_mem_Icc_of_abs_sub_le`,
  `Maths.MobiusCycleProduct.root_mem_Icc_of_lt_sub`,
  `Maths.MobiusCycleProduct.root_mem_Icc_of_lt_sub'`,
  `Maths.MobiusCycleProduct.root_eq_of_eq_zero`: **the three regimes of the positive fixed
  point**.

## Tags

Möbius transformation, linear-fractional map, matrix product, walk label, holonomy, fixed point,
quadratic equation, nonnegative matrix, determinant
-/

@[expose] public section

noncomputable section

open Matrix

namespace Maths.MobiusCycleProduct

/-! ### Products of nonnegative matrices -/

section Products

variable {l : List (Matrix (Fin 2) (Fin 2) ℝ)}

/-- A product of matrices with nonnegative entries has nonnegative entries. -/
theorem prod_apply_nonneg (hnn : ∀ M ∈ l, ∀ i j, 0 ≤ M i j) (i j : Fin 2) :
    0 ≤ l.prod i j := by
  induction l generalizing i j with
  | nil =>
    rw [List.prod_nil, Matrix.one_apply]
    split_ifs <;> norm_num
  | cons M l ih =>
    have hM := hnn M List.mem_cons_self
    have hl := ih fun N hN => hnn N (List.mem_cons_of_mem _ hN)
    rw [List.prod_cons, Matrix.mul_apply, Fin.sum_univ_two]
    exact add_nonneg (mul_nonneg (hM _ _) (hl _ _)) (mul_nonneg (hM _ _) (hl _ _))

/-- **The upper left entry.**  For matrices with nonnegative entries, the upper left entry of the
product is at least the product of the upper left entries. -/
theorem prod_map_apply_zero_zero_le (hnn : ∀ M ∈ l, ∀ i j, 0 ≤ M i j) :
    (l.map fun M => M 0 0).prod ≤ l.prod 0 0 := by
  induction l with
  | nil => simp
  | cons M l ih =>
    have hM := hnn M List.mem_cons_self
    have hl' : ∀ N ∈ l, ∀ i j, 0 ≤ N i j := fun N hN => hnn N (List.mem_cons_of_mem _ hN)
    have hl := prod_apply_nonneg hl'
    rw [List.map_cons, List.prod_cons, List.prod_cons, Matrix.mul_apply, Fin.sum_univ_two]
    have := mul_le_mul_of_nonneg_left (ih hl') (hM 0 0)
    nlinarith [mul_nonneg (hM 0 1) (hl 1 0)]

/-- **The lower right entry.**  For matrices with nonnegative entries, the lower right entry of
the product is at least the product of the lower right entries. -/
theorem prod_map_apply_one_one_le (hnn : ∀ M ∈ l, ∀ i j, 0 ≤ M i j) :
    (l.map fun M => M 1 1).prod ≤ l.prod 1 1 := by
  induction l with
  | nil => simp
  | cons M l ih =>
    have hM := hnn M List.mem_cons_self
    have hl' : ∀ N ∈ l, ∀ i j, 0 ≤ N i j := fun N hN => hnn N (List.mem_cons_of_mem _ hN)
    have hl := prod_apply_nonneg hl'
    rw [List.map_cons, List.prod_cons, List.prod_cons, Matrix.mul_apply, Fin.sum_univ_two]
    have := mul_le_mul_of_nonneg_left (ih hl') (hM 1 1)
    nlinarith [mul_nonneg (hM 1 0) (hl 0 1)]

/-- A product of matrices with nonnegative determinants has nonnegative determinant. -/
theorem det_prod_nonneg (hdet : ∀ M ∈ l, 0 ≤ M.det) : 0 ≤ l.prod.det := by
  induction l with
  | nil => simp
  | cons M l ih =>
    rw [List.prod_cons, Matrix.det_mul]
    exact mul_nonneg (hdet M List.mem_cons_self)
      (ih fun N hN => hdet N (List.mem_cons_of_mem _ hN))

/-- **The determinant.**  For matrices with nonnegative entries and nonnegative determinants,
the determinant of the product is at most the product of the upper left entries times the
product of the lower right entries. -/
theorem det_prod_le (hnn : ∀ M ∈ l, ∀ i j, 0 ≤ M i j) (hdet : ∀ M ∈ l, 0 ≤ M.det) :
    l.prod.det ≤ (l.map fun M => M 0 0).prod * (l.map fun M => M 1 1).prod := by
  induction l with
  | nil => simp
  | cons M l ih =>
    have hM := hnn M List.mem_cons_self
    have hl' : ∀ N ∈ l, ∀ i j, 0 ≤ N i j := fun N hN => hnn N (List.mem_cons_of_mem _ hN)
    have hdl : ∀ N ∈ l, 0 ≤ N.det := fun N hN => hdet N (List.mem_cons_of_mem _ hN)
    have hdetl := det_prod_nonneg hdl
    have hdM := hdet M List.mem_cons_self
    have hdM' : M.det ≤ M 0 0 * M 1 1 := by
      rw [Matrix.det_fin_two]
      nlinarith [mul_nonneg (hM 0 1) (hM 1 0)]
    rw [List.prod_cons, Matrix.det_mul, List.map_cons, List.map_cons, List.prod_cons,
      List.prod_cons]
    calc M.det * l.prod.det ≤ (M 0 0 * M 1 1) *
          ((l.map fun M => M 0 0).prod * (l.map fun M => M 1 1).prod) :=
          mul_le_mul hdM' (ih hl' hdl) hdetl (mul_nonneg (hM 0 0) (hM 1 1))
      _ = _ := by ring

/-- **The upper left excess.**  For a product `!![A, B; C, D]` of matrices with nonnegative
entries and nonnegative determinants, and `A₀` the product of the upper left entries,
`(A - A₀) * D ≤ B * C`. -/
theorem sub_mul_le_mul (hnn : ∀ M ∈ l, ∀ i j, 0 ≤ M i j) (hdet : ∀ M ∈ l, 0 ≤ M.det) :
    (l.prod 0 0 - (l.map fun M => M 0 0).prod) * l.prod 1 1 ≤ l.prod 0 1 * l.prod 1 0 := by
  have h := det_prod_le hnn hdet
  rw [Matrix.det_fin_two] at h
  have hA0 : 0 ≤ (l.map fun M => M 0 0).prod :=
    List.prod_nonneg fun x hx => by
      obtain ⟨N, hN, rfl⟩ := List.mem_map.1 hx
      exact hnn N hN 0 0
  have hD := prod_map_apply_one_one_le hnn
  nlinarith [mul_le_mul_of_nonneg_left hD hA0]

/-- **The lower right excess.**  For a product `!![A, B; C, D]` of matrices with nonnegative
entries and nonnegative determinants, and `D₀` the product of the lower right entries,
`(D - D₀) * A ≤ B * C`. -/
theorem sub_mul_le_mul' (hnn : ∀ M ∈ l, ∀ i j, 0 ≤ M i j) (hdet : ∀ M ∈ l, 0 ≤ M.det) :
    (l.prod 1 1 - (l.map fun M => M 1 1).prod) * l.prod 0 0 ≤ l.prod 0 1 * l.prod 1 0 := by
  have h := det_prod_le hnn hdet
  rw [Matrix.det_fin_two] at h
  have hD0 : 0 ≤ (l.map fun M => M 1 1).prod :=
    List.prod_nonneg fun x hx => by
      obtain ⟨N, hN, rfl⟩ := List.mem_map.1 hx
      exact hnn N hN 1 1
  have hA := prod_map_apply_zero_zero_le hnn
  nlinarith [mul_le_mul_of_nonneg_left hA hD0]

end Products

/-! ### Approximating the difference of the diagonal entries -/

/-- **Comparable diagonal entries.**  Let `0 ≤ A₀ ≤ A` and `0 ≤ D₀ ≤ D` with
`(A - A₀) * D ≤ B * C`, `(D - D₀) * A ≤ B * C` and `0 ≤ B * C ≤ A * D`, as for a product of
nonnegative matrices with nonnegative determinants.  If neither of `A, D` exceeds twice the
other and `|A - D| > 8 * √(B * C)`, then `|A₀ - D₀|` is within a factor `2` of `|A - D|`. -/
theorem abs_sub_le_two_mul_abs_sub {A B C D A₀ D₀ : ℝ} (hA₀ : 0 ≤ A₀) (hAA₀ : A₀ ≤ A)
    (hD₀ : 0 ≤ D₀) (hDD₀ : D₀ ≤ D) (hAdef : (A - A₀) * D ≤ B * C)
    (hDdef : (D - D₀) * A ≤ B * C) (hBC : 0 ≤ B * C) (hdet : B * C ≤ A * D)
    (hAD : A ≤ 2 * D) (hDA : D ≤ 2 * A) (hgap : 8 * √(B * C) < |A - D|) :
    |A - D| / 2 ≤ |A₀ - D₀| ∧ |A₀ - D₀| ≤ 2 * |A - D| := by
  set q := √(B * C)
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = B * C := Real.sq_sqrt hBC
  have hgap0 : 0 < |A - D| := lt_of_le_of_lt (by positivity) hgap
  have hApos : 0 < A := by
    by_contra! h
    have : A = 0 := le_antisymm h (hA₀.trans hAA₀)
    have : D = 0 := by linarith
    simp_all
  have hDpos : 0 < D := by linarith
  -- each excess is at most `3 q / 2`
  have hqD : q ≤ 3 / 2 * D := by nlinarith
  have hqA : q ≤ 3 / 2 * A := by nlinarith
  have h1 : A - A₀ ≤ 3 / 2 * q := by
    refine le_of_mul_le_mul_right ?_ hDpos
    nlinarith [mul_le_mul_of_nonneg_left hqD hq0]
  have h2 : D - D₀ ≤ 3 / 2 * q := by
    refine le_of_mul_le_mul_right ?_ hApos
    nlinarith [mul_le_mul_of_nonneg_left hqA hq0]
  have he : |A₀ - D₀ - (A - D)| ≤ 3 / 2 * q := abs_le.2 ⟨by linarith, by linarith⟩
  have e1 := abs_sub_abs_le_abs_sub (A₀ - D₀) (A - D)
  have e2 := abs_sub_abs_le_abs_sub (A - D) (A₀ - D₀)
  rw [abs_sub_comm (A - D)] at e2
  constructor <;> linarith

/-- **A dominant diagonal entry.**  If `0 ≤ D` and `2 * D ≤ A`, then `|A - D|` lies between
`A / 2` and `A`. -/
theorem half_le_abs_sub_of_two_mul_le {A D : ℝ} (hD : 0 ≤ D) (h : 2 * D ≤ A) :
    A / 2 ≤ |A - D| ∧ |A - D| ≤ A := by
  rw [abs_of_nonneg (by linarith)]
  constructor <;> linarith

/-- **The difference in logarithms.**  For positive `A₀, D₀`, with `s = log A₀ - log D₀`,
`|A₀ - D₀| = max A₀ D₀ * (1 - exp (-|s|))`. -/
theorem abs_sub_eq_max_mul {A₀ D₀ : ℝ} (hA₀ : 0 < A₀) (hD₀ : 0 < D₀) :
    |A₀ - D₀| = max A₀ D₀ * (1 - Real.exp (-|Real.log A₀ - Real.log D₀|)) := by
  rcases le_total D₀ A₀ with h | h
  · have hlog : Real.log D₀ ≤ Real.log A₀ := Real.log_le_log hD₀ h
    rw [abs_of_nonneg (sub_nonneg.2 h), max_eq_left h, abs_of_nonneg (sub_nonneg.2 hlog),
      neg_sub, Real.exp_sub, Real.exp_log hA₀, Real.exp_log hD₀]
    field_simp
  · have hlog : Real.log A₀ ≤ Real.log D₀ := Real.log_le_log hA₀ h
    rw [abs_of_nonpos (sub_nonpos.2 h), max_eq_right h, abs_of_nonpos (sub_nonpos.2 hlog),
      neg_neg, Real.exp_sub, Real.exp_log hA₀, Real.exp_log hD₀]
    field_simp
    ring

/-- The factor `1 - exp (-x)` is at most `x`. -/
theorem one_sub_exp_neg_le (x : ℝ) : 1 - Real.exp (-x) ≤ x := by
  linarith [Real.add_one_le_exp (-x)]

/-- For `x ≥ 0` the factor `1 - exp (-x)` is at least `x / (1 + x)`; so it lies between `x / 2`
and `x` for `0 ≤ x ≤ 1`, and between `1 / 2` and `1` for `x ≥ 1`. -/
theorem div_one_add_le_one_sub_exp_neg {x : ℝ} (hx : 0 ≤ x) :
    x / (1 + x) ≤ 1 - Real.exp (-x) := by
  have h1 : 0 < 1 + x := by linarith
  have hexp : Real.exp (-x) ≤ 1 / (1 + x) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le h1 (by linarith [Real.add_one_le_exp x])
  have : x / (1 + x) = 1 - 1 / (1 + x) := by field_simp; ring
  linarith

/-! ### The positive fixed point -/

/-- **Fixed points solve a quadratic.**  Where its denominator does not vanish, a point is fixed
by the linear-fractional map of `!![A, B; C, D]` exactly when `C z ^ 2 + (D - A) z - B = 0`. -/
theorem mobius_eq_self_iff {M : Matrix (Fin 2) (Fin 2) ℝ} {z : ℝ}
    (hz : M 1 0 * z + M 1 1 ≠ 0) :
    ConcaveCrossing.mobius M z = z ↔ M 1 0 * z ^ 2 + (M 1 1 - M 0 0) * z - M 0 1 = 0 := by
  rw [ConcaveCrossing.mobius, div_eq_iff hz]
  constructor <;> intro h <;> linear_combination -h

/-- **Balanced regime.**  If `B, C > 0`, `z > 0` solves `C z ^ 2 + (D - A) z - B = 0`, and
`|A - D| ≤ 8 * √(B * C)`, then `z` lies between `√(B / C) / 9` and `9 * √(B / C)`. -/
theorem root_mem_Icc_of_abs_sub_le {A B C D z : ℝ} (hB : 0 < B) (hC : 0 < C) (hz : 0 < z)
    (heq : C * z ^ 2 + (D - A) * z - B = 0) (hAD : |A - D| ≤ 8 * √(B * C)) :
    √(B / C) / 9 ≤ z ∧ z ≤ 9 * √(B / C) := by
  set q := √(B * C)
  have hq : 0 < q := Real.sqrt_pos.2 (mul_pos hB hC)
  have hq2 : q ^ 2 = B * C := Real.sq_sqrt (mul_pos hB hC).le
  have hsq : √(B / C) = q / C := by
    have : B / C = (q / C) ^ 2 := by
      rw [div_pow, hq2]
      field_simp
    rw [this, Real.sqrt_sq (div_pos hq hC).le]
  rw [hsq]
  set X := C * z
  have hX : 0 < X := mul_pos hC hz
  have hXeq : X ^ 2 = (A - D) * X + q ^ 2 := by
    simp only [X, hq2]
    linear_combination C * heq
  have hup : (A - D) * X ≤ 8 * q * X :=
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans hAD) hX.le
  have hlo : -(A - D) * X ≤ 8 * q * X :=
    mul_le_mul_of_nonneg_right ((neg_le_abs _).trans hAD) hX.le
  have hX1 : X ≤ 9 * q := by nlinarith
  have hX2 : q / 9 ≤ X := by nlinarith
  constructor
  · rw [div_div, div_le_iff₀ (by positivity)]
    linarith
  · rw [mul_div_assoc', le_div_iff₀ hC, mul_comm z]
    linarith

/-- **Regime `A > D`.**  If `0 ≤ B`, `C > 0`, `z > 0` solves `C z ^ 2 + (D - A) z - B = 0`, and
`A - D > 8 * √(B * C)`, then `z` lies between `(A - D) / C` and `2 * (A - D) / C`. -/
theorem root_mem_Icc_of_lt_sub {A B C D z : ℝ} (hB : 0 ≤ B) (hC : 0 < C) (hz : 0 < z)
    (heq : C * z ^ 2 + (D - A) * z - B = 0) (hAD : 8 * √(B * C) < A - D) :
    (A - D) / C ≤ z ∧ z ≤ 2 * (A - D) / C := by
  set q := √(B * C)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = B * C := Real.sq_sqrt (mul_nonneg hB hC.le)
  set X := C * z
  have hX : 0 < X := mul_pos hC hz
  have hXeq : X * (X - (A - D)) = q ^ 2 := by
    simp only [X, hq2]
    linear_combination C * heq
  have hs : 0 < A - D := lt_of_le_of_lt (by positivity) hAD
  have hX1 : A - D ≤ X := by
    by_contra! h
    nlinarith [mul_pos hX (sub_pos.2 h)]
  have hX2 : X ≤ 2 * (A - D) := by
    by_contra! h
    nlinarith [mul_lt_mul_of_pos_left (h : 2 * (A - D) < X) hs]
  constructor
  · rw [div_le_iff₀ hC, mul_comm z]
    exact hX1
  · rw [le_div_iff₀ hC, mul_comm z]
    exact hX2

/-- **Regime `D > A`.**  If `0 ≤ B`, `0 ≤ C`, `z > 0` solves `C z ^ 2 + (D - A) z - B = 0`, and
`D - A > 8 * √(B * C)`, then `z` lies between `B / (2 * (D - A))` and `B / (D - A)`. -/
theorem root_mem_Icc_of_lt_sub' {A B C D z : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hz : 0 < z)
    (heq : C * z ^ 2 + (D - A) * z - B = 0) (hAD : 8 * √(B * C) < D - A) :
    B / (2 * (D - A)) ≤ z ∧ z ≤ B / (D - A) := by
  set q := √(B * C)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = B * C := Real.sq_sqrt (mul_nonneg hB hC)
  have ht : 0 < D - A := lt_of_le_of_lt (by positivity) hAD
  have hzt : z * (C * z + (D - A)) = B := by linear_combination heq
  have hCz : 0 ≤ C * z := mul_nonneg hC hz.le
  -- `C z * (C z + (D - A)) = q ^ 2`, so `C z ≤ D - A`
  have hCzeq : C * z * (C * z + (D - A)) = q ^ 2 := by
    rw [hq2, mul_assoc, hzt]
    ring
  have hCzt : C * z ≤ D - A := by
    by_contra! h
    nlinarith [mul_lt_mul_of_pos_left h ht]
  constructor
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hCzt hz.le]
  · rw [le_div_iff₀ ht]
    nlinarith [mul_nonneg hz.le hCz]

/-- **Regime `C = 0`.**  If `C = 0`, `B > 0` and `z > 0` solves `(D - A) z - B = 0`, then
`A < D` and `z = B / (D - A)`. -/
theorem root_eq_of_eq_zero {A B C D z : ℝ} (hC : C = 0) (hB : 0 < B) (hz : 0 < z)
    (heq : C * z ^ 2 + (D - A) * z - B = 0) : A < D ∧ z = B / (D - A) := by
  subst hC
  have h : (D - A) * z = B := by linarith
  have ht : 0 < D - A := by
    by_contra! ht
    nlinarith [mul_nonpos_of_nonpos_of_nonneg ht hz.le]
  exact ⟨by linarith, by rw [eq_div_iff ht.ne', mul_comm, h]⟩

end Maths.MobiusCycleProduct
