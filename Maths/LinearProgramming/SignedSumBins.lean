/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.Log

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Dyadic bins of signed sums

Fix reals `w i`, `i : ι`, and let `M = Fintype.card ι`.  Their *signed sums* are the values
`∑ i, c i * w i` with coefficients `c i ∈ {-1, 0, 1}` (`Maths.LinearProgramming.signedSums`).
There can be `3 ^ M` of them, yet however the `w i` are chosen, the absolute values of the nonzero
ones meet only `O(M log M)` *dyadic bins*.  The bin of `x ≠ 0` is the integer `k` with
`2 ^ k ≤ |x| < 2 ^ (k + 1)`, that is `Int.log 2 |x|`
(`Maths.LinearProgramming.signedSumBins`).

**Superincreasing values.**  Reals `x 0, …, x (n - 1)` are *superincreasing* when each exceeds in
absolute value the sum of the absolute values of the earlier ones; in particular `x 0 ≠ 0`.  A
combination `∑ j ∈ range n, c j * x j` with integer coefficients `|c j| ≤ 1` then vanishes only
when every coefficient is zero, since the last term with nonzero coefficient outweighs all the
earlier ones (`Maths.LinearProgramming.eq_zero_of_sum_eq_zero_of_superincreasing`).  So distinct
subsets of `range n` have distinct sums
(`Maths.LinearProgramming.eq_of_sum_eq_of_superincreasing`).  Nonzero values each more than twice
the previous one in absolute value are superincreasing
(`Maths.LinearProgramming.superincreasing_of_two_mul_abs_lt`), and nonzero reals whose bins differ
by at least two differ by more than the factor two
(`Maths.LinearProgramming.two_mul_abs_lt_abs_of_log_add_two_le`).

**Counting bins.**  If the nonzero signed sums meet at least `2 * k - 1` bins, every other bin
holds a signed sum `x j`, `j < k`, and each `x (j + 1)` is more than twice `x j` in absolute
value.  So `x 0, …, x (k - 1)` are superincreasing and their `2 ^ k` subset sums are distinct.
The sum over `S` is the value at `w` of the integer coefficient vector `∑ j ∈ S, a j`, where `a j`
is a coefficient vector of `x j`, so these vectors are distinct as well.  They lie in the box
`[-k, k] ^ ι`, hence `2 ^ k ≤ (2 * k + 1) ^ M`
(`Maths.LinearProgramming.two_pow_le_of_two_mul_le_card_signedSumBins`).  For
`k = 4 * M * (c + 2)` with `c = Nat.clog 2 M`, the right side is smaller than the left, so there
are at most `8 * M * (Nat.clog 2 M + 2)` bins (`Maths.LinearProgramming.card_signedSumBins_le`).

## Main definitions

* `Maths.LinearProgramming.signedSums`: the signed sums of finitely many reals, with coefficients
  in `{-1, 0, 1}`.
* `Maths.LinearProgramming.signedSumBins`: the dyadic bins `Int.log 2 |x|` of the nonzero signed
  sums `x`.

## Main results

* `Maths.LinearProgramming.eq_zero_of_sum_eq_zero_of_superincreasing`: superincreasing values have
  no nontrivial vanishing combination with coefficients in `{-1, 0, 1}`.
* `Maths.LinearProgramming.eq_of_sum_eq_of_superincreasing`: superincreasing values have distinct
  subset sums.
* `Maths.LinearProgramming.superincreasing_of_two_mul_abs_lt`: nonzero values that more than
  double in absolute value at each step are superincreasing.
* `Maths.LinearProgramming.two_pow_le_of_two_mul_le_card_signedSumBins`: signed sums meeting at
  least `2 * k - 1` bins force `2 ^ k ≤ (2 * k + 1) ^ M`.
* `Maths.LinearProgramming.card_signedSumBins_le`: **the bin bound**, at most
  `8 * M * (Nat.clog 2 M + 2)` bins.

## References

* D. Dadush, Z. K. Koh, B. Natura and L. A. Végh, *An accelerated Newton–Dinkelbach method and
  its application to two variables per inequality systems*, ESA 2021; full version
  arXiv:2004.08634, Lemma 3.5, for the bound on the number of dyadic bins.

## Tags

signed sum, dyadic bin, superincreasing sequence, subset sum, strongly polynomial algorithm
-/

@[expose] public section

noncomputable section

open Finset

namespace Maths
namespace LinearProgramming

/-! ### Superincreasing values -/

section Superincreasing

/-- **Superincreasing values have no small dependence.**  If each of `x 0, …, x (n - 1)` exceeds in
absolute value the sum of the absolute values of the earlier ones, then a vanishing combination
`∑ j ∈ range n, c j * x j = 0` with integer coefficients `|c j| ≤ 1` has all coefficients zero. -/
theorem eq_zero_of_sum_eq_zero_of_superincreasing {n : ℕ} {x : ℕ → ℝ}
    (hx : ∀ t < n, ∑ j ∈ range t, |x j| < |x t|) {c : ℕ → ℤ} (hc : ∀ j < n, |c j| ≤ 1)
    (hsum : ∑ j ∈ range n, (c j : ℝ) * x j = 0) : ∀ j < n, c j = 0 := by
  induction n with
  | zero => exact fun j hj => absurd hj (Nat.not_lt_zero j)
  | succ n ih =>
    rw [sum_range_succ] at hsum
    have hcn : c n = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |(c n : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hne
      have h2 : |(c n : ℝ)| * |x n| ≤ ∑ j ∈ range n, |x j| := by
        rw [← abs_mul, show (c n : ℝ) * x n = -∑ j ∈ range n, (c j : ℝ) * x j by linarith,
          abs_neg]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
        have hcj : |(c j : ℝ)| ≤ 1 := by
          rw [← Int.cast_abs]
          exact_mod_cast hc j (by have := mem_range.1 hj; omega)
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) hcj
      have h3 := hx n (Nat.lt_succ_self n)
      have h4 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (x n))
      linarith
    have hrest : ∑ j ∈ range n, (c j : ℝ) * x j = 0 := by simpa [hcn] using hsum
    intro j hj
    by_cases hjn : j < n
    · exact ih (fun t ht => hx t (by omega)) (fun j hj => hc j (by omega)) hrest j hjn
    · obtain rfl : j = n := by omega
      exact hcn

/-- **Superincreasing values have distinct subset sums.**  If each of `x 0, …, x (n - 1)` exceeds
in absolute value the sum of the absolute values of the earlier ones, then two subsets of
`range n` with the same sum of values are equal. -/
theorem eq_of_sum_eq_of_superincreasing {n : ℕ} {x : ℕ → ℝ}
    (hx : ∀ t < n, ∑ j ∈ range t, |x j| < |x t|) {S T : Finset ℕ} (hS : S ⊆ range n)
    (hT : T ⊆ range n) (h : ∑ j ∈ S, x j = ∑ j ∈ T, x j) : S = T := by
  let c : ℕ → ℤ := fun j => (if j ∈ S then 1 else 0) - (if j ∈ T then 1 else 0)
  have hc : ∀ j < n, |c j| ≤ 1 := fun j _ => by
    simp only [c]
    split_ifs <;> simp
  have hsum : ∑ j ∈ range n, (c j : ℝ) * x j = 0 := by
    simp only [c, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, sub_mul, ite_mul,
      one_mul, zero_mul, sum_sub_distrib, sum_ite_mem, inter_eq_right.2 hS, inter_eq_right.2 hT,
      h, sub_self]
  have h0 := eq_zero_of_sum_eq_zero_of_superincreasing hx hc hsum
  ext j
  by_cases hj : j < n
  · have hcj := h0 j hj
    simp only [c] at hcj
    by_cases hjS : j ∈ S <;> by_cases hjT : j ∈ T <;> simp_all
  · have h1 : j ∉ S := fun hm => hj (mem_range.1 (hS hm))
    have h2 : j ∉ T := fun hm => hj (mem_range.1 (hT hm))
    simp [h1, h2]

/-- **Doubling values are superincreasing.**  If `x 0 ≠ 0` and each of `x 1, …, x (n - 1)` is
more than twice the previous value in absolute value, then each exceeds in absolute value the sum
of the absolute values of the earlier ones. -/
theorem superincreasing_of_two_mul_abs_lt {n : ℕ} {x : ℕ → ℝ} (h0 : x 0 ≠ 0)
    (h : ∀ j, j + 1 < n → 2 * |x j| < |x (j + 1)|) :
    ∀ t < n, ∑ j ∈ range t, |x j| < |x t| := by
  intro t
  induction t with
  | zero => exact fun _ => by simpa using h0
  | succ t ih =>
    intro ht
    rw [sum_range_succ]
    have h1 := ih (by omega)
    have h2 := h t ht
    linarith

/-- **Bins two apart.**  If `y ≠ 0` and the dyadic bin `Int.log 2 |y|` is at least two above the
bin `Int.log 2 |x|`, then `|y|` exceeds `|x|` by more than the factor two. -/
theorem two_mul_abs_lt_abs_of_log_add_two_le {x y : ℝ} (hy : y ≠ 0)
    (h : Int.log 2 |x| + 2 ≤ Int.log 2 |y|) : 2 * |x| < |y| := by
  have h1 : |x| < (2 : ℝ) ^ (Int.log 2 |x| + 1) := by
    exact_mod_cast Int.lt_zpow_succ_log_self (by norm_num : 1 < 2) |x|
  have h2 : (2 : ℝ) ^ Int.log 2 |y| ≤ |y| := by
    exact_mod_cast Int.zpow_log_le_self (by norm_num : 1 < 2) (abs_pos.2 hy)
  have h3 : (2 : ℝ) ^ (Int.log 2 |x| + 2) ≤ (2 : ℝ) ^ Int.log 2 |y| :=
    zpow_le_zpow_right₀ (by norm_num) h
  have h4 : (2 : ℝ) ^ (Int.log 2 |x| + 2) = 2 * (2 : ℝ) ^ (Int.log 2 |x| + 1) := by
    rw [show Int.log 2 |x| + 2 = Int.log 2 |x| + 1 + 1 by ring, zpow_add_one₀ two_ne_zero]
    ring
  linarith

end Superincreasing

/-! ### Signed sums and their dyadic bins -/

section SignedSums

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The *signed sums* of the reals `w i`: the values `∑ i, c i * w i` over all coefficient vectors
`c` with entries in `{-1, 0, 1}`. -/
def signedSums (w : ι → ℝ) : Finset ℝ :=
  (Fintype.piFinset fun _ : ι => Icc (-1 : ℤ) 1).image fun c => ∑ i, (c i : ℝ) * w i

/-- The *dyadic bins* of the nonzero signed sums of the reals `w i`: the integers
`Int.log 2 |x|` over the nonzero signed sums `x`, the bin of `x` being the `k` with
`2 ^ k ≤ |x| < 2 ^ (k + 1)`. -/
def signedSumBins (w : ι → ℝ) : Finset ℤ :=
  ((signedSums w).filter (· ≠ 0)).image fun x => Int.log 2 |x|

/-- A real is a signed sum of the `w i` exactly when it is `∑ i, c i * w i` for a coefficient
vector `c` with entries in `{-1, 0, 1}`. -/
theorem mem_signedSums {w : ι → ℝ} {x : ℝ} :
    x ∈ signedSums w ↔ ∃ c : ι → ℤ, (∀ i, c i ∈ Icc (-1 : ℤ) 1) ∧ ∑ i, (c i : ℝ) * w i = x := by
  simp only [signedSums, mem_image, Fintype.mem_piFinset]

/-- An integer is a dyadic bin of the signed sums of the `w i` exactly when it is
`Int.log 2 |x|` for a nonzero signed sum `x`. -/
theorem mem_signedSumBins {w : ι → ℝ} {k : ℤ} :
    k ∈ signedSumBins w ↔ ∃ x ∈ signedSums w, x ≠ 0 ∧ Int.log 2 |x| = k := by
  simp only [signedSumBins, mem_image, mem_filter, and_assoc]

/-- **Many bins force a large coefficient box.**  If the nonzero signed sums of the `M` reals
`w i` meet at least `2 * k - 1` dyadic bins, then `2 ^ k ≤ (2 * k + 1) ^ M`.  Every other bin
holds a signed sum, these `k` sums are superincreasing, and their `2 ^ k` subset sums come from
distinct integer coefficient vectors in `[-k, k] ^ ι`. -/
theorem two_pow_le_of_two_mul_le_card_signedSumBins (w : ι → ℝ) {k : ℕ}
    (hk : 2 * k ≤ #(signedSumBins w) + 1) : 2 ^ k ≤ (2 * k + 1) ^ Fintype.card ι := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  set B := signedSumBins w
  let e := B.orderEmbOfFin rfl
  -- every other bin, in increasing order
  let b : ℕ → ℤ := fun j => if h : 2 * j < #B then e ⟨2 * j, h⟩ else 0
  have hbB : ∀ j < k, b j ∈ B := by
    intro j hj
    have h : 2 * j < #B := by omega
    simp only [b, h, ↓reduceDIte]
    exact B.orderEmbOfFin_mem rfl _
  have hb : ∀ j, j + 1 < k → b j + 2 ≤ b (j + 1) := by
    intro j hj
    have h0 : 2 * j < #B := by omega
    have h1 : 2 * j + 1 < #B := by omega
    have h2 : 2 * (j + 1) < #B := by omega
    have a1 : e ⟨2 * j, h0⟩ < e ⟨2 * j + 1, h1⟩ := e.strictMono (Fin.mk_lt_mk.2 (by omega))
    have a2 : e ⟨2 * j + 1, h1⟩ < e ⟨2 * (j + 1), h2⟩ := e.strictMono (Fin.mk_lt_mk.2 (by omega))
    simp only [b, h0, h2, ↓reduceDIte]
    omega
  -- a signed sum in each chosen bin, with its coefficient vector
  have hrep : ∀ j < k, ∃ a : ι → ℤ, (∀ i, a i ∈ Icc (-1 : ℤ) 1) ∧
      ∑ i, (a i : ℝ) * w i ≠ 0 ∧ Int.log 2 |∑ i, (a i : ℝ) * w i| = b j := by
    intro j hj
    obtain ⟨x, hx, hx0, hlog⟩ := mem_signedSumBins.1 (hbB j hj)
    obtain ⟨a, ha, rfl⟩ := mem_signedSums.1 hx
    exact ⟨a, ha, hx0, hlog⟩
  choose! a ha hx0 hlog using hrep
  let x : ℕ → ℝ := fun j => ∑ i, (a j i : ℝ) * w i
  have hsup : ∀ t < k, ∑ j ∈ range t, |x j| < |x t| :=
    superincreasing_of_two_mul_abs_lt (x := x) (hx0 0 hk0) fun j hj =>
      two_mul_abs_lt_abs_of_log_add_two_le (hx0 (j + 1) hj)
        (by rw [hlog j (by omega), hlog (j + 1) hj]; exact hb j hj)
  -- subsets of `range k` map injectively to coefficient vectors in `[-k, k] ^ ι`
  let C : Finset ℕ → ι → ℤ := fun S i => ∑ j ∈ S, a j i
  have hval : ∀ S : Finset ℕ, ∑ i, (C S i : ℝ) * w i = ∑ j ∈ S, x j := by
    intro S
    simp only [C, x, Int.cast_sum, sum_mul]
    exact sum_comm
  have hmaps : Set.MapsTo C (range k).powerset
      (Fintype.piFinset fun _ : ι => Icc (-(k : ℤ)) k) := by
    intro S hS
    rw [mem_coe, mem_powerset] at hS
    rw [mem_coe, Fintype.mem_piFinset]
    intro i
    refine mem_Icc.2 (abs_le.1 ?_)
    calc |C S i| ≤ ∑ j ∈ S, |a j i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ S, (1 : ℤ) := sum_le_sum fun j hj =>
          abs_le.2 (mem_Icc.1 (ha j (mem_range.1 (hS hj)) i))
      _ = #S := by simp
      _ ≤ k := by exact_mod_cast (card_le_card hS).trans (card_range k).le
  have hinj : Set.InjOn C (range k).powerset := by
    intro S hS T hT hST
    rw [mem_coe, mem_powerset] at hS hT
    refine eq_of_sum_eq_of_superincreasing hsup hS hT ?_
    rw [← hval S, ← hval T, hST]
  have hcard := card_le_card_of_injOn C hmaps hinj
  rw [card_powerset, card_range, Fintype.card_piFinset, prod_const, card_univ,
    Int.card_Icc] at hcard
  have h2k : ((k : ℤ) + 1 - -(k : ℤ)).toNat = 2 * k + 1 := by omega
  rwa [h2k] at hcard

/-- **Signed sums meet `O(M log M)` dyadic bins.**  The nonzero signed sums of `M` reals, with
coefficients in `{-1, 0, 1}`, meet at most `8 * M * (Nat.clog 2 M + 2)` dyadic bins, however the
reals are chosen. -/
theorem card_signedSumBins_le (w : ι → ℝ) :
    #(signedSumBins w) ≤ 8 * Fintype.card ι * (Nat.clog 2 (Fintype.card ι) + 2) := by
  set M := Fintype.card ι
  rcases Nat.eq_zero_or_pos M with hM0 | hM0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hM0
    have hB : signedSumBins w = ∅ := by
      refine image_eq_empty.2 (filter_eq_empty_iff.2 fun x hx => ?_)
      obtain ⟨a, -, rfl⟩ := mem_signedSums.1 hx
      simp
    rw [hB, card_empty]
    exact Nat.zero_le _
  set c := Nat.clog 2 M
  by_contra! hlt
  have key := two_pow_le_of_two_mul_le_card_signedSumBins w (k := 4 * M * (c + 2))
    (by linarith)
  have hMc : M ≤ 2 ^ c := Nat.le_pow_clog (by norm_num) M
  have hc1 : c + 1 < 2 ^ (c + 1) := Nat.lt_two_pow_self
  have hc2 : c + 2 ≤ 2 * 2 ^ c := by rw [pow_succ] at hc1; omega
  have hP : 1 ≤ 2 ^ c := Nat.one_le_two_pow
  have hbase : 2 * (4 * M * (c + 2)) + 1 < 2 ^ (4 * (c + 2)) := by
    have e : 2 ^ (4 * (c + 2)) = 256 * (2 ^ c) ^ 4 := by ring
    have hMc2 := Nat.mul_le_mul hMc hc2
    have hP2 : 1 ≤ (2 ^ c) ^ 2 := Nat.one_le_pow _ _ hP
    have hP4 : (2 ^ c) ^ 2 ≤ (2 ^ c) ^ 4 := Nat.pow_le_pow_right hP (by norm_num)
    rw [e]
    nlinarith
  have hlt2 : (2 * (4 * M * (c + 2)) + 1) ^ M < 2 ^ (4 * M * (c + 2)) :=
    calc (2 * (4 * M * (c + 2)) + 1) ^ M < (2 ^ (4 * (c + 2))) ^ M :=
          Nat.pow_lt_pow_left hbase (by omega)
      _ = 2 ^ (4 * M * (c + 2)) := by rw [← pow_mul]; ring_nf
  exact absurd key (not_le.2 hlt2)

end SignedSums

end LinearProgramming
end Maths
