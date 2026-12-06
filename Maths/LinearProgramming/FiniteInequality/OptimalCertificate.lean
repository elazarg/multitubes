/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.LinearProgramming.FiniteInequality.Sparse

import Mathlib.Tactic.Linarith

/-!
# Optimal normalized certificates

An attained least worst-residual level has a matching normalized dual certificate.  The
certificate can be chosen on active rows of any supplied optimal potential, with support bounded
by the rank of the row vectors plus one.

## Main results

* `Maths.FiniteInequality.exists_normalizedCertificate_value_eq_of_isLeast`: an attained least
  residual level has a normalized certificate of the same value.
* `Maths.FiniteInequality.certificateValue_eq_iff_support_tight`: equality in weak duality is
  equivalent to tightness on the certificate support.
* `Maths.FiniteInequality.isLeast_worstResidualAtMost_of_certificate`: a matching feasible point
  and normalized certificate certify global optimality.
* `Maths.FiniteInequality.exists_rankSparse_normalizedCertificate_of_isLeast`: an optimal
  certificate can be chosen active at a supplied optimal point and rank-sparse.
* `Maths.FiniteInequality.exists_rankSparse_subsystem_iff_worstResidualAtMost`: one subsystem
  of at most the row rank plus one constraints preserves feasibility at every residual level.

## References

* A. Schrijver, *Theory of Linear and Integer Programming*, Wiley (1986), for linear programming
  duality.

## Tags

complementary slackness, active constraints, Chebyshev approximation, minimax, sparse certificate,
rank
-/

@[expose] public section

namespace Maths

noncomputable section

namespace FiniteInequality

open scoped BigOperators

universe uS uR

variable {State : Type uS} {Row : Type uR}
variable [Fintype State] [Fintype Row]

/-- An attained least worst-residual level has a normalized certificate with matching value. -/
theorem exists_normalizedCertificate_value_eq_of_isLeast
    (delta : Row → State → ℝ) (base : Row → ℝ) {level : ℝ}
    (hleast : IsLeast {candidate | WorstResidualAtMost delta base candidate} level) :
    ∃ coefficient, IsNormalizedCertificate delta coefficient ∧
      certificateValue base coefficient = level := by
  classical
  have hexists : ∃ coefficient, IsNormalizedCertificate delta coefficient := by
    by_contra hnone
    have hall (candidate : ℝ) : WorstResidualAtMost delta base candidate :=
      (worstResidualAtMost_iff_normalizedDual_le delta base candidate).mpr fun coefficient hcert =>
        (hnone ⟨coefficient, hcert⟩).elim
    have := hleast.2 (hall (level - 1))
    linarith
  obtain ⟨coefficient, hcertificate, hmaximal⟩ :=
    exists_maximizing_normalizedCertificate delta base hexists
  exact ⟨coefficient, hcertificate, le_antisymm
    (certificateValue_le_of_worstResidualAtMost hleast.1 hcertificate)
    (hleast.2 ((worstResidualAtMost_iff_normalizedDual_le delta base _).2 hmaximal))⟩

private theorem weighted_residual_eq
    (delta : Row → State → ℝ) (base : Row → ℝ) (point : State → ℝ)
    {coefficient : Row → ℝ} (hcertificate : IsNormalizedCertificate delta coefficient) :
    (∑ row, coefficient row *
      (base row - dotProduct (delta row) point)) = certificateValue base coefficient := by
  classical
  simp only [mul_sub, Finset.sum_sub_distrib, certificateValue]
  suffices ∑ row, coefficient row * dotProduct (delta row) point = 0 by rw [this, sub_zero]
  rw [sum_mul_dotProduct]
  simp [hcertificate.2.2]

/-- A normalized certificate bounds the residual level using only the rows on its support. -/
theorem certificateValue_le_of_support_residual_le
    {delta : Row → State → ℝ} {base : Row → ℝ} {c : Row → ℝ} {x : State → ℝ} {level : ℝ}
    (hc : IsNormalizedCertificate delta c)
    (hx : ∀ r, c r ≠ 0 → base r - dotProduct (delta r) x ≤ level) :
    certificateValue base c ≤ level := by
  calc
    certificateValue base c = ∑ r, c r * (base r - dotProduct (delta r) x) :=
      (weighted_residual_eq delta base x hc).symm
    _ ≤ ∑ r, c r * level := Finset.sum_le_sum fun r _ => by
      by_cases hr : c r = 0
      · simp [hr]
      · exact mul_le_mul_of_nonneg_left (hx r hr) (hc.1 r)
    _ = level := by rw [← Finset.sum_mul, hc.2.1, one_mul]

/-- Equality in weak duality holds exactly when every row in the positive certificate support is
tight at the feasible point. -/
theorem certificateValue_eq_iff_support_tight
    (delta : Row → State → ℝ) (base : Row → ℝ) (point : State → ℝ) (level : ℝ)
    {coefficient : Row → ℝ} (hcertificate : IsNormalizedCertificate delta coefficient)
    (hrows : ∀ row, base row - dotProduct (delta row) point ≤ level) :
    certificateValue base coefficient = level ↔
      ∀ row, 0 < coefficient row →
        base row - dotProduct (delta row) point = level := by
  classical
  let slack := fun row => level - (base row - dotProduct (delta row) point)
  have hslack (row) : 0 ≤ slack row := by dsimp [slack]; linarith [hrows row]
  have hsum : (∑ row, coefficient row * slack row) =
      level - certificateValue base coefficient := by
    dsimp [slack]
    rw [← weighted_residual_eq delta base point hcertificate]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hcertificate.2.1, one_mul]
  constructor
  · intro hvalue row hpositive
    have hzero : ∑ row, coefficient row * slack row = 0 := by rw [hsum, hvalue, sub_self]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ)
      (fun candidate _ => mul_nonneg (hcertificate.1 candidate) (hslack candidate))).mp
        hzero row (Finset.mem_univ row)
    have : slack row = 0 := (mul_eq_zero.mp hterm).resolve_left hpositive.ne'
    dsimp [slack] at this
    linarith
  · intro htight
    have hzero : ∑ row, coefficient row * slack row = 0 := by
      apply Finset.sum_eq_zero
      intro row _
      by_cases hcoefficient : coefficient row = 0
      · simp [hcoefficient]
      · have hpositive := lt_of_le_of_ne (hcertificate.1 row) (Ne.symm hcoefficient)
        simp [slack, htight row hpositive]
    rw [hsum] at hzero
    linarith

/-- A positive coefficient in a matching normalized certificate marks a tight row. -/
theorem eq_of_pos_of_certificateValue_eq
    (delta : Row → State → ℝ) (base : Row → ℝ) (point : State → ℝ) (level : ℝ)
    {coefficient : Row → ℝ} (hcertificate : IsNormalizedCertificate delta coefficient)
    (hrows : ∀ row, base row - dotProduct (delta row) point ≤ level)
    (hvalue : certificateValue base coefficient = level) {row : Row}
    (hpositive : 0 < coefficient row) :
    base row - dotProduct (delta row) point = level :=
  (certificateValue_eq_iff_support_tight delta base point level hcertificate hrows).mp
    hvalue row hpositive

/-- A feasible level and a normalized certificate of the same value certify that the level is
globally least. -/
theorem isLeast_worstResidualAtMost_of_certificate
    (delta : Row → State → ℝ) (base : Row → ℝ) {level : ℝ}
    (hlevel : WorstResidualAtMost delta base level)
    {coefficient : Row → ℝ} (hcertificate : IsNormalizedCertificate delta coefficient)
    (hvalue : certificateValue base coefficient = level) :
    IsLeast {candidate | WorstResidualAtMost delta base candidate} level := by
  refine ⟨hlevel, fun candidate hcandidate => ?_⟩
  rw [← hvalue]
  exact certificateValue_le_of_worstResidualAtMost hcandidate hcertificate

/-- At an attained least level, an optimal certificate can be chosen on tight rows of any supplied
optimal point, with support at most the row-vector rank plus one. -/
theorem exists_rankSparse_normalizedCertificate_of_isLeast
    (delta : Row → State → ℝ) (base : Row → ℝ) {level : ℝ}
    (hleast : IsLeast {candidate | WorstResidualAtMost delta base candidate} level)
    {point : State → ℝ}
    (hpoint : ∀ row, base row - dotProduct (delta row) point ≤ level) :
    ∃ coefficient, IsNormalizedCertificate delta coefficient ∧
      certificateValue base coefficient = level ∧
      (∀ row, 0 < coefficient row →
        base row - dotProduct (delta row) point = level) ∧
      Fintype.card {row : Row // coefficient row ≠ 0} ≤
        (Set.range delta).finrank ℝ + 1 := by
  obtain ⟨initial, hinitial, hinitialValue⟩ :=
    exists_normalizedCertificate_value_eq_of_isLeast delta base hleast
  obtain ⟨coefficient, hcertificate, hinitialLe, hlinear⟩ :=
    exists_normalizedCertificate_linearIndependent_value_ge delta base hinitial
  have hvalueLe := certificateValue_le_of_worstResidualAtMost hleast.1 hcertificate
  have hvalue : certificateValue base coefficient = level := by linarith
  refine ⟨coefficient, hcertificate, hvalue,
    (certificateValue_eq_iff_support_tight delta base point level hcertificate hpoint).mp hvalue,
    ?_⟩
  exact support_card_le_rank_add_one_of_linearIndependent delta coefficient hlinear

/-- A single subsystem of at most the row rank plus one preserves all feasible worst-residual
levels. The potential witnessing feasibility may change when the deleted rows are restored. -/
theorem exists_rankSparse_subsystem_iff_worstResidualAtMost
    (delta : Row → State → ℝ) (base : Row → ℝ) :
    ∃ rows : Set Row, rows.ncard ≤ (Set.range delta).finrank ℝ + 1 ∧
      ∀ level, WorstResidualAtMost delta base level ↔
        ∃ x : State → ℝ, ∀ r ∈ rows, base r - dotProduct (delta r) x ≤ level := by
  classical
  by_cases hex : ∃ c, IsNormalizedCertificate delta c
  · obtain ⟨a, ha, hmax⟩ := exists_maximizing_normalizedCertificate delta base hex
    obtain ⟨c, hc, hac, hind⟩ := exists_normalizedCertificate_linearIndependent_value_ge
      delta base ha
    let rows : Set Row := {r | c r ≠ 0}
    refine ⟨rows, ?_, fun level => ⟨fun ⟨x, hx⟩ => ⟨x, fun r _ => hx r⟩, ?_⟩⟩
    · change Nat.card {r // c r ≠ 0} ≤ _
      rw [Nat.card_eq_fintype_card]
      exact support_card_le_rank_add_one_of_linearIndependent delta c hind
    · rintro ⟨x, hx⟩
      apply (worstResidualAtMost_iff_normalizedDual_le delta base level).2
      intro d hd
      refine ((hmax d hd).trans hac).trans ?_
      exact certificateValue_le_of_support_residual_le hc hx
  · refine ⟨∅, by simp, fun level => ⟨fun _ => ⟨0, by simp⟩, fun _ => ?_⟩⟩
    exact (worstResidualAtMost_iff_normalizedDual_le delta base level).2
      fun c hc => (hex ⟨c, hc⟩).elim

end FiniteInequality

end

end Maths
