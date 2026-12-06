/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.LinearProgramming.FiniteInequality.OptimalCertificate

/-!
# Parametric residual tolerances

Fix the row vectors of a finite system of inequalities and let the offsets vary affinely with a
real parameter. Each extreme normalized certificate contributes one affine function of the
parameter. Their upper envelope gives the least feasible worst-residual level. If the certificate
family is empty, all levels are feasible at every parameter.

Each certificate attains the envelope on a closed interval, possibly empty or unbounded.
Throughout that interval its support preserves feasibility at every level. Tied certificates may
give different sparse subsystems at the same parameter.

## Main definitions

* `Maths.FiniteInequality.basicCertificates` is the finite family of extreme normalized
  certificates for the fixed row vectors.
* `Maths.FiniteInequality.activeParameters` is the set where a certificate's affine value
  dominates every basic certificate's value.

## Main results

* `Maths.FiniteInequality.isLeast_sup'_certificateLine` gives the least feasible level as a
  finite maximum when the certificate family is nonempty.
* `Maths.FiniteInequality.exists_mem_basicCertificates_activeParameters` gives a maximizing
  certificate at every parameter when the family is nonempty.
* `Maths.FiniteInequality.worstResidualAtMost_iff_on_active_support` allows one fixed support
  to test every level throughout its active parameter interval.
-/

@[expose] public section

namespace Maths.FiniteInequality

variable {State Row : Type*} [Fintype Row]

/-- The extreme normalized certificates, determined by the row vectors alone. -/
noncomputable def basicCertificates (delta : Row → State → ℝ) : Finset (Row → ℝ) :=
  (LinearProgramming.finite_extremePoints_standardFeasibleSet
    (LinearProgramming.normalizedFarkasMatrix (balanceMatrix delta) (fun _ => 1))
    LinearProgramming.normalizedFarkasRhs).toFinset

/-- A basic normalized certificate is characterized by independence of its augmented
support columns. -/
theorem mem_basicCertificates (delta : Row → State → ℝ) (c : Row → ℝ) :
    c ∈ basicCertificates delta ↔ IsNormalizedCertificate delta c ∧
      LinearIndependent ℝ (fun r : {r : Row // c r ≠ 0} => augmentedColumn delta r.1) := by
  rw [basicCertificates, Set.Finite.mem_toFinset,
    LinearProgramming.mem_extremePoints_standardFeasibleSet_iff]
  exact and_congr_left' (mem_normalizedFarkasCertificateSet_iff delta c)

/-- A normalized certificate exists exactly when a basic one exists. -/
theorem basicCertificates_nonempty_iff (delta : Row → State → ℝ) :
    (basicCertificates delta).Nonempty ↔ ∃ c, IsNormalizedCertificate delta c := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, ((mem_basicCertificates delta c).1 hc).1⟩
  · rintro ⟨c, hc⟩
    obtain ⟨d, hd, _, hind⟩ := exists_normalizedCertificate_linearIndependent_value_ge delta 0 hc
    exact ⟨d, (mem_basicCertificates delta d).2 ⟨hd, hind⟩⟩

/-- It suffices to test the finitely many basic normalized certificates at any offsets. -/
theorem worstResidualAtMost_iff_forall_basicCertificates [Fintype State]
    (delta : Row → State → ℝ) (base : Row → ℝ) (level : ℝ) :
    WorstResidualAtMost delta base level ↔
      ∀ c ∈ basicCertificates delta, certificateValue base c ≤ level := by
  rw [worstResidualAtMost_iff_normalizedDual_le]
  constructor
  · exact fun h c hc => h c ((mem_basicCertificates delta c).1 hc).1
  · intro h c hc
    obtain ⟨d, hd, hle, hind⟩ := exists_normalizedCertificate_linearIndependent_value_ge
      delta base hc
    exact hle.trans (h d ((mem_basicCertificates delta d).2 ⟨hd, hind⟩))

/-- With no basic certificate every real residual level is feasible, for arbitrary offsets. -/
theorem worstResidualAtMost_of_basicCertificates_eq_empty [Fintype State]
    (delta : Row → State → ℝ) (h : basicCertificates delta = ∅) (base : Row → ℝ) (level : ℝ) :
    WorstResidualAtMost delta base level := by
  simp [worstResidualAtMost_iff_forall_basicCertificates, h]

/-- The affine value of a certificate when each row offset has a fixed intercept and rate. -/
noncomputable def certificateLine (offset rate c : Row → ℝ) (t : ℝ) : ℝ :=
  certificateValue offset c + t * certificateValue rate c

/-- Evaluating a certificate at affine offsets gives its affine value at the parameter. -/
theorem certificateValue_affine (offset rate c : Row → ℝ) (t : ℝ) :
    certificateValue (fun r => offset r + t * rate r) c = certificateLine offset rate c t := by
  simp only [certificateLine, certificateValue, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun r _ => by ring

/-- A nonempty basic certificate family gives an attained least residual level at every
parameter, equal to the upper envelope of its affine values. -/
theorem isLeast_sup'_certificateLine [Fintype State] (delta : Row → State → ℝ)
    (h : (basicCertificates delta).Nonempty) (offset rate : Row → ℝ) (t : ℝ) :
    IsLeast {level | WorstResidualAtMost delta (fun r => offset r + t * rate r) level}
      ((basicCertificates delta).sup' h (fun c => certificateLine offset rate c t)) := by
  have hlevel (level : ℝ) : WorstResidualAtMost delta (fun r => offset r + t * rate r) level ↔
      (basicCertificates delta).sup' h (fun c => certificateLine offset rate c t) ≤ level := by
    rw [worstResidualAtMost_iff_forall_basicCertificates, Finset.sup'_le_iff]
    simp only [certificateValue_affine]
  exact ⟨(hlevel _).2 le_rfl, fun _ hx => (hlevel _).1 hx⟩

/-- The parameters where a given affine certificate value dominates all basic certificates. -/
def activeParameters (delta : Row → State → ℝ) (offset rate c : Row → ℝ) : Set ℝ :=
  {t | ∀ d ∈ basicCertificates delta, certificateLine offset rate d t ≤
    certificateLine offset rate c t}

/-- Every active parameter set is closed. -/
theorem isClosed_activeParameters (delta : Row → State → ℝ) (offset rate c : Row → ℝ) :
    IsClosed (activeParameters delta offset rate c) := by
  simp only [activeParameters, Set.ofPred_forall]
  exact isClosed_iInter fun d => isClosed_iInter fun _ =>
    isClosed_le (by unfold certificateLine; fun_prop) (by unfold certificateLine; fun_prop)

/-- Every active parameter set is convex, hence an interval of the real line. -/
theorem convex_activeParameters (delta : Row → State → ℝ) (offset rate c : Row → ℝ) :
    Convex ℝ (activeParameters delta offset rate c) := by
  intro a ha b hb p q hp hq hpq d hd
  have hline (e : Row → ℝ) : certificateLine offset rate e (p * a + q * b) =
      p * certificateLine offset rate e a + q * certificateLine offset rate e b := by
    unfold certificateLine
    calc
      _ = (p + q) * certificateValue offset e + (p * a + q * b) * certificateValue rate e := by
        rw [hpq, one_mul]
      _ = _ := by ring
  change certificateLine offset rate d (p * a + q * b) ≤
    certificateLine offset rate c (p * a + q * b)
  rw [hline, hline]
  exact add_le_add (mul_le_mul_of_nonneg_left (ha d hd) hp) (mul_le_mul_of_nonneg_left (hb d hd) hq)

/-- The active parameter intervals of the basic certificates cover the real line when at least
one normalized certificate exists. -/
theorem exists_mem_basicCertificates_activeParameters (delta : Row → State → ℝ)
    (h : (basicCertificates delta).Nonempty) (offset rate : Row → ℝ) (t : ℝ) :
    ∃ c ∈ basicCertificates delta, t ∈ activeParameters delta offset rate c := by
  obtain ⟨c, hc, heq⟩ := Finset.exists_mem_eq_sup' h (fun d => certificateLine offset rate d t)
  exact ⟨c, hc, fun d hd => (Finset.le_sup' (fun e => certificateLine offset rate e t) hd).trans
    heq.le⟩

/-- On its active interval the affine value of a basic certificate equals the least feasible
residual level. -/
theorem isLeast_certificateLine_of_mem_activeParameters [Fintype State]
    (delta : Row → State → ℝ) (offset rate : Row → ℝ) {c : Row → ℝ}
    (hc : c ∈ basicCertificates delta) {t : ℝ} (ht : t ∈ activeParameters delta offset rate c) :
    IsLeast {level | WorstResidualAtMost delta (fun r => offset r + t * rate r) level}
      (certificateLine offset rate c t) := by
  have h := isLeast_sup'_certificateLine delta ⟨c, hc⟩ offset rate t
  have heq := le_antisymm (Finset.sup'_le ⟨c, hc⟩ _ ht)
    (Finset.le_sup' (fun d => certificateLine offset rate d t) hc)
  rwa [heq] at h

/-- The support size of each basic normalized certificate is at most the row rank plus one. -/
theorem ncard_support_le_of_mem_basicCertificates [Fintype State] (delta : Row → State → ℝ)
    {c : Row → ℝ} (hc : c ∈ basicCertificates delta) :
    (Function.support c).ncard ≤ (Set.range delta).finrank ℝ + 1 := by
  classical
  change Nat.card {r // c r ≠ 0} ≤ _
  rw [Nat.card_eq_fintype_card]
  exact support_card_le_rank_add_one_of_linearIndependent delta c
    ((mem_basicCertificates delta c).1 hc).2

/-- Throughout the active interval of a basic certificate, its support determines feasibility at
every level. The witnessing potential can change when the remaining rows are restored. -/
theorem worstResidualAtMost_iff_on_active_support [Fintype State] (delta : Row → State → ℝ)
    (offset rate : Row → ℝ) {c : Row → ℝ} (hc : c ∈ basicCertificates delta) {t : ℝ}
    (ht : t ∈ activeParameters delta offset rate c) (level : ℝ) :
    WorstResidualAtMost delta (fun r => offset r + t * rate r) level ↔
      ∃ x : State → ℝ, ∀ r ∈ Function.support c,
        offset r + t * rate r - dotProduct (delta r) x ≤ level := by
  refine ⟨fun ⟨x, hx⟩ => ⟨x, fun r _ => hx r⟩, ?_⟩
  rintro ⟨x, hx⟩
  apply (worstResidualAtMost_iff_forall_basicCertificates ..).2
  intro d hd
  rw [certificateValue_affine]
  refine (ht d hd).trans ?_
  rw [← certificateValue_affine]
  exact certificateValue_le_of_support_residual_le ((mem_basicCertificates delta c).1 hc).1 hx

end Maths.FiniteInequality
