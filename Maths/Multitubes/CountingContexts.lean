/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.EquivFin

/-!
# Counting contexts on a finite set of displays

A response table gives the number of extensions at each request and display. A scalar
monitor at a threshold doubles the contribution of every display below or equal to that
threshold. The baseline and the threshold totals determine the table. The same table also
determines the totals obtained by choosing a request and a multiplicity at every display.

## Main definitions

* `Maths.CountingContext.total` is the baseline count at a fixed request.
* `Maths.CountingContext.monitoredTotal` is the count with a threshold monitor.
* `Maths.CountingContext.feedbackTotal` is the weighted count with display-dependent requests.

## Main results

* `Maths.CountingContext.monitoredTotals_eq_iff` characterizes equality of response tables
  by equality of the baseline and monitored totals.
* `Maths.CountingContext.feedbackTotals_eq_iff` characterizes equality of response tables
  by equality of all feedback totals.
* `Maths.CountingContext.monitoredTotals_eq_iff_feedbackTotals_eq` equates the two tests.
-/

@[expose] public section

namespace Maths.CountingContext

open Finset

variable {U Z : Type*} [Fintype Z]

/-- The total number of extensions at a fixed request. -/
def total (N : U → Z → ℕ) (u : U) : ℕ := ∑ z, N u z

/-- The total count when display `z` has multiplicity `w z` and request `f z`. -/
def feedbackTotal (N : U → Z → ℕ) (f : Z → U) (w : Z → ℕ) : ℕ :=
  ∑ z, N (f z) z * w z

/-- Equality of the response tables is equivalent to equality of all weighted counts with
display-dependent requests. -/
theorem feedbackTotals_eq_iff {N N' : U → Z → ℕ} :
    (∀ f w, feedbackTotal N f w = feedbackTotal N' f w) ↔ N = N' := by
  classical
  constructor
  · intro h
    funext u t
    simpa [feedbackTotal, mul_ite] using h (fun _ => u) (fun z => if z = t then 1 else 0)
  · rintro rfl f w
    rfl

variable [PartialOrder Z] [DecidableLE Z]

/-- The total count at request `u` with every contribution from a display at most `t` doubled. -/
def monitoredTotal (N : U → Z → ℕ) (u : U) (t : Z) : ℕ :=
  ∑ z, N u z * (if z ≤ t then 2 else 1)

private theorem monitoredTotal_eq_add_sum (N : U → Z → ℕ) (u : U) (t : Z) :
    monitoredTotal N u t = total N u + ∑ z ∈ univ.filter (· ≤ t), N u z := by
  rw [monitoredTotal, total, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  by_cases hz : z ≤ t <;> simp [hz, Nat.mul_two]

/-- Equality at all requests of the baseline and all threshold monitor counts is equivalent
to equality of the response tables. -/
theorem monitoredTotals_eq_iff {N N' : U → Z → ℕ} :
    (total N = total N' ∧ monitoredTotal N = monitoredTotal N') ↔ N = N' := by
  classical
  constructor
  · rintro ⟨hTotal, hMonitor⟩
    funext u t
    refine wellFounded_lt.induction (C := fun z => N u z = N' u z) t ?_
    intro t ih
    have hSum := congrFun (congrFun hMonitor u) t
    rw [monitoredTotal_eq_add_sum, monitoredTotal_eq_add_sum, hTotal] at hSum
    have hLower := Nat.add_left_cancel hSum
    have ht : t ∈ univ.filter (· ≤ t) := mem_filter.mpr ⟨mem_univ _, le_rfl⟩
    rw [← add_sum_erase _ (N u) ht, ← add_sum_erase _ (N' u) ht] at hLower
    have hStrict : ∑ z ∈ (univ.filter (· ≤ t)).erase t, N u z =
        ∑ z ∈ (univ.filter (· ≤ t)).erase t, N' u z := by
      apply sum_congr rfl
      intro z hz
      obtain ⟨hne, hle⟩ := mem_erase.mp hz
      exact ih z (lt_of_le_of_ne (mem_filter.mp hle).2 hne)
    rw [hStrict] at hLower
    exact Nat.add_right_cancel hLower
  · rintro rfl
    exact ⟨rfl, rfl⟩

/-- Baseline and threshold monitor counts agree exactly when all feedback counts agree. -/
theorem monitoredTotals_eq_iff_feedbackTotals_eq {N N' : U → Z → ℕ} :
    (total N = total N' ∧ monitoredTotal N = monitoredTotal N') ↔
      ∀ f w, feedbackTotal N f w = feedbackTotal N' f w :=
  monitoredTotals_eq_iff.trans feedbackTotals_eq_iff.symm

end Maths.CountingContext
