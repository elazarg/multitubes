/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Association of events in a finite sample space

Conditional association compares products of counts in a conditioning event. Under
nonnegative conditional association, strict association of an event with one member of
a family propagates to its conjunction with the entire family, provided that the
conjunction is possible.

## Main definitions

* `Maths.CountingAssociation.Nonneg` and `Maths.CountingAssociation.Positive` express
  conditional association using counts.

## Main results

* `Maths.CountingAssociation.positive_inter` propagates strict association to an intersection.
* `Maths.CountingAssociation.positive_inf_of_mem` propagates it from an individual event to
  a finite conjunction.
* `Maths.CountingAssociation.exists_positive_of_positive_inf` recovers strict association
  with an individual event using nonnegative association with unions.
-/

@[expose] public section

namespace Maths.CountingAssociation

open Finset

variable {Ω : Type*} [DecidableEq Ω]

/-- Events `A` and `B` are nonnegatively associated conditional on `D` if the product
of their counts in `D` is at most the joint count times the count of `D`. -/
def Nonneg (D A B : Finset Ω) : Prop :=
  #(D ∩ A) * #(D ∩ B) ≤ #(D ∩ (A ∩ B)) * #D

/-- Events `A` and `B` are strictly positively associated conditional on `D` if the product
of their counts in `D` is strictly less than the joint count times the count of `D`. -/
def Positive (D A B : Finset Ω) : Prop :=
  #(D ∩ A) * #(D ∩ B) < #(D ∩ (A ∩ B)) * #D

/-- Strict association with `B` propagates to `B ∩ C` when `C` is nonnegatively
associated with `A` conditional on `D ∩ B` and the intersection in `D` is nonempty. -/
theorem positive_inter {D A B C : Finset Ω}
    (hAB : Positive D A B) (hAC : Nonneg (D ∩ B) A C)
    (hBC : (D ∩ (B ∩ C)).Nonempty) : Positive D A (B ∩ C) := by
  unfold Positive at hAB ⊢
  unfold Nonneg at hAC
  have hAC' : #(D ∩ (A ∩ B)) * #(D ∩ (B ∩ C)) ≤
      #(D ∩ (A ∩ (B ∩ C))) * #(D ∩ B) := by
    simpa only [inter_assoc, inter_left_comm, inter_comm] using hAC
  apply Nat.lt_of_mul_lt_mul_right
  calc
    #(D ∩ A) * #(D ∩ (B ∩ C)) * #(D ∩ B) =
        (#(D ∩ A) * #(D ∩ B)) * #(D ∩ (B ∩ C)) := by ac_rfl
    _ < (#(D ∩ (A ∩ B)) * #D) * #(D ∩ (B ∩ C)) :=
      Nat.mul_lt_mul_of_pos_right hAB (card_pos.mpr hBC)
    _ = (#(D ∩ (A ∩ B)) * #(D ∩ (B ∩ C))) * #D := by ac_rfl
    _ ≤ (#(D ∩ (A ∩ (B ∩ C))) * #(D ∩ B)) * #D :=
      Nat.mul_le_mul_right _ hAC'
    _ = #(D ∩ (A ∩ (B ∩ C))) * #D * #(D ∩ B) := by ac_rfl

/-- Strict association with one event in a finite family implies strict association with
their conjunction when it is possible and adding any remaining event is nonnegatively
associated with `A` conditional on the conjunction already imposed. -/
theorem positive_inf_of_mem [Fintype Ω] {ι : Type*} [DecidableEq ι]
    {D A : Finset Ω} (E : ι → Finset Ω) {s : Finset ι} {i : ι}
    (hi : i ∈ s) (hAi : Positive D A (E i)) (hs : (D ∩ s.inf E).Nonempty)
    (h : ∀ t ⊆ s, ∀ j ∈ s, j ∉ t → Nonneg (D ∩ t.inf E) A (E j)) :
    Positive D A (s.inf E) := by
  have aux (t : Finset ι) (ht : t ⊆ s) (hit : i ∉ t) :
      Positive D A ((insert i t).inf E) := by
    induction t using Finset.induction_on with
    | empty => simpa using hAi
    | @insert j u hj ih =>
      have hus : u ⊆ s := (subset_insert _ _).trans ht
      have hiu : i ∉ u := fun hiu => hit (mem_insert_of_mem hiu)
      have hji : j ≠ i := fun hji => hit (hji ▸ mem_insert_self j u)
      have hsub : insert i u ⊆ s := insert_subset hi hus
      have hj' : j ∉ insert i u := fun hj' => (mem_insert.mp hj').elim hji hj
      have hcomm : insert i (insert j u) = insert j (insert i u) := insert_comm _ _ _
      rw [hcomm, inf_insert]
      change Positive D A (E j ∩ (insert i u).inf E)
      rw [inter_comm]
      apply positive_inter (ih hus hiu) (h _ hsub j (ht (mem_insert_self j u)) hj')
      exact hs.mono (inter_subset_inter_left (subset_inter (Finset.inf_mono hsub)
        (Finset.inf_le (ht (mem_insert_self j u)))))
  simpa only [insert_erase hi] using aux (s.erase i) (erase_subset ..) (notMem_erase i s)

/-- Under nonnegative association with the union, strict association with an
intersection implies strict association with at least one of its two events. -/
theorem positive_or_of_positive_inter {D A B C : Finset Ω}
    (hInter : Positive D A (B ∩ C)) (hUnion : Nonneg D A (B ∪ C)) :
    Positive D A B ∨ Positive D A C := by
  by_contra! h
  obtain ⟨hB, hC⟩ := h
  unfold Positive at hB hC hInter
  unfold Nonneg at hUnion
  simp only [not_lt] at hB hC
  have counts (S : Finset Ω) :
      #(S ∩ (B ∪ C)) + #(S ∩ (B ∩ C)) = #(S ∩ B) + #(S ∩ C) := by
    rw [inter_union_distrib_left, inter_inter_distrib_left S B C]
    exact card_union_add_card_inter (S ∩ B) (S ∩ C)
  have h₁ := congrArg (#(D ∩ A) * ·) (counts D)
  have h₂ := congrArg (· * #D) (counts (D ∩ A))
  simp only [Nat.mul_add] at h₁
  simp only [Nat.add_mul, inter_assoc] at h₂
  omega

/-- Strict association with a finite conjunction implies strict association with one
of its events when the union of any partial conjunction with a remaining event is
nonnegatively associated with `A`. -/
theorem exists_positive_of_positive_inf [Fintype Ω] {ι : Type*} [DecidableEq ι]
    {D A : Finset Ω} (E : ι → Finset Ω) {s : Finset ι}
    (hs : Positive D A (s.inf E))
    (h : ∀ t ⊆ s, ∀ j ∈ s, j ∉ t → Nonneg D A (t.inf E ∪ E j)) :
    ∃ i ∈ s, Positive D A (E i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [Positive] at hs
  | @insert j t hj ih =>
    rw [inf_insert] at hs
    change Positive D A (E j ∩ t.inf E) at hs
    rw [inter_comm] at hs
    have ht : t ⊆ insert j t := subset_insert _ _
    rcases positive_or_of_positive_inter hs (h t ht j (mem_insert_self ..) hj) with hp | hp
    · obtain ⟨i, hi, hAi⟩ := ih hp fun u hu l hl => h u (hu.trans ht) l (ht hl)
      exact ⟨i, ht hi, hAi⟩
    · exact ⟨j, mem_insert_self .., hp⟩

end Maths.CountingAssociation
