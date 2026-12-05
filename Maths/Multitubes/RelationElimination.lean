/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Mathlib.Order.UpperLower.Basic
public import Mathlib.Basic.Finite.Defs
import Mathlib.Order.Preorder.Finite

/-!
# Eliminating a vertex of a chain-valued relation network

At a vertex with its neighbours fixed, incoming constraints give upper sets and outgoing
constraints give lower sets. The admissible domain at the vertex may be an arbitrary set.

## Main results

* `Maths.RelationTransport.exists_mem_all_iff_forall_exists_mem_pair`: one value meets all
  incident constraints exactly when each incoming and outgoing pair admits a witness.
-/

@[expose] public section

namespace Maths.RelationTransport

private theorem exists_subset_all {α ι : Type*} [Finite ι] [Nonempty ι] (s : ι → Set α)
    (h : ∀ i j, s i ⊆ s j ∨ s j ⊆ s i) : ∃ i, ∀ j, s i ⊆ s j := by
  obtain ⟨i, _, hi⟩ :=
    Set.Finite.exists_minimalFor s Set.univ Set.finite_univ Set.univ_nonempty
  exact ⟨i, fun j => (h i j).elim id (hi (Set.mem_univ j))⟩

/-- Finite upper and lower constraints on a chain have a common witness in an arbitrary
domain if every pair has a witness there. A vacuous side can be represented by the universe. -/
theorem exists_mem_all_iff_forall_exists_mem_pair {α ι κ : Type*} [LinearOrder α]
    [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ] (domain : Set α)
    (incoming : ι → Set α) (outgoing : κ → Set α)
    (hin : ∀ i, IsUpperSet (incoming i)) (hout : ∀ j, IsLowerSet (outgoing j)) :
    (∃ t ∈ domain, (∀ i, t ∈ incoming i) ∧ ∀ j, t ∈ outgoing j) ↔
      ∀ i j, ∃ t ∈ domain, t ∈ incoming i ∧ t ∈ outgoing j := by
  constructor
  · rintro ⟨t, hd, h₁, h₂⟩ i j
    exact ⟨t, hd, h₁ i, h₂ j⟩
  intro h
  obtain ⟨i, hi⟩ := exists_subset_all incoming fun a b => (hin a).total (hin b)
  obtain ⟨j, hj⟩ := exists_subset_all outgoing fun a b => (hout a).total (hout b)
  obtain ⟨t, hd, h₁, h₂⟩ := h i j
  exact ⟨t, hd, fun a => hi a h₁, fun b => hj b h₂⟩

end Maths.RelationTransport
