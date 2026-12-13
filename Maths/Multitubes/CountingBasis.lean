/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Abel

/-!
# Generators for counts at one chain-valued port

At each display level a port can be supplied, and at each positive level it can be
deficient. The row for a floor counts the supplied state at the floor and the
deficient states above it. Adding a threshold self-loop at the next level yields
the next floor row plus the supplied state at the original floor.

## Main results

* `Maths.PortMultiplicity.floor_loop_mem_iff` characterizes containment of the floor
  and loop rows in an additive subgroup by containment of the supplied and deficient rows.
-/

@[expose] public section

namespace Maths.PortMultiplicity

/-- Floor and threshold-loop rows generate the same additive subgroup as the supplied and
deficient rows. The deficient row indexed by `i` belongs to display level `i.succ`. -/
theorem floor_loop_mem_iff {A : Type*} [AddCommGroup A] {n : ℕ}
    (K : AddSubgroup A) (S F : Fin (n + 1) → A) (D L : Fin n → A)
    (hLast : F (Fin.last n) = S (Fin.last n))
    (hFloor : ∀ i, F i.castSucc = S i.castSucc + D i + (F i.succ - S i.succ))
    (hLoop : ∀ i, L i = F i.succ + S i.castSucc) :
    ((∀ i, F i ∈ K) ∧ (∀ i, L i ∈ K)) ↔ ((∀ i, S i ∈ K) ∧ (∀ i, D i ∈ K)) := by
  constructor
  · rintro ⟨hF, hL⟩
    have hS : ∀ i, S i ∈ K := by
      intro i
      refine Fin.lastCases (hLast ▸ hF _) (fun j => ?_) i
      have h := K.sub_mem (hL j) (hF j.succ)
      rwa [hLoop, add_sub_cancel_left] at h
    refine ⟨hS, fun i => ?_⟩
    have h : F i.castSucc - (S i.castSucc + (F i.succ - S i.succ)) = D i := by
      rw [hFloor]
      abel
    rw [← h]
    exact K.sub_mem (hF _) (K.add_mem (hS _) (K.sub_mem (hF _) (hS _)))
  · rintro ⟨hS, hD⟩
    have hF : ∀ i, F i ∈ K := by
      intro i
      induction i using Fin.reverseInduction with
      | last => exact hLast.symm ▸ hS _
      | cast i ih =>
        rw [hFloor]
        exact K.add_mem (K.add_mem (hS _) (hD _)) (K.sub_mem ih (hS _))
    exact ⟨hF, fun i => hLoop i ▸ K.add_mem (hF i.succ) (hS i.castSucc)⟩

end Maths.PortMultiplicity
