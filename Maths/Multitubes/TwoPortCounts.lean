/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.FixedPointDistributivity
public import Mathlib.Data.Fintype.Basic
import Mathlib.Combinatorics.SetFamily.FourFunctions

/-!
# Two-port counts and the Daykin inequality

An observation records whether a threshold is attained and whether the original supply
attains it. The three statuses in increasing order are off, deficient and supplied.
On the fixed points with identity loops at the ports, attainment is closed under meets
and failure of supply is closed under joins. For two distinct statuses this determines
the statuses of the meet and join. Daykin's inequality then compares the four cells.

## Main definitions

* `Maths.PortObservation` describes a threshold and its supply on a lattice.
* `Maths.PortObservation.cell` selects states of a given pair of statuses.
* `Maths.Transport.portObservation` reads a threshold at a vertex with an identity loop.

## Main results

* `Maths.PortObservation.card_mul_card_le` gives all order-two minors of a pair of
  observations on a finite distributive lattice.
-/

@[expose] public section

noncomputable section

namespace Maths

/-- A threshold observed on a lattice of states, with a separate supply test. -/
structure PortObservation (X : Type*) [Lattice X] where
  /-- The display reaches the threshold. -/
  active : X → Prop
  /-- The original supply reaches the threshold. -/
  supplied : X → Prop
  /-- A supplied threshold is active. -/
  le_active : ∀ x, supplied x → active x
  /-- A meet retains every common active threshold. -/
  active_inf : ∀ x y, active (x ⊓ y) ↔ active x ∧ active y
  /-- A join takes its supply from one of the two states. -/
  supplied_sup : ∀ x y, supplied (x ⊔ y) ↔ supplied x ∨ supplied y

namespace PortObservation

variable {X : Type*} [Lattice X] (p q : PortObservation X)

open Classical in
/-- Off, deficient and supplied are encoded by zero, one and two. -/
def status (x : X) : ℕ := if p.active x then if p.supplied x then 2 else 1 else 0

private theorem status_pair {x y : X} (h : p.status x < p.status y) :
    p.status (x ⊓ y) = p.status x ∧ p.status (x ⊔ y) = p.status y := by
  have hi : p.supplied (x ⊓ y) → p.supplied x := fun hs =>
    (sup_eq_right.mpr (inf_le_left (a := x) (b := y))) ▸
      (p.supplied_sup (x ⊓ y) x).mpr (Or.inl hs)
  have ha : p.active y → p.active (x ⊔ y) := fun hy =>
    ((p.active_inf (x ⊔ y) y).mp (by rwa [inf_eq_right.mpr le_sup_right])).1
  have hy : p.active y := by
    by_contra h'
    simp [status, h'] at h
  have hx : ¬p.supplied x := by
    intro hs
    simp [status, hs, p.le_active x hs, hy] at h
    split at h <;> omega
  have hm : p.active (x ⊓ y) ↔ p.active x := by simp [p.active_inf, hy]
  have hj : p.supplied (x ⊔ y) ↔ p.supplied y := by simp [p.supplied_sup, hx]
  constructor
  · by_cases hax : p.active x
    · simp [status, hm.mpr hax, mt hi hx, hax, hx]
    · simp [status, mt hm.mp hax, hax]
  · by_cases hsy : p.supplied y
    · simp [status, ha hy, hy, hsy, hj.mpr hsy]
    · simp [status, ha hy, hy, hsy, mt hj.mp hsy]

variable [Fintype X]

/-- The joint fiber of two observations. -/
def cell (i j : ℕ) : Finset X :=
  Finset.univ.filter fun x => p.status x = i ∧ q.status x = j

end PortObservation

namespace PortObservation

variable {X : Type*} [DistribLattice X] [Fintype X] (p q : PortObservation X)

open Finset

/-- Every order-two minor of the joint status counts is nonnegative. -/
theorem card_mul_card_le {i j k l : ℕ} (hik : i < k) (hjl : j < l) :
    (p.cell q i l).card * (p.cell q k j).card ≤
      (p.cell q i j).card * (p.cell q k l).card := by
  classical
  have pair {x y : X} (hx : x ∈ p.cell q i l) (hy : y ∈ p.cell q k j) :
      x ⊓ y ∈ p.cell q i j ∧ x ⊔ y ∈ p.cell q k l := by
    simp only [cell, mem_filter, mem_univ, true_and] at hx hy ⊢
    obtain ⟨rfl, rfl⟩ := hx
    obtain ⟨rfl, rfl⟩ := hy
    have hp := p.status_pair hik
    have hq := q.status_pair hjl
    rw [inf_comm y, sup_comm y] at hq
    exact ⟨⟨hp.1, hq.1⟩, hp.2, hq.2⟩
  refine (le_card_infs_mul_card_sups _ _).trans
    (Nat.mul_le_mul (card_le_card ?_) (card_le_card ?_))
  · intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_infs.mp hz
    exact (pair hx hy).1
  · intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_sups.mp hz
    exact (pair hx hy).2

end PortObservation

namespace Transport

variable {V E : Type*} {G : EdgeGraph V E} {Fiber : V → Type*} {T : Transport G Fiber}
variable [∀ v, CompleteLinearOrder (Fiber v)] [Finite V] [Finite E]

/-- Observe a threshold on the fixed points of a network which retains that coordinate.
The signal can be the original Bellman coordinate before adding identity loops. -/
def portObservation (hmono : T.IsMonotone) (lower : ∀ v, Fiber v) (v : V) (t : Fiber v)
    (hretain : ∀ x, x v ≤ T.bellman lower x v) (signal : (∀ v, Fiber v) → Fiber v)
    (hle : ∀ x, signal x ≤ T.bellman lower x v)
    (hsup : ∀ x y, signal (x ⊔ y) = signal x ⊔ signal y) :
    letI := fixedPointsDistribLattice hmono lower
    PortObservation {x // T.bellman lower x = x} := by
  classical
  letI := fixedPointsDistribLattice hmono lower
  refine ⟨fun x => t ≤ x.val v, fun x => t ≤ signal x.val, ?_, ?_, ?_⟩
  · intro x hx
    exact hx.trans ((hle x.val).trans_eq (congrFun x.property v))
  · intro x y
    refine ⟨fun h => ⟨h.trans (inf_le_left (a := x) (b := y) v),
      h.trans (inf_le_right (a := x) (b := y) v)⟩, ?_⟩
    rintro ⟨hx, hy⟩
    let r := lower ⊔ Function.update ⊥ v t
    let z := T.leastLaxMajorant r
    have ht : t ≤ z v := le_leastLaxMajorant_sup_update_apply lower v t
    have hz : T.bellman lower z = z := by
      have h := bellman_leastLaxMajorant hmono r
      change r ⊔ T.incomingSup z = z at h
      refine le_antisymm ((sup_le_sup_right le_sup_left _).trans_eq h)
        (h.ge.trans (sup_le (sup_update_bot_le_iff.mpr
          ⟨le_sup_left, ht.trans (hretain z)⟩) le_sup_right))
    have hz' : (⟨z, hz⟩ : {x // T.bellman lower x = x}) ≤ x ⊓ y :=
      le_inf (leastLaxMajorant_sup_update_le x.property.le hx)
        (leastLaxMajorant_sup_update_le y.property.le hy)
    exact ht.trans (hz' v)
  · intro x y
    change t ≤ signal (x.val ⊔ y.val) ↔ _
    rw [hsup]
    exact le_max_iff

end Transport

end Maths
