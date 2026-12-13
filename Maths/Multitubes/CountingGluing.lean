/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Maths.Multitubes.BoundaryMultiplicity
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Gluing deficit histograms

Two independent pieces at a fixed visible tuple have a product of candidate state sets.
Joining their supplies intersects their deficit sets, so the deficit histogram of the
product counts each pair of compatible deficit sets by the product of its counts.

## Main results

* `Maths.PortMultiplicity.histogram_product_sup` computes the deficit histogram of a
  product of candidate state sets with joined supplies.
-/

@[expose] public section

namespace Maths.PortMultiplicity

open Finset

variable {P X Y : Type*} [Fintype P] [DecidableEq P] {B : P → Type*}
  [∀ p, LinearOrder (B p)]

/-- The deficit histogram of independent candidates with joined supplies sums the
products of the counts for pairs of deficit sets having the specified intersection. -/
theorem histogram_product_sup (z : ∀ p, B p) (s : Finset X) (t : Finset Y)
    (L : X → ∀ p, B p) (R : Y → ∀ p, B p) (d : Finset P) :
    histogram z (s ×ˢ t) (fun q => L q.1 ⊔ R q.2) d =
      ∑ a : Finset P, ∑ b : Finset P,
        if a ∩ b = d then histogram z s L a * histogram z t R b else 0 := by
  have hdef (l r : ∀ p, B p) : deficits z (l ⊔ r) = deficits z l ∩ deficits z r := by
    ext p
    simp [deficits, Pi.sup_apply]
  unfold histogram
  rw [card_eq_sum_card_fiberwise
    (f := fun q : X × Y => (deficits z (L q.1), deficits z (R q.2)))
    (t := (univ : Finset (Finset P)) ×ˢ univ)
    (fun _ _ => mem_product.mpr ⟨mem_univ _, mem_univ _⟩), sum_product]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases h : a ∩ b = d
  · rw [ite_eq_left h, ← card_product]
    congr 1
    ext q
    simp only [mem_filter, mem_product, Prod.mk.injEq, sup_le_iff, hdef]
    constructor
    · rintro ⟨⟨⟨hs, ht⟩, ⟨hL, hR⟩, _⟩, ha, hb⟩
      exact ⟨⟨hs, hL, ha⟩, ht, hR, hb⟩
    · rintro ⟨⟨hs, hL, ha⟩, ht, hR, hb⟩
      exact ⟨⟨⟨hs, ht⟩, ⟨hL, hR⟩, ha.symm ▸ hb.symm ▸ h⟩, ha, hb⟩
  · rw [ite_eq_right h, card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro q
    simp only [mem_filter, Prod.mk.injEq, hdef]
    rintro ⟨⟨_, _, hd⟩, ha, hb⟩
    exact h (ha ▸ hb ▸ hd)

end Maths.PortMultiplicity
