/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.BoundaryClosure
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# Information in simultaneous Boolean port requests

On a boundary with `n` input propositions and one output proposition, a closure can
record an independent bit for every input set of a given cardinality. Smaller requests
reveal none of the bits. The middle layer therefore gives an exponential lower bound
on the length of fixed-width summaries.

## Main definitions

* `Maths.BoundaryInformation.layerClosure` tests a family of equal-size input sets.

## Main results

* `Maths.BoundaryInformation.layerClosure_request` recovers one bit.
* `Maths.BoundaryInformation.layerClosure_of_card_lt` makes all smaller requests agree.
* `Maths.BoundaryInformation.choose_le_of_encoding` bounds the width of any encoding
  preserving responses to constant floors.
-/

@[expose] public section

namespace Maths.BoundaryInformation

/-- The subsets of size `k` of the `n` inputs. -/
abbrev Layer (n k : ℕ) := ↥((Finset.univ : Finset (Fin n)).powersetCard k)

variable {n k : ℕ}

/-- A request asserts exactly the given inputs and leaves the output false. -/
def request (s : Finset (Fin n)) : Option (Fin n) → Prop
  | none => False
  | some i => i ∈ s

/-- The output holds if it is requested or if all inputs of an enabled set hold. -/
def layerClosure (bits : Layer n k → Bool) : ClosureOperator (Option (Fin n) → Prop) :=
  ClosureOperator.mk₂
    (fun x p => match p with
      | none => x none ∨ ∃ s, bits s = true ∧ ∀ i ∈ s.val, x (some i)
      | some i => x (some i))
    (by
      rintro x (_ | i)
      · exact Or.inl
      · exact le_rfl)
    (by
      rintro x y h (_ | i)
      · rintro (ho | ⟨s, hs, hi⟩)
        · exact h none ho
        · exact Or.inr ⟨s, hs, fun j hj => h (some j) (hi j hj)⟩
      · exact h (some i))

/-- Enabling exactly one layer member as input reads its bit at the output. -/
theorem layerClosure_request (bits : Layer n k → Bool) (s : Layer n k) :
    layerClosure bits (request s.val) none ↔ bits s = true := by
  change False ∨ (∃ t, bits t = true ∧ ∀ i ∈ t.val, i ∈ s.val) ↔ _
  rw [false_or]
  refine ⟨?_, fun h => ⟨s, h, fun _ hi => hi⟩⟩
  rintro ⟨t, ht, hts⟩
  have he : t = s := Subtype.ext (Finset.eq_of_subset_of_card_le (fun _ => hts _)
    (by rw [(Finset.mem_powersetCard.mp s.property).2,
      (Finset.mem_powersetCard.mp t.property).2]))
  exact he ▸ ht

/-- Below the chosen cardinality the response is unchanged for every bit assignment. -/
theorem layerClosure_of_card_lt (bits : Layer n k → Bool) (s : Finset (Fin n))
    (hs : s.card < k) : layerClosure bits (request s) = request s := by
  refine le_antisymm ?_ ((layerClosure bits).le_closure _)
  rintro (_ | i)
  · rintro (ho | ⟨t, _, ht⟩)
    · exact ho
    have h : t.val ⊆ s := fun _ => ht _
    exact hs.not_ge ((Finset.mem_powersetCard.mp t.property).2 ▸ Finset.card_le_card h)
  · exact le_rfl

/-- An encoding of the layer closures that preserves even just the responses to
constant requests requires at least one bit per layer member. -/
theorem choose_le_of_encoding {b : ℕ} (encode : (Layer n k → Bool) → Fin b → Bool)
    (h : ∀ ⦃a c⦄, encode a = encode c → ∀ x, layerClosure a x = layerClosure c x) :
    n.choose k ≤ b := by
  have hi : Function.Injective encode := by
    intro a c he
    funext s
    apply Bool.eq_iff_iff.mpr
    rw [← layerClosure_request a s, ← layerClosure_request c s, h he]
  have hcard : 2 ^ n.choose k ≤ (2 : ℕ) ^ b := by
    simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Layer,
      Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ] using
      Fintype.card_le_of_injective encode hi
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcard

end Maths.BoundaryInformation
