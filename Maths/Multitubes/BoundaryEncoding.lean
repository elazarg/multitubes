/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Graph.BoundaryCost
public import Maths.Multitubes.ElementsGraph

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# Fixed-width encodings of weighted boundary queries

Two stores have `d` input records and `d + 1` output records. Each ordinary input-output pair
has its own conversion slot, which sends all other inputs to a dummy output. The cheapest
walk from a given input to an ordinary output reads the cost of exactly one slot. Thus
independent slot costs in `Fin (W + 1)` give `(W + 1) ^ (d * d)` distinguishable boundaries.

## Main definitions

* `Maths.BoundaryEncoding.slotTransport`: the total conversions of the two stores.
* `Maths.BoundaryEncoding.slotCost`: the lift of the slot costs to the graph of elements.

## Main results

* `Maths.BoundaryEncoding.boundaryBudgetReach_slotTransport_iff`: a budget query reads one slot.
* `Maths.BoundaryEncoding.card_slotCosts_le_pow_of_encoding`: a fixed-width encoding must
  distinguish all assignments of slot costs.
-/

@[expose] public section

namespace Maths.BoundaryEncoding

open EdgeGraph

/-- The common graph with one edge slot per input-output pair. -/
abbrev slotGraph (d : ℕ) : EdgeGraph Bool (Fin d × Fin d) where
  source _ := false
  target _ := true

/-- The input store has `d` records, and the output store has one additional dummy record. -/
abbrev SlotFiber (d : ℕ) : Bool → Type
  | false => Fin d
  | true => Option (Fin d)

/-- Slot `(i, j)` sends input `i` to output `j` and every other input to the dummy. -/
def slotTransport (d : ℕ) : Transport (slotGraph d) (SlotFiber d) where
  edgeMap e x := if x = e.1 then some e.2 else none

/-- Each conversion has the same cost on every input record. -/
def slotCost {d W : ℕ} (C : Fin d → Fin d → Fin (W + 1))
    (edge : Σ _ : Fin d × Fin d, Fin d) : ℕ :=
  (C edge.1.1 edge.1.2).val

private theorem walkSum_eq_zero_of_input {d W : ℕ} (C : Fin d → Fin d → Fin (W + 1))
    {start finish : Σ v, SlotFiber d v} (p : (slotTransport d).elementsGraph.Walk start finish)
    (h : finish.1 = false) : walkSum (slotCost C) p = 0 ∧ start = finish := by
  cases p with
  | nil => exact ⟨rfl, rfl⟩
  | concat edge _ => exact Bool.noConfusion h

private theorem walkSum_eq_slotCost {d W : ℕ} (C : Fin d → Fin d → Fin (W + 1))
    {i j : Fin d} {start finish : Σ v, SlotFiber d v}
    (p : (slotTransport d).elementsGraph.Walk start finish)
    (hs : start = ⟨false, i⟩) (hf : finish = ⟨true, some j⟩) :
    walkSum (slotCost C) p = (C i j).val := by
  cases p with
  | nil => exact Bool.noConfusion (congrArg Sigma.fst (hs.symm.trans hf))
  | concat edge before =>
    obtain ⟨⟨i', j'⟩, x⟩ := edge
    obtain ⟨hz, hstart⟩ := walkSum_eq_zero_of_input C before rfl
    have hxi : i = x := eq_of_heq (Sigma.mk.inj (hs.symm.trans hstart)).2
    have hj : (if x = i' then some j' else none) = some j := eq_of_heq (Sigma.mk.inj hf).2
    split at hj
    · rename_i hx
      rw [walkSum_concat, hz, zero_add]
      simp only [slotCost, ← hxi, ← hx, Option.some.inj hj]
    · cases hj

/-- The budget query from `i` to ordinary output `j` holds exactly when it pays for slot `(i, j)`.
-/
theorem boundaryBudgetReach_slotTransport_iff {d W : ℕ} (C : Fin d → Fin d → Fin (W + 1))
    (i j : Fin d) (k : ℕ) :
    (slotTransport d).elementsGraph.BoundaryBudgetReach (slotCost C) id
      ⟨false, i⟩ ⟨true, some j⟩ k ↔ (C i j).val ≤ k := by
  constructor
  · rintro ⟨p, hp⟩
    rwa [walkSum_eq_slotCost C p rfl rfl] at hp
  · intro h
    let edge : Σ _ : Fin d × Fin d, Fin d := ⟨(i, j), i⟩
    have ht : (slotTransport d).elementsGraph.target edge = ⟨true, some j⟩ := by
      simp [edge, slotTransport]
    refine ⟨(Walk.singleton (G := (slotTransport d).elementsGraph) edge).castFinish ht, ?_⟩
    simpa only [walkSum_castFinish, walkSum_singleton, slotCost, edge] using h

/-- An encoding into `b` bits that preserves all budget queries needs at least
`(W + 1) ^ (d * d)` distinct bit strings. -/
theorem card_slotCosts_le_pow_of_encoding {d W b : ℕ}
    (encode : (Fin d → Fin d → Fin (W + 1)) → (Fin b → Bool))
    (h : ∀ ⦃C D⦄, encode C = encode D →
      (slotTransport d).elementsGraph.BoundaryBudgetReach (slotCost C) id =
        (slotTransport d).elementsGraph.BoundaryBudgetReach (slotCost D) id) :
    (W + 1) ^ (d * d) ≤ 2 ^ b := by
  have hinj : Function.Injective encode := by
    intro C D hCD
    funext i j
    apply Fin.ext
    have hquery (k : ℕ) : (C i j).val ≤ k ↔ (D i j).val ≤ k := by
      rw [← boundaryBudgetReach_slotTransport_iff C i j k, ←
        boundaryBudgetReach_slotTransport_iff D i j k, h hCD]
    exact le_antisymm ((hquery _).2 le_rfl) ((hquery _).1 le_rfl)
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ← pow_mul] using
    Fintype.card_le_of_injective encode hinj

end Maths.BoundaryEncoding
