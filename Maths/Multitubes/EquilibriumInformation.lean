/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.BoundaryInformation
public import Maths.Multitubes.BoundaryEquilibria
public import Mathlib.Data.Fintype.Order

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# Information in projected Boolean fixed points

A Boolean transport with `n` ports has one hidden vertex for each `k`-element set of ports.
Each hidden vertex has an identity self-loop and contributes to the ports in its set when
its bit is enabled. Every port family extends to a lax section by setting the hidden values
to false, so the boundary closure is the identity. The projected Bellman fixed points
nevertheless distinguish an independent bit for every nonempty set in the layer.

## Main definitions

* `Maths.EquilibriumInformation.layerTransport` enables the contributions of selected sets.
* `Maths.EquilibriumInformation.projectedFixedPoints` restricts Bellman fixed points to the ports.

## Main results

* `Maths.EquilibriumInformation.boundaryClosure_layerTransport` gives the identity boundary closure.
* `Maths.EquilibriumInformation.portTuple_mem_projectedFixedPoints_iff` recovers one enabled bit.
* `Maths.EquilibriumInformation.choose_le_of_encoding` bounds the width of a summary that
  preserves projected fixed points.
-/

@[expose] public section

namespace Maths.EquilibriumInformation

open BoundaryInformation (Layer)

/-- A port or a hidden vertex indexed by a member of the layer. -/
abbrev Vertex (n k : ℕ) := Fin n ⊕ Layer n k

/-- A hidden self-loop or an edge slot from a hidden vertex to a port. -/
abbrev Edge (n k : ℕ) := Layer n k ⊕ (Layer n k × Fin n)

/-- The common graph of self-loops and hidden-to-port edge slots. -/
abbrev layerGraph (n k : ℕ) : EdgeGraph (Vertex n k) (Edge n k) where
  source := Sum.elim Sum.inr fun e => Sum.inr e.1
  target := Sum.elim Sum.inr fun e => Sum.inl e.2

variable {n k : ℕ}

/-- Self-loops are identities. An edge to a port contributes its source value exactly when
the source is enabled and its set contains the port. -/
def layerTransport (bits : Layer n k → Bool) : Transport (layerGraph n k) fun _ => Bool where
  edgeMap
    | .inl _, x => x
    | .inr (s, i), x => if bits s = true ∧ i ∈ s.val then x else false

/-- Every edge map of the layer transport is monotone. -/
theorem isMonotone_layerTransport (bits : Layer n k → Bool) : (layerTransport bits).IsMonotone := by
  rintro (s | ⟨s, i⟩)
  · exact monotone_id
  · change Monotone fun x : Bool => if bits s = true ∧ i ∈ s.val then x else false
    by_cases h : bits s = true ∧ i ∈ s.val
    · simp only [ite_eq_left h]
      exact fun _ _ hxy => hxy
    · simpa only [ite_eq_right h] using (monotone_const : Monotone (fun _ : Bool => false))

/-- Any port family extends to a lax section by setting all hidden values to false. -/
theorem exists_isLaxSection_layerTransport (bits : Layer n k → Bool) (z : Fin n → Bool) :
    ∃ x : Vertex n k → Bool, (layerTransport bits).IsLaxSection x ∧ ∀ i, x (.inl i) = z i := by
  refine ⟨Sum.elim z (fun _ => false), ?_, fun _ => rfl⟩
  rintro (s | ⟨s, i⟩)
  · exact le_rfl
  · change (if bits s = true ∧ i ∈ s.val then false else false) ≤ z i
    simp only [ite_self]
    exact bot_le

/-- The boundary closure with bottom lower data fixes every port family. -/
theorem boundaryClosure_layerTransport (bits : Layer n k → Bool) (z : Fin n → Bool) :
    (layerTransport bits).boundaryClosure (isMonotone_layerTransport bits) ⊥ Sum.inl z = z := by
  apply ClosureOperator.IsClosed.closure_eq
  apply (Transport.isClosed_boundaryClosure_iff (isMonotone_layerTransport bits) ⊥ Sum.inl z).2
  obtain ⟨x, hx, he⟩ := exists_isLaxSection_layerTransport bits z
  exact ⟨x, bot_le, hx, he⟩

private theorem bellman_hidden (bits : Layer n k → Bool) (x : Vertex n k → Bool) (s : Layer n k) :
    (layerTransport bits).bellman ⊥ x (.inr s) = x (.inr s) := by
  rw [Transport.bellman, bot_sup_eq]
  apply le_antisymm
  · apply iSup_le
    rintro ⟨(t | ⟨t, i⟩), ht⟩
    · have h : t = s := Sum.inr.inj ht
      subst t
      exact le_rfl
    · cases ht
  · exact Transport.edgeMap_le_incomingSup (T := layerTransport bits) x (.inl s)

private theorem bellman_port_true_iff (bits : Layer n k → Bool) (x : Vertex n k → Bool)
    (i : Fin n) : (layerTransport bits).bellman ⊥ x (.inl i) = true ↔
      ∃ s, bits s = true ∧ i ∈ s.val ∧ x (.inr s) = true := by
  rw [Transport.bellman, bot_sup_eq]
  constructor
  · intro ht
    by_contra hn
    have hfalse : (layerTransport bits).incomingSup x (.inl i) = false := by
      apply le_antisymm ?_ bot_le
      apply iSup_le
      rintro ⟨(s | ⟨s, j⟩), hj⟩
      · cases hj
      · have hji : j = i := Sum.inl.inj hj
        subst j
        change (if bits s = true ∧ i ∈ s.val then x (.inr s) else false) ≤ false
        by_cases h : bits s = true ∧ i ∈ s.val
        · have hx : x (.inr s) = false := by
            cases he : x (.inr s)
            · rfl
            · exact (hn ⟨s, h.1, h.2, he⟩).elim
          rw [ite_eq_left h, hx]
        · rw [ite_eq_right h]
    exact Bool.noConfusion (hfalse.symm.trans ht)
  · rintro ⟨s, hs, hi, hx⟩
    have h := Transport.edgeMap_le_incomingSup (T := layerTransport bits) x (.inr (s, i))
    change (if bits s = true ∧ i ∈ s.val then x (.inr s) else false) ≤ _ at h
    rw [ite_eq_left ⟨hs, hi⟩, hx] at h
    exact top_unique h

/-- The Boolean port tuple which is true exactly at members of the given set. -/
def portTuple (s : Finset (Fin n)) (i : Fin n) : Bool := decide (i ∈ s)

/-- Port tuples that occur at Bellman fixed points with bottom lower data. -/
noncomputable def projectedFixedPoints (bits : Layer n k → Bool) : Set (Fin n → Bool) :=
  (layerTransport bits).portEquilibria ⊥ Sum.inl

/-- For a nonempty layer member, its port tuple occurs at a fixed point exactly when
its bit is enabled. -/
theorem portTuple_mem_projectedFixedPoints_iff (hk : 0 < k) (bits : Layer n k → Bool)
    (s : Layer n k) : portTuple s.val ∈ projectedFixedPoints bits ↔ bits s = true := by
  constructor
  · rintro ⟨x, hx, hp⟩
    have hscard := (Finset.mem_powersetCard.mp s.property).2
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (hscard ▸ hk)
    have hi' : (layerTransport bits).bellman ⊥ x (.inl i) = true := by
      rw [hx, hp, portTuple, decide_eq_true_eq]
      exact hi
    obtain ⟨t, hbit, _, ht⟩ := (bellman_port_true_iff bits x i).1 hi'
    have hts : t.val ⊆ s.val := by
      intro j hj
      have hj' := (bellman_port_true_iff bits x j).2 ⟨t, hbit, hj, ht⟩
      rw [hx, hp, portTuple, decide_eq_true_eq] at hj'
      exact hj'
    have he : t = s := Subtype.ext (Finset.eq_of_subset_of_card_le hts
      (by rw [hscard, (Finset.mem_powersetCard.mp t.property).2]))
    exact he ▸ hbit
  · intro hs
    let x : Vertex n k → Bool := Sum.elim (portTuple s.val) fun t => decide (t = s)
    refine ⟨x, funext ?_, fun _ => rfl⟩
    rintro (i | t)
    · apply Bool.eq_iff_iff.2
      change (layerTransport bits).bellman ⊥ x (.inl i) = true ↔ decide (i ∈ s.val) = true
      rw [bellman_port_true_iff, decide_eq_true_eq]
      refine ⟨?_, fun hi => ⟨s, hs, hi, by simp [x]⟩⟩
      rintro ⟨t, _, hi, ht⟩
      have he : t = s := of_decide_eq_true ht
      exact he ▸ hi
    · exact bellman_hidden bits x t

/-- A fixed-width encoding preserving the projected fixed points needs at least one bit
per layer member, even though every member of the family has the same boundary closure. -/
theorem choose_le_of_encoding (hk : 0 < k) {b : ℕ}
    (encode : (Layer n k → Bool) → Fin b → Bool)
    (h : ∀ ⦃a c⦄, encode a = encode c → projectedFixedPoints a = projectedFixedPoints c) :
    n.choose k ≤ b := by
  have hi : Function.Injective encode := by
    intro a c he
    funext s
    apply Bool.eq_iff_iff.mpr
    rw [← portTuple_mem_projectedFixedPoints_iff hk a s,
      ← portTuple_mem_projectedFixedPoints_iff hk c s, h he]
  have hcard : 2 ^ n.choose k ≤ (2 : ℕ) ^ b := by
    simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Layer,
      Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ] using
      Fintype.card_le_of_injective encode hi
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcard

end Maths.EquilibriumInformation
