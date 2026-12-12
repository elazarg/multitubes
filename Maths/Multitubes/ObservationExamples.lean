/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Graph.CyclePacking
public import Maths.Multitubes.FiniteBellman
public import Maths.Multitubes.ObservationBounds
public import Mathlib.Data.Fintype.Prod

/-!
# Sharpness of the bound on infeasible coordinate observations

A Boolean network has `k` input vertices with identity loops and one output taking their
maximum. Requiring every input to be false and the output to be true gives a minimal infeasible
system of `k + 1` bounds. The input loops are the only simple cycles.

## Main definitions

* `Maths.ObservationBounds.maximumGraph` and `Maths.ObservationBounds.maximumTransport`: the
  graph and Boolean transport computing the maximum of `k` inputs.
* `Maths.ObservationBounds.maximumLower` and `Maths.ObservationBounds.maximumUpper`: the
  lower bound on the output and the upper bounds on the inputs.

## Main results

* `Maths.ObservationBounds.maximumGraph_cycle_packing_le`: at most `k` vertex-disjoint simple
  cycles fit in the graph.
* `Maths.ObservationBounds.maximumBounds_sharp`: the `k + 1` bounds are infeasible and every
  single deletion is feasible.
-/

@[expose] public section

namespace Maths.ObservationBounds

/-- The graph has one loop (`false`) and one edge to the output (`true`) from each input. -/
def maximumGraph (k : ℕ) : EdgeGraph (Option (Fin k)) (Fin k × Bool) where
  source e := some e.1
  target e := if e.2 then none else some e.1

/-- Every edge carries the identity map on the Boolean chain. -/
def maximumTransport (k : ℕ) : Transport (maximumGraph k) (fun _ => Bool) :=
  ⟨fun _ => id⟩

/-- The edge maps on the maximum graph are monotone. -/
theorem maximumTransport_isMonotone (k : ℕ) : (maximumTransport k).IsMonotone :=
  fun _ => monotone_id

private theorem maximumGraph_target_eq_some {k : ℕ} {e : Fin k × Bool} {i : Fin k}
    (he : (maximumGraph k).target e = some i) : e = (i, false) := by
  rcases e with ⟨j, _ | _⟩
  · simpa [maximumGraph] using he
  · simp [maximumGraph] at he

private theorem maximumGraph_length_eq_zero_of_start_none {k : ℕ} {a b : Option (Fin k)}
    (w : (maximumGraph k).Walk a b) (ha : a = none) : w.length = 0 := by
  induction w with
  | nil => rfl
  | concat e w ih =>
    have h : (none : Option (Fin k)) = some e.1 := ha.symm.trans (w.eq_of_length_eq_zero ih)
    cases h

/-- Every simple cycle on the maximum graph is a single loop at an input vertex. -/
theorem simpleCycle_maximumGraph {k : ℕ} {b : Option (Fin k)}
    (c : (maximumGraph k).Walk b b) (hc : c.IsSimpleCycle) :
    ∃ i : Fin k, b = some i ∧ c.edges = [(i, false)] := by
  cases b with
  | none => exact (Nat.ne_of_gt hc.1 (maximumGraph_length_eq_zero_of_start_none c rfl)).elim
  | some i =>
    obtain ⟨e, before, htarget, hlast⟩ := c.exists_last_edge hc.1
    obtain rfl := maximumGraph_target_eq_some htarget
    let initial : (maximumGraph k).Walk (some i) (some i) := before
    let loop : (maximumGraph k).Walk (some i) (some i) := .concat (i, false) .nil
    have hloop : loop.edges = [(i, false)] := rfl
    have hlen : loop.length = 1 := rfl
    have hlast' : c.edges = initial.edges ++ [(i, false)] := hlast
    have hbefore : initial.length = 0 := by
      by_contra hpos
      refine hc.2 (some i) initial loop .nil ?_ (hlen ▸ Nat.zero_lt_one) ?_
      · simpa only [hloop, EdgeGraph.Walk.edges_nil, List.append_nil] using hlast'
      · simpa only [EdgeGraph.Walk.length_nil, Nat.add_zero] using Nat.pos_of_ne_zero hpos
    exact ⟨i, rfl, by rw [hlast', initial.eq_nil_of_length_eq_zero hbefore]; rfl⟩

/-- A family of vertex-disjoint simple cycles on the maximum graph has at most `k` members. -/
theorem maximumGraph_cycle_packing_le (k : ℕ) : (maximumGraph k).CyclePackingBound k := by
  intro n base c hc hdisjoint
  choose input _ hloop using fun i => simpleCycle_maximumGraph (c i) (hc i)
  have hinj : Function.Injective input := by
    intro i j hij
    exact hdisjoint i j (input i, false) (by simp [hloop i]) (input j, false)
      (by simp [hloop j]) (congrArg some hij)
  simpa using Fintype.card_le_of_injective input hinj

/-- A fixed point of the zero-floor Bellman operator has true output precisely when some input
is true. The input values can be chosen freely. -/
theorem mem_fixedPoints_maximumTransport_iff {k : ℕ} {x : Option (Fin k) → Bool} :
    x ∈ Function.fixedPoints ((maximumTransport k).finiteBellman (fun _ => false)) ↔
      (x none = true ↔ ∃ i, x (some i) = true) := by
  constructor
  · intro hx
    have hfix := Function.mem_fixedPoints_iff.mp hx
    constructor
    · intro hout
      rcases Transport.finiteBellman_apply_eq_or (T := maximumTransport k) (fun _ => false)
          x none with h | ⟨e, he, h⟩
      · rw [hfix, hout] at h
        cases h
      · refine ⟨e.1, ?_⟩
        rw [hfix, hout, fiberCast_const] at h
        exact h.symm
    · rintro ⟨i, hi⟩
      have h := (Transport.finiteBellman_le_iff.mp hfix.le).2 (i, true)
      change x (some i) ≤ x none at h
      exact Bool.eq_true_of_true_le (hi ▸ h)
  · intro hx
    apply Function.mem_fixedPoints_iff.mpr
    apply le_antisymm
    · apply Transport.finiteBellman_le_iff.mpr
      refine ⟨fun _ => Bool.false_le _, ?_⟩
      rintro ⟨i, _ | _⟩
      · exact le_rfl
      · change x (some i) ≤ x none
        cases hi : x (some i) with
        | false => exact Bool.false_le _
        | true => rw [hx.mpr ⟨i, hi⟩]
    · have he := (Transport.finiteBellman_le_iff (T := maximumTransport k)
        (lower := fun _ => false) (x := x)).mp le_rfl
      intro v
      cases v with
      | some i => exact he.2 (i, false)
      | none =>
        cases hv : x none with
        | false => exact Bool.false_le _
        | true =>
          obtain ⟨i, hi⟩ := hx.mp hv
          have h := he.2 (i, true)
          change x (some i) ≤ (maximumTransport k).finiteBellman (fun _ => false) x none at h
          exact hi ▸ h

/-- The sole lower bound requires true output. -/
def maximumLower (k : ℕ) : Finset (Σ _ : Option (Fin k), Bool) := {⟨none, true⟩}

/-- The upper bound on input `i` requires it to be false. -/
def maximumInputBound {k : ℕ} (i : Fin k) : Σ _ : Option (Fin k), Bool := ⟨some i, false⟩

/-- Each upper bound requires one input to be false. -/
def maximumUpper (k : ℕ) : Finset (Σ _ : Option (Fin k), Bool) :=
  Finset.univ.map ⟨maximumInputBound, fun _ _ h => Option.some.inj (congrArg Sigma.fst h)⟩

private theorem maximumInputBound_mem_maximumUpper {k : ℕ} (i : Fin k) :
    maximumInputBound i ∈ maximumUpper k :=
  Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩

/-- The Boolean maximum example has `k + 1` bounds. They are jointly infeasible for fixed points
of the zero-floor Bellman operator, and deleting any single bound makes them feasible. -/
theorem maximumBounds_sharp (k : ℕ) :
    let S := Function.fixedPoints ((maximumTransport k).finiteBellman (fun _ => false))
    (maximumLower k).card + (maximumUpper k).card = k + 1 ∧
    ¬ Feasible S (maximumLower k) (maximumUpper k) ∧
    Feasible S ∅ (maximumUpper k) ∧
    ∀ a ∈ maximumUpper k, Feasible S (maximumLower k) ((maximumUpper k).erase a) := by
  refine ⟨by simp [maximumLower, maximumUpper, Nat.add_comm], ?_, ?_, ?_⟩
  · rintro ⟨x, hx, hL, hU⟩
    have hout : x none = true := Bool.eq_true_of_true_le (hL _ (Finset.mem_singleton_self _))
    obtain ⟨i, hi⟩ := (mem_fixedPoints_maximumTransport_iff.mp hx).mp hout
    have hfalse := Bool.eq_false_of_le_false (hU _ (maximumInputBound_mem_maximumUpper i))
    exact Bool.false_ne_true (hfalse.symm.trans hi)
  · exact ⟨fun _ => false, mem_fixedPoints_maximumTransport_iff.mpr (by simp), by simp,
      fun _ _ => Bool.false_le _⟩
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
    let x : Option (Fin k) → Bool := fun v => decide (v = none ∨ v = some i)
    refine ⟨x, mem_fixedPoints_maximumTransport_iff.mpr ?_, ?_, ?_⟩
    · simp [x]
    · intro d hd
      obtain rfl := Finset.mem_singleton.mp hd
      simp [x]
    · intro d hd
      obtain ⟨hdne, hdmem⟩ := Finset.mem_erase.mp hd
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hdmem
      have hji : j ≠ i := fun h => hdne (congrArg maximumInputBound h)
      change x (some j) ≤ false
      simp [x, hji]

end Maths.ObservationBounds
