/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.HolonomyGeneration

/-!
# Simultaneous realization of prescribed tight closed walks

A prescribed base value determines one value at each occurrence of a vertex along its walk.
Taking the least lax majorant above all these values tests whether the closed walks can be
tight together in a solution of the original Bellman equation. Overlapping walks and repeated
visits are allowed.

## Main definitions

* `Maths.Transport.cycleValues`: the values transported to all vertex occurrences in the
  prescribed closed walks.

## Main results

* `Maths.Transport.exists_bellman_eq_tight_cycles_iff`: exact compatibility of a collection
  of nonempty closed walks with prescribed holonomy fixed points.
-/

@[expose] public section

namespace Maths.Transport

variable {V E ι : Type*} {G : EdgeGraph V E} {F : V → Type*} (T : Transport G F)
variable {base : ι → V} (cycle : ∀ i, G.Walk (base i) (base i)) (point : ∀ i, F (base i))

/-- All values prescribed at a vertex by carrying a base value along each prefix of its walk. -/
def cycleValues (v : V) : Set (F v) :=
  {q | ∃ (i : ι) (s : (cycle i).VertexSplit v), T.walkMap s.before (point i) = q}

variable {T cycle point}

private theorem agrees_cycleValues_iff (x : ∀ v, F v) :
    (∀ v, ∀ q ∈ T.cycleValues cycle point v, x v = q) ↔
      ∀ i, x (base i) = point i ∧ ∀ e ∈ (cycle i).edges, T.IsTightAt x e := by
  constructor
  · intro h i
    have atSplit {v : V} (s : (cycle i).VertexSplit v) :
        x v = T.walkMap s.before (point i) := h v _ ⟨i, s, rfl⟩
    constructor
    · simpa using atSplit (v := base i) ⟨.nil, cycle i, by simp⟩
    intro e he
    obtain ⟨w, r, hwr⟩ := (cycle i).exists_splitAtEdge e he
    have hsrc : x (G.source e) = T.walkMap w (point i) :=
      atSplit ⟨w, (EdgeGraph.Walk.singleton e).append r, by simpa using hwr⟩
    have htgt : x (G.target e) = T.walkMap (w.concat e) (point i) :=
      atSplit ⟨w.concat e, r, by simpa [List.append_assoc] using hwr⟩
    exact (congrArg (T.edgeMap e) hsrc).trans htgt.symm
  · rintro h v q ⟨i, s, rfl⟩
    rw [← (h i).1]
    exact (walkMap_eq_of_forall_isTightAt s.before fun e he =>
      (h i).2 e (s.edges_eq ▸ List.mem_append_left _ he)).symm

/-- A family of prescribed holonomy fixed points is realized on the specified nonempty
tight walks exactly when the least lax majorant of their prefix values and the lower data
respects each individual prefix value as an upper bound. -/
theorem exists_bellman_eq_tight_cycles_iff [∀ v, CompleteLattice (F v)] (hmono : T.IsMonotone)
    (lower : ∀ v, F v) (hpos : ∀ i, 0 < (cycle i).length)
    (hfixed : ∀ i, T.holonomy (cycle i) (point i) = point i) :
    (∃ x, T.bellman lower x = x ∧ ∀ i, x (base i) = point i ∧
      ∀ e ∈ (cycle i).edges, T.IsTightAt x e) ↔
      ∀ v, ∀ q ∈ T.cycleValues cycle point v,
        T.leastLaxMajorant (fun u => lower u ⊔ sSup (T.cycleValues cycle point u)) v ≤ q := by
  simp_rw [← agrees_cycleValues_iff]
  apply exists_bellman_eq_prescribed_iff hmono
  intro v q hq
  obtain ⟨i, s, hne, hval⟩ : ∃ (i : ι) (s : (cycle i).VertexSplit v),
      0 < s.before.length ∧ T.walkMap s.before (point i) = q := by
    obtain ⟨i, s, rfl⟩ := hq
    by_cases hn : 0 < s.before.length
    · exact ⟨i, s, hn, rfl⟩
    have hz := Nat.eq_zero_of_not_pos hn
    obtain rfl := s.before.eq_of_length_eq_zero hz
    refine ⟨i, ⟨cycle i, .nil, by simp⟩, hpos i, ?_⟩
    simpa only [holonomy, s.before.eq_nil_of_length_eq_zero hz, walkMap_nil] using hfixed i
  obtain ⟨e, w, he, hedges⟩ := s.before.exists_last_edge hne
  subst v
  have hbefore : s.before = w.concat e := EdgeGraph.Walk.ext hedges
  have hsrc : T.walkMap w (point i) ∈ T.cycleValues cycle point (G.source e) := by
    refine ⟨i, ⟨w, (EdgeGraph.Walk.singleton e).append s.after, ?_⟩, rfl⟩
    simp [s.edges_eq, hedges, List.append_assoc]
  rw [hbefore] at hval
  exact ⟨⟨e, rfl⟩, _, hsrc, hval.ge⟩

end Maths.Transport
