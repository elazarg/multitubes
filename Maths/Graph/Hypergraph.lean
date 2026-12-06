/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Graph.EdgeGraph
public import Mathlib.Combinatorics.Hypergraph.Basic

/-!
# Hypergraph incidence and weak coloring

An incidence joins a hyperedge to one of its vertices. The incidence graph retains isolated
vertices and empty hyperedges. A weak coloring uses at least two colors on each hyperedge.

## Main definitions

* `Maths.Hypergraph.incidenceGraph` directs each incidence from its hyperedge to its vertex.
* `Maths.Hypergraph.IsWeakColoring` requires each hyperedge to be nonmonochromatic.

## Main results

* `Maths.Hypergraph.exists_nonmonochromatic_agreeOn` extends the restriction of any coloring
  to a proper subset of a set of at least two vertices.
* `Maths.Hypergraph.not_exists_nonmonochromatic_iff_forall` shows that constraints on proper
  subsets of those vertices cannot characterize nonmonochromatic colorings.
-/

@[expose] public section

namespace Maths.Hypergraph

variable {V C : Type*} (H : _root_.Hypergraph V)

/-- An incident vertex regarded as a vertex of the hypergraph. -/
def vertexOfIncidence (e : H.edgeSet) (v : (e : Set V)) : H.vertexSet :=
  ⟨v, H.mem_vertexSet_of_mem_edgeSet e.property v.property⟩

/-- The bipartite incidence graph with an edge from each hyperedge to each of its vertices. -/
def incidenceGraph : EdgeGraph (H.vertexSet ⊕ H.edgeSet) ((e : H.edgeSet) × (e : Set V)) where
  source i := .inr i.1
  target i := .inl (vertexOfIncidence H i.1 i.2)

/-- A coloring is nonmonochromatic if two vertices have distinct colors. -/
def Nonmonochromatic (color : V → C) : Prop := ∃ v w, color v ≠ color w

/-- A weak coloring assigns distinct colors to some two vertices of each hyperedge. -/
def IsWeakColoring (color : H.vertexSet → C) : Prop :=
  ∀ e, Nonmonochromatic (fun v => color (vertexOfIncidence H e v))

/-- Any coloring agrees on a proper subset with a nonmonochromatic coloring. -/
theorem exists_nonmonochromatic_agreeOn [Nontrivial V] [Nontrivial C] (s : Set V)
    (hs : s ≠ Set.univ) (color : V → C) :
    ∃ other, Nonmonochromatic other ∧ Set.EqOn other color s := by
  classical
  obtain ⟨v, hv⟩ := (Set.ne_univ_iff_exists_notMem s).mp hs
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨c, hc⟩ := exists_ne (color w)
  refine ⟨Function.update color v c, ⟨v, w, ?_⟩, ?_⟩
  · simpa [Function.update_of_ne hw] using hc
  · intro u hu
    have huv : u ≠ v := fun h => hv (h ▸ hu)
    exact Function.update_of_ne huv c color

/-- No conjunction of constraints on proper subsets characterizes nonmonochromatic colorings
on the original vertices, for any palette and vertex set of size at least two. -/
theorem not_exists_nonmonochromatic_iff_forall [Nontrivial V] [Nontrivial C] {ι : Type*}
    (scope : ι → Set V) (hscope : ∀ i, scope i ≠ Set.univ) :
    ¬ ∃ allowed : (i : ι) → (scope i → C) → Prop,
      ∀ color : V → C, Nonmonochromatic color ↔ ∀ i, allowed i (fun v => color v) := by
  rintro ⟨allowed, h⟩
  obtain ⟨c⟩ := ‹Nontrivial C›.to_nonempty
  have hconstant := (h (fun _ => c)).2 (by
    intro i
    obtain ⟨other, ho, hagree⟩ := exists_nonmonochromatic_agreeOn (scope i) (hscope i) (fun _ => c)
    have heq : (fun v : scope i => other v) = (fun _ => c) := funext fun v => hagree v.property
    exact heq ▸ (h other).1 ho i)
  obtain ⟨v, w, hne⟩ := hconstant
  exact hne rfl

end Maths.Hypergraph
