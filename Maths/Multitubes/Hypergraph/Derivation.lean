/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.Hypergraph.Directed
public import Maths.Multitubes.Closure
import Mathlib.Data.Fintype.EquivFin

/-!
# Derivation trees for hypergraph transport

A leaf reads the lower data. A node applies one hyperedge to a derivation for each input.
For finite input types these trees are finite. If each edge map preserves nonempty suprema
separately in each coordinate, the supremum of the tree values is the least lax section
above the lower data. Nullary hyperedges need no children.

## Main definitions

* `Maths.HypergraphTransport.Derivation` is the type of derivations ending at a vertex.
* `Maths.HypergraphTransport.Derivation.eval` evaluates a tree from prescribed leaf values.
* `Maths.HypergraphTransport.PreservesCoordinateSup` is separate preservation of nonempty
  suprema, expressed by their upper bounds.

## Main results

* `Maths.HypergraphTransport.Derivation.eval_mem_of_forall_mem_edges` propagates an invariant
  through the hyperedges of a derivation.

* `Maths.HypergraphTransport.isLeast_treeClosure` gives the least solution as a supremum
  over derivation trees.
* `Maths.HypergraphTransport.treeClosure_eq_lfp` identifies that supremum with the Bellman
  least fixed point.
* `Maths.HypergraphTransport.treeClosure_ofTransport_eq_pathClosure` recovers the walk formula
  for ordinary transports.
-/

@[expose] public section

namespace Maths.HypergraphTransport

universe u v w z

variable {V : Type u} {E : Type v} {I : E → Type w} {F : V → Type z}
  (D : HypergraphTransport V E I F)

/-- A leaf or a hyperedge with one subderivation per input. -/
inductive Derivation : V → Type (max u v w) where
  /-- A leaf at a vertex. -/
  | leaf (v : V) : Derivation v
  /-- Apply an edge to a derivation for each input. -/
  | node (e : E) (children : (i : I e) → Derivation (D.source e i)) : Derivation (D.target e)

/-- Evaluate a derivation by composing hyperedge maps from the leaves to the root. -/
def Derivation.eval {D : HypergraphTransport V E I F} (lower : ∀ v, F v) {v : V} :
    D.Derivation v → F v
  | .leaf v => lower v
  | .node e children => D.edgeMap e (fun i => (children i).eval lower)

/-- The set of hyperedges occurring at nodes of a derivation. -/
def Derivation.edges {D : HypergraphTransport V E I F} {v : V} : D.Derivation v → Set E
  | .leaf _ => ∅
  | .node e children => insert e (⋃ i, (children i).edges)

/-- The vertices at the leaves of a derivation. A nullary node has no leaves. -/
def Derivation.leaves {D : HypergraphTransport V E I F} {v : V} : D.Derivation v → Set V
  | .leaf v => {v}
  | .node _ children => ⋃ i, (children i).leaves

/-- Leaf values and closure under the hyperedges of a tree suffice to propagate a fiberwise
invariant. The node test concerns tuples of evaluated children. -/
theorem Derivation.eval_mem_of_forall_mem_edges {D : HypergraphTransport V E I F}
    {lower : ∀ v, F v} {P : ∀ v, Set (F v)} {v : V} (t : D.Derivation v)
    (hl : ∀ u ∈ t.leaves, lower u ∈ P u)
    (hn : ∀ e ∈ t.edges, ∀ children : (i : I e) → D.Derivation (D.source e i),
      (∀ i, (children i).eval lower ∈ P (D.source e i)) →
      D.edgeMap e (fun i => (children i).eval lower) ∈ P (D.target e)) :
    t.eval lower ∈ P v := by
  induction t with
  | leaf v => exact hl v (Set.mem_singleton v)
  | node e children ih =>
    apply hn e (Set.mem_insert _ _) children
    intro i
    exact ih i (fun u hu => hl u (Set.mem_iUnion_of_mem i hu))
      fun f hf => hn f (Set.mem_insert_of_mem _ (Set.mem_iUnion_of_mem i hf))

/-- Every derivation is bounded by every lax section above its leaf values. -/
theorem Derivation.eval_le {D : HypergraphTransport V E I F}
    [∀ v, Preorder (F v)] (hm : D.IsMonotone)
    {lower x : ∀ v, F v} (hl : lower ≤ x) (hx : D.IsLaxSection x) {v : V}
    (t : D.Derivation v) : t.eval lower ≤ x v :=
  t.eval_mem_of_forall_mem_edges (P := fun v => Set.Iic (x v)) (fun v _ => hl v)
    fun e _ _ ih => (hm e ih).trans (hx e)

variable [∀ v, CompleteLattice (F v)]

/-- The supremum of the values of derivations ending at each vertex. -/
def treeClosure (lower : ∀ v, F v) (v : V) : F v :=
  ⨆ t : D.Derivation v, t.eval lower

open Classical in
/-- An upper bound holds with one input at a nonempty supremum exactly when it holds
for each alternative there, keeping the other inputs fixed. -/
def PreservesCoordinateSup : Prop :=
  ∀ (e : E) (x : (i : I e) → F (D.source e i)) (i : I e)
    (s : Set (F (D.source e i))), s.Nonempty → ∀ b,
      D.edgeMap e (Function.update x i (sSup s)) ≤ b ↔
        ∀ a ∈ s, D.edgeMap e (Function.update x i a) ≤ b

/-- A bound at coordinatewise suprema is equivalent to a uniform bound on the whole box. -/
theorem edgeMap_sSup_le_iff [∀ e, Finite (I e)] (hs : D.PreservesCoordinateSup) (e : E)
    (s : (i : I e) → Set (F (D.source e i))) (hn : ∀ i, (s i).Nonempty) (b : F (D.target e)) :
    D.edgeMap e (fun i => sSup (s i)) ≤ b ↔
      ∀ y, (∀ i, y i ∈ s i) → D.edgeMap e y ≤ b := by
  classical
  let := Fintype.ofFinite (I e)
  have expand (J : Finset (I e)) (x : (i : I e) → F (D.source e i))
      (hx : ∀ i ∈ J, x i = sSup (s i)) :
      D.edgeMap e x ≤ b ↔ ∀ y, (∀ i ∈ J, y i ∈ s i) →
        (∀ i ∉ J, y i = x i) → D.edgeMap e y ≤ b := by
    induction J using Finset.induction_on generalizing x with
    | empty =>
      constructor
      · intro h y _ he
        exact (funext fun i => he i (by simp)) ▸ h
      · exact fun h => h x (by simp) (by simp)
    | @insert i J hi ih =>
      have hsup : Function.update x i (sSup (s i)) = x := by
        rw [← hx i (by simp), Function.update_eq_self]
      conv_lhs => rw [← hsup]
      rw [hs e x i (s i) (hn i) b]
      have hrest (a : F (D.source e i)) (j : I e) (hj : j ∈ J) :
          Function.update x i a j = sSup (s j) := by
        have hji : j ≠ i := fun h => hi (h ▸ hj)
        rw [Function.update_of_ne hji, hx j (by simp [hj])]
      constructor
      · intro h y hy he
        apply (ih (Function.update x i (y i)) (hrest _)).mp (h _ (hy i (by simp))) y
        · exact fun j hj => hy j (by simp [hj])
        · intro j hj
          by_cases hji : j = i
          · subst j
            simp
          · rw [Function.update_of_ne hji, he j (by simp [hji, hj])]
      · intro h a ha
        apply (ih (Function.update x i a) (hrest a)).mpr
        intro y hy he
        apply h y
        · intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · rw [he j hi, Function.update_self]
            exact ha
          · exact hy j hj
        · intro j hj
          have hji : j ≠ i := fun h => hj (h ▸ Finset.mem_insert_self i J)
          have hj' : j ∉ J := fun h => hj (Finset.mem_insert_of_mem h)
          rw [he j hj', Function.update_of_ne hji]
  simpa using expand Finset.univ (fun i => sSup (s i)) (by simp)

/-- At finite arity, separate preservation of nonempty suprema implies joint monotonicity. -/
theorem PreservesCoordinateSup.isMonotone [∀ e, Finite (I e)] {D : HypergraphTransport V E I F}
    (hs : D.PreservesCoordinateSup) : D.IsMonotone := by
  intro e x y h
  let s (i : I e) := Set.Iic (y i)
  have hy : (fun i => sSup (s i)) = y := funext fun i =>
    le_antisymm (sSup_le fun _ ha => ha) (le_sSup (show y i ∈ s i from le_rfl))
  exact (edgeMap_sSup_le_iff D hs e s (fun _ => ⟨_, le_rfl⟩) (D.edgeMap e y)).mp (by rw [hy]) x h

/-- Finite derivations generate the least lax section above the lower data. -/
theorem isLeast_treeClosure [∀ e, Finite (I e)] (hs : D.PreservesCoordinateSup)
    (lower : ∀ v, F v) : IsLeast {x | lower ≤ x ∧ D.IsLaxSection x} (D.treeClosure lower) := by
  refine ⟨⟨fun v => le_iSup (fun t : D.Derivation v => t.eval lower) (.leaf v), fun e => ?_⟩,
    fun x hx v => iSup_le fun t => t.eval_le hs.isMonotone hx.1 hx.2⟩
  let s (i : I e) := Set.range (Derivation.eval (D := D) (v := D.source e i) lower)
  apply (edgeMap_sSup_le_iff D hs e s (fun i => ⟨_, .leaf _, rfl⟩) _).mpr
  intro y hy
  choose children hc using hy
  rw [← funext hc]
  exact le_iSup (fun t : D.Derivation (D.target e) => t.eval lower) (.node e children)

/-- The derivation formula equals the least Bellman fixed point. -/
theorem treeClosure_eq_lfp [∀ e, Finite (I e)] (hs : D.PreservesCoordinateSup)
    (lower : ∀ v, F v) :
    D.treeClosure lower = (D.bellmanOrderHom hs.isMonotone lower).lfp :=
  (D.isLeast_treeClosure hs lower).unique (D.isLeast_lfp hs.isMonotone lower)

/-- For single-input edges the trees and walks give the same supremum for any edge maps. -/
theorem treeClosure_ofTransport_eq_pathClosure {G : EdgeGraph V E} (T : Transport G F)
    (lower : ∀ v, F v) : (ofTransport T).treeClosure lower = T.pathClosure lower := by
  funext v
  apply le_antisymm
  · refine iSup_le fun t => ?_
    have hw : ∃ (u : V) (p : G.Walk u v), T.walkMap p (lower u) = t.eval lower := by
      induction t with
      | leaf u => exact ⟨u, .nil, rfl⟩
      | node e c ih =>
        obtain ⟨u, p, hp⟩ := ih ()
        exact ⟨u, p.concat e, congrArg (T.edgeMap e) hp⟩
    obtain ⟨u, p, hp⟩ := hw
    exact hp ▸ le_iSup_of_le u (le_iSup_of_le p le_rfl)
  · refine iSup_le fun u => iSup_le fun p => ?_
    have ht : ∃ t : (ofTransport T).Derivation v, t.eval lower = T.walkMap p (lower u) := by
      induction p with
      | nil => exact ⟨.leaf _, rfl⟩
      | concat e _ ih =>
        obtain ⟨t, ht⟩ := ih
        exact ⟨.node e (fun _ => t), congrArg (T.edgeMap e) ht⟩
    obtain ⟨t, ht⟩ := ht
    exact ht ▸ le_iSup (fun t : (ofTransport T).Derivation v => t.eval lower) t

end Maths.HypergraphTransport
