/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.Hypergraph.Derivation
public import Maths.Multitubes.BackwardRelaxation

/-!
# Backward constraints for directed hyperedges

Pulling back a target constraint gives a relation on the whole input tuple. Pullback through a
derivation composes these relations while using the same leaf value at every occurrence of a
vertex. If a hyperedge is a join of unary maps its upper bounds split into ordinary edge
constraints. Conversely an upper adjoint on a product forces such a decomposition.

## Main definitions

* `Maths.HypergraphTransport.backwardInputs` pulls a target set back to the input tuples.
* `Maths.HypergraphTransport.Derivation.pullback` pulls a target set back to leaf families.
* `Maths.HypergraphTransport.unaryExpansion` carries a unary map on each input incidence.

## Main results

* `Maths.HypergraphTransport.exists_between_iff_forall_pullback` tests a ceiling on the
  least solution by pulling it back through all finite derivations.
* `Maths.HypergraphTransport.isLaxSection_iff_unaryExpansion` splits join-separable constraints.
* `Maths.HypergraphTransport.edgeMap_eq_iSup_of_galoisConnection` proves that an upper adjoint
  forces the edge map to be the join of its restrictions to the coordinate axes.
* `Maths.HypergraphTransport.not_exists_greatest_add_ceiling` exhibits the loss of a greatest
  feasible input tuple for addition.
-/

@[expose] public section

namespace Maths.HypergraphTransport

variable {V E : Type*} {I : E → Type*} {F : V → Type*} (D : HypergraphTransport V E I F)

/-- All input tuples that send the output into the specified set. -/
def backwardInputs (e : E) (allowed : Set (F (D.target e))) :=
  D.edgeMap e ⁻¹' allowed

/-- The set of leaf families whose derivation value satisfies the target constraint. -/
def Derivation.pullback {D : HypergraphTransport V E I F} {v : V} (t : D.Derivation v)
    (allowed : Set (F v)) : Set ((w : V) → F w) :=
  (fun x => t.eval x) ⁻¹' allowed

/-- At a leaf the pullback tests just that vertex. -/
theorem mem_pullback_leaf (v : V) (allowed : Set (F v)) (x : ∀ w, F w) :
    x ∈ (Derivation.leaf (D := D) v).pullback allowed ↔ x v ∈ allowed := Iff.rfl

/-- At a node the children must jointly satisfy the backward input relation. -/
theorem mem_pullback_node (e : E) (children : (i : I e) → D.Derivation (D.source e i))
    (allowed : Set (F (D.target e))) (x : ∀ v, F v) :
    x ∈ (Derivation.node e children).pullback allowed ↔
      (fun i => (children i).eval x) ∈ D.backwardInputs e allowed := Iff.rfl

/-- The ordinary graph with one edge from each input position to the target. -/
def inputGraph : EdgeGraph V ((e : E) × I e) where
  source p := D.source p.1 p.2
  target p := D.target p.1

/-- Use an ordinary transport when each input position has its own unary contribution. -/
def unaryExpansion (f : (e : E) → (i : I e) → F (D.source e i) → F (D.target e)) :
    Transport D.inputGraph F where
  edgeMap p := f p.1 p.2

variable [∀ v, CompleteLattice (F v)]

/-- Feasibility above floors and below ceilings is equivalent to passing the ceiling test
on every derivation, including the leaves and the nullary hyperedges. -/
theorem exists_between_iff_forall_pullback [∀ e, Finite (I e)] (hs : D.PreservesCoordinateSup)
    (lower upper : ∀ v, F v) :
    (∃ x, lower ≤ x ∧ D.IsLaxSection x ∧ x ≤ upper) ↔
      ∀ v (t : D.Derivation v), lower ∈ t.pullback (Set.Iic (upper v)) := by
  constructor
  · rintro ⟨x, hl, hx, hu⟩ v t
    exact (t.eval_le hs.isMonotone hl hx).trans (hu v)
  · intro h
    obtain ⟨⟨hl, hx⟩, _⟩ := D.isLeast_treeClosure hs lower
    exact ⟨_, hl, hx, fun v => iSup_le (h v)⟩

variable (f : (e : E) → (i : I e) → F (D.source e i) → F (D.target e))

/-- Each output is the join of independent unary contributions. -/
def IsJoinOfUnary : Prop := ∀ e x, D.edgeMap e x = ⨆ i, f e i (x i)

/-- A join-separable hyperedge imposes exactly the constraints of its unary expansion. -/
theorem isLaxSection_iff_unaryExpansion (hs : D.IsJoinOfUnary f) (x : ∀ v, F v) :
    D.IsLaxSection x ↔ (D.unaryExpansion f).IsLaxSection x := by
  constructor
  · rintro hx ⟨e, i⟩
    exact (le_iSup (fun j => f e j (x (D.source e j))) i).trans ((hs e _).symm ▸ hx e)
  · intro hx e
    exact (hs e _).le.trans (iSup_le fun i => hx ⟨e, i⟩)

/-- Unary upper adjoints split the backward input relation into a box of independent bounds. -/
theorem backwardInputs_Iic_eq (hs : D.IsJoinOfUnary f)
    (g : (e : E) → (i : I e) → F (D.target e) → F (D.source e i))
    (hg : ∀ e i, GaloisConnection (f e i) (g e i)) (e : E) (b : F (D.target e)) :
    D.backwardInputs e (Set.Iic b) = Set.Iic (fun i => g e i b) := by
  ext x
  change D.edgeMap e x ≤ b ↔ ∀ i, x i ≤ g e i b
  rw [hs e x, iSup_le_iff]
  exact forall_congr' fun i => hg e i (x i) b

/-- Fixed points of ordinary backward relaxation on a join-separable expansion are precisely
the lax sections of the directed hypergraph. -/
theorem backwardRelax_eq_self_iff (hs : D.IsJoinOfUnary f)
    (g : (e : E) → (i : I e) → F (D.target e) → F (D.source e i))
    (hg : ∀ e i, GaloisConnection (f e i) (g e i)) (x : ∀ v, F v) :
    Transport.backwardRelax (G := D.inputGraph) (fun p => g p.1 p.2) x = x ↔ D.IsLaxSection x :=
  (Transport.backwardRelax_eq_self_iff (T := D.unaryExpansion f) (fun p => hg p.1 p.2)).trans
    (D.isLaxSection_iff_unaryExpansion f hs x).symm

open Classical in
/-- A product-valued upper adjoint forces a hyperedge to be a join of unary restrictions. -/
theorem edgeMap_eq_iSup_of_galoisConnection (e : E) {g}
    (hg : GaloisConnection (D.edgeMap e) g) (x : (i : I e) → F (D.source e i)) :
    D.edgeMap e x = ⨆ i, D.edgeMap e (Function.update (fun _ => ⊥) i (x i)) := by
  have h : (⨆ i, Function.update (fun j => (⊥ : F (D.source e j))) i (x i)) = x := by
    apply le_antisymm
    · refine iSup_le fun i j => ?_
      by_cases hj : j = i
      · subst j
        simp
      · simp [Function.update_of_ne hj]
    · intro i
      rw [iSup_apply]
      exact (Function.update_self i (x i) (fun j => (⊥ : F (D.source e j)))).ge.trans
        (le_iSup (fun j => Function.update (fun k => (⊥ : F (D.source e k))) j (x j) i) i)
  exact (congrArg (D.edgeMap e) h).symm.trans hg.l_iSup

/-- If doubling a ceiling exceeds it, the two feasible extreme inputs to addition have no
feasible common upper bound in the product order. -/
theorem not_exists_greatest_add_ceiling {A : Type*} [AddZeroClass A] [Preorder A]
    [AddLeftMono A] [AddRightMono A] (b : A) (hb : ¬ b + b ≤ b) :
    ¬ ∃ p, IsGreatest {q : A × A | q.1 + q.2 ≤ b} p := by
  rintro ⟨p, hp, h⟩
  have ha := (h (show (b, 0) ∈ _ from (add_zero b).le)).1
  have hc := (h (show (0, b) ∈ _ from (zero_add b).le)).2
  exact hb ((add_le_add ha hc).trans hp)

end Maths.HypergraphTransport
