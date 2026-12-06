/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Graph.Hypergraph
public import Maths.Multitubes.Basic

/-!
# Hypergraph constraints as exact incidence sections

A hyperedge constraint prescribes a set of allowed tuples of values at its incident vertices.
Vertex fibers may vary, and hyperedges may have arbitrary cardinality. Giving each hyperedge
its allowed tuples as a fiber makes every incidence a coordinate projection. A satisfying
vertex family extends uniquely to a section, including at empty hyperedges.

## Main definitions

* `Maths.Hypergraph.Constraint` assigns a relation to each hyperedge.
* `Maths.Hypergraph.Constraint.IsSolution` tests the restrictions of a vertex family.
* `Maths.Hypergraph.Constraint.incidenceTransport` evaluates allowed tuples at incidences.
* `Maths.Hypergraph.weakColoringConstraint` requires a nonmonochromatic tuple on each hyperedge.

## Main results

* `Maths.Hypergraph.Constraint.solutionEquivSection` identifies satisfying vertex families
  with exact sections of the incidence transport.
* `Maths.Hypergraph.Constraint.exists_solution_iff` characterizes feasibility by agreement of
  chosen allowed tuples on overlaps and inhabitation of the fibers at isolated vertices.
* `Maths.Hypergraph.weakColoringEquivSection` specializes this equivalence to weak colorings.
-/

@[expose] public section

namespace Maths.Hypergraph

universe u v

variable {V : Type u} (H : _root_.Hypergraph V)

/-- A set of allowed tuples on each hyperedge, with a possibly different fiber at each vertex. -/
def Constraint (F : H.vertexSet → Type v) :=
  (e : H.edgeSet) → Set ((w : (e : Set V)) → F (vertexOfIncidence H e w))

namespace Constraint

variable {H} {F : H.vertexSet → Type v} (R : Constraint H F)

/-- A family satisfies every hyperedge constraint when each restricted tuple is allowed. -/
def IsSolution (x : ∀ v, F v) : Prop := ∀ e, (fun w => x (vertexOfIncidence H e w)) ∈ R e

/-- Vertex fibers and allowed hyperedge tuples as fibers of the incidence graph. -/
def incidenceFiber : H.vertexSet ⊕ H.edgeSet → Type (max u v)
  | .inl w => ULift.{u} (F w)
  | .inr e => R e

/-- The map along an incidence reads the corresponding coordinate of an allowed tuple. -/
def incidenceTransport : Transport (incidenceGraph H) R.incidenceFiber where
  edgeMap i tuple := ⟨tuple.val i.2⟩

/-- Restriction to vertices and extension by their hyperedge tuples are inverse equivalences. -/
def solutionEquivSection :
    {x : ∀ v, F v // R.IsSolution x} ≃
      {y : ∀ i, R.incidenceFiber i // R.incidenceTransport.IsSection y} where
  toFun x := ⟨fun
    | .inl w => ⟨x.val w⟩
    | .inr e => ⟨fun w => x.val (vertexOfIncidence H e w), x.property e⟩, fun _ => rfl⟩
  invFun y := ⟨fun w => (y.val (.inl w)).down, fun e => by
    have h : (y.val (.inr e)).val = fun w => (y.val (.inl (vertexOfIncidence H e w))).down :=
      funext fun w => congrArg ULift.down (y.property ⟨e, w⟩)
    exact h ▸ (y.val (.inr e)).property⟩
  left_inv _ := rfl
  right_inv y := by
    apply Subtype.ext
    funext i
    cases i with
    | inl w => rfl
    | inr e => exact Subtype.ext (funext fun w => congrArg ULift.down (y.property ⟨e, w⟩).symm)

/-- Two allowed tuples agree at every vertex shared by their hyperedges. -/
def AgreeOnOverlap {e f : H.edgeSet} (a : R e) (b : R f) : Prop :=
  ∀ (v : H.vertexSet) (he : v.val ∈ e.val) (hf : v.val ∈ f.val),
    a.val ⟨v, he⟩ = b.val ⟨v, hf⟩

/-- Consistent chosen tuples glue to a solution realizing every one of the choices. -/
theorem exists_solution_realizing (hisolated : ∀ v : H.vertexSet, H.IsIsolated v → Nonempty (F v))
    (t : (e : H.edgeSet) → R e) (hagree : ∀ e f, R.AgreeOnOverlap (t e) (t f)) :
    ∃ x, R.IsSolution x ∧ ∀ (e : H.edgeSet) (w : (e : Set V)),
      x (vertexOfIncidence H e w) = (t e).val w := by
  classical
  have hvalue (v : H.vertexSet) :
      ∃ a : F v, ∀ (e : H.edgeSet) (he : v.val ∈ e.val), a = (t e).val ⟨v, he⟩ := by
    by_cases h : ∃ e : H.edgeSet, v.val ∈ e.val
    · obtain ⟨e, he⟩ := h
      exact ⟨(t e).val ⟨v, he⟩, fun f hf => hagree e f v he hf⟩
    · obtain ⟨a⟩ := hisolated v (fun e he hv => h ⟨⟨e, he⟩, hv⟩)
      exact ⟨a, fun e he => (h ⟨e, he⟩).elim⟩
  choose x hx using hvalue
  refine ⟨x, fun e => ?_, fun e w => hx (vertexOfIncidence H e w) e w.property⟩
  have htuple : (fun w => x (vertexOfIncidence H e w)) = (t e).val :=
    funext fun w => hx (vertexOfIncidence H e w) e w.property
  exact htuple ▸ (t e).property

/-- A solution exists exactly when isolated vertices can be assigned values and one can choose
an allowed tuple on each hyperedge so that the chosen tuples agree on every overlap. -/
theorem exists_solution_iff :
    (∃ x, R.IsSolution x) ↔
      (∀ v : H.vertexSet, H.IsIsolated v → Nonempty (F v)) ∧
      ∃ t : (e : H.edgeSet) → R e, ∀ (v : H.vertexSet) (e f : H.edgeSet)
        (he : v.val ∈ e.val) (hf : v.val ∈ f.val), (t e).val ⟨v, he⟩ = (t f).val ⟨v, hf⟩ := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨fun v _ => ⟨x v⟩, fun e => ⟨_, hx e⟩, fun _ _ _ _ _ => rfl⟩
  · rintro ⟨hisolated, t, hagree⟩
    obtain ⟨x, hx, _⟩ := R.exists_solution_realizing hisolated t (fun e f v => hagree v e f)
    exact ⟨x, hx⟩

end Constraint

/-- The constraint that each hyperedge contains two differently colored vertices. -/
def weakColoringConstraint (C : Type v) : Constraint H (fun _ => C) :=
  fun _ => {color | Nonmonochromatic color}

/-- Weak colorings correspond to exact incidence sections for any type of colors. -/
def weakColoringEquivSection (C : Type v) :
    {color : H.vertexSet → C // IsWeakColoring H color} ≃
      {y : ∀ i, (weakColoringConstraint H C).incidenceFiber i //
        (weakColoringConstraint H C).incidenceTransport.IsSection y} :=
  (weakColoringConstraint H C).solutionEquivSection

end Maths.Hypergraph
