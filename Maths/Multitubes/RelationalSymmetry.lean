/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Graph.SymmetricWalk
public import Maths.Multitubes.Relational

/-!
# Parallel walks in a relation-labelled graph

Reading an edge backwards transposes its relation. Two walks from the same starting value
have a common possible terminal value exactly when following the first and retracing the
second admits that starting value on the diagonal.

## Main definitions

* `Maths.RelationTransport.symmetrization` equips backwards edges with the converse relation.

## Main results

* `Maths.RelationTransport.isSection_symmetrization_iff` preserves the section condition.
* `Maths.RelationTransport.parallel_walks_iff_closed_walk` compares two parallel walks.
-/

@[expose] public section

namespace Maths

variable {V E : Type*} {G : EdgeGraph V E}

namespace RelationTransport

open scoped SetRel

variable {F : V → Type*} (T : RelationTransport G F)

/-- Extend edge relations to both orientations by taking converses on backward edges. -/
def symmetrization : RelationTransport G.symmetrization F where
  edgeRelation
    | (e, false) => T.edgeRelation e
    | (e, true) => (T.edgeRelation e).inv

/-- Both orientations impose the same section condition. -/
theorem isSection_symmetrization_iff (x : ∀ v, F v) :
    T.symmetrization.IsSection x ↔ T.IsSection x := by
  constructor
  · exact fun h e => h (e, false)
  · rintro h ⟨e, _ | _⟩ <;> exact h e

/-- Forward traversal preserves the walk relation. -/
@[simp] theorem walkRelation_forward {u v : V} (p : G.Walk u v) :
    T.symmetrization.walkRelation p.forward = T.walkRelation p := by
  induction p with
  | nil => rfl
  | concat e p ih => exact congrArg (· ○ T.edgeRelation e) ih

/-- Backward traversal transposes the walk relation. -/
@[simp] theorem walkRelation_backward {u v : V} (p : G.Walk u v) :
    T.symmetrization.walkRelation p.backward = (T.walkRelation p).inv := by
  induction p with
  | nil => exact SetRel.inv_id.symm
  | concat e p ih =>
    have split := T.symmetrization.walkRelation_append
      (EdgeGraph.Walk.singleton (G := G.symmetrization) (e, true)) p.backward
    have single : T.symmetrization.walkRelation (.singleton (e, true)) = (T.edgeRelation e).inv :=
      SetRel.id_comp _
    exact split.trans ((congrArg₂ SetRel.comp single ih).trans (SetRel.inv_comp _ _).symm)

/-- Two parallel walks permit a common terminal value exactly when their closed walk permits
the initial value on its diagonal. -/
theorem parallel_walks_iff_closed_walk {u v : V} (p q : G.Walk u v) (a : F u) :
    (∃ b, a ~[T.walkRelation p] b ∧ a ~[T.walkRelation q] b) ↔
      a ~[T.symmetrization.walkRelation (p.forward.append q.backward)] a := by
  rw [walkRelation_append, walkRelation_forward, walkRelation_backward]
  rfl

end RelationTransport

end Maths
