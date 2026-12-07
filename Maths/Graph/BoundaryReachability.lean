/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Graph.EdgeGraph
public import Mathlib.Logic.Relation

/-!
# Reachability across a shared boundary

Two graphs share a boundary by specifying a vertex of each graph for each boundary point.
A walk can switch graphs there in either direction. Between vertices of the second graph,
each excursion into the first graph can be replaced by a step of its boundary reachability
relation. This also allows several boundary points to designate the same vertex.

## Main definitions

* `Maths.EdgeGraph.BoundaryReach` restricts walk existence to the marked vertices.
* `Maths.EdgeGraph.GlueStep` takes an original edge or switches sides at a boundary point.

## Main results

* `Maths.EdgeGraph.glue_reaches_iff` eliminates the first graph from external reachability.
* `Maths.EdgeGraph.glue_reaches_congr` replaces a piece with the same boundary reachability.

## References

* J. Master, [The Open Algebraic Path Problem](https://doi.org/10.4230/LIPIcs.CALCO.2021.20).
-/

@[expose] public section

namespace Maths.EdgeGraph

open Relation

variable {B V E W D : Type*} (G : EdgeGraph V E) (i : B → V) (H : EdgeGraph W D) (j : B → W)

/-- Reachability by a finite walk between designated boundary vertices, including empty walks. -/
def BoundaryReach (a b : B) : Prop := Nonempty (G.Walk (i a) (i b))

/-- Edges of either graph and the switches identifying corresponding boundary vertices. -/
inductive GlueStep : V ⊕ W → V ⊕ W → Prop where
  /-- An edge inside the piece. -/
  | inside (e : E) : GlueStep (.inl (G.source e)) (.inl (G.target e))
  /-- An edge in the surrounding graph. -/
  | outside (e : D) : GlueStep (.inr (H.source e)) (.inr (H.target e))
  /-- Enter the piece at a marked vertex. -/
  | enter (b : B) : GlueStep (.inr (j b)) (.inl (i b))
  /-- Leave the piece at a marked vertex. -/
  | leave (b : B) : GlueStep (.inl (i b)) (.inr (j b))

/-- A surrounding edge or a traversal between two boundary points related by `R`. -/
inductive BoundaryStep (R : B → B → Prop) : W → W → Prop where
  /-- Follow an edge of the surrounding graph. -/
  | edge (e : D) : BoundaryStep R (H.source e) (H.target e)
  /-- Traverse the piece between marked vertices. -/
  | excursion {a b : B} (h : R a b) : BoundaryStep R (j a) (j b)

private theorem inside_reaches {v w : V} (walk : G.Walk v w) :
    ReflTransGen (GlueStep G i H j) (.inl v) (.inl w) := by
  induction walk with
  | nil => exact .refl
  | concat e _ ih => exact ih.tail (.inside e)

/-- External reachability is the closure of surrounding edges and boundary excursions. -/
theorem glue_reaches_iff (x y : W) :
    ReflTransGen (GlueStep G i H j) (.inr x) (.inr y) ↔
      ReflTransGen (BoundaryStep H j (G.BoundaryReach i)) x y := by
  let reaches := ReflTransGen (BoundaryStep H j (G.BoundaryReach i)) x
  let invariant : V ⊕ W → Prop := Sum.elim
    (fun v ↦ ∃ b, reaches (j b) ∧ Nonempty (G.Walk (i b) v)) reaches
  constructor
  · intro h
    suffices ∀ z, ReflTransGen (GlueStep G i H j) (.inr x) z → invariant z from this _ h
    intro z hz
    induction hz with
    | refl => exact ReflTransGen.refl
    | tail _ step ih =>
      cases step with
      | inside e =>
        obtain ⟨b, hb, ⟨walk⟩⟩ := ih
        exact ⟨b, hb, ⟨walk.concat e⟩⟩
      | outside e => exact ReflTransGen.tail ih (.edge e)
      | enter b => exact ⟨b, ih, ⟨.nil⟩⟩
      | leave b =>
        obtain ⟨a, ha, walk⟩ := ih
        exact ha.tail (.excursion walk)
  · apply ReflTransGen.lift' Sum.inr
    intro _ _ step
    cases step with
    | edge e => exact .single (.outside e)
    | excursion h =>
      obtain ⟨walk⟩ := h
      exact (ReflTransGen.head (.enter _) (inside_reaches G i H j walk)).tail (.leave _)

/-- Equal boundary reachability preserves every external reachability query after gluing. -/
theorem glue_reaches_congr {V' E' : Type*} (G' : EdgeGraph V' E') (i' : B → V')
    (h : G.BoundaryReach i = G'.BoundaryReach i') (x y : W) :
    ReflTransGen (GlueStep G i H j) (.inr x) (.inr y) ↔
      ReflTransGen (GlueStep G' i' H j) (.inr x) (.inr y) := by
  rw [glue_reaches_iff, glue_reaches_iff, h]

end Maths.EdgeGraph
