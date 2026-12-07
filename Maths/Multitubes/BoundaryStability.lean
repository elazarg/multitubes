/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Graph.BoundaryReachability
public import Maths.Multitubes.ElementsGraph

/-!
# Observing boundary reachability by round trips

A piece designates one vertex of its graph of individual states for each point of each port
fiber. A surrounding transport on the ports and any additional vertices supplies a graph of
elements to glue to the piece. An external seed is stable if every return to its fiber ends at
that seed. A context with two total edge maps can test any specified pair of port points. One
map sends both Boolean values to the input point, and the other reports whether its argument is
the desired output point.

## Main definitions

* `Maths.Transport.StableAfterGluing` tests every return to an external seed's fiber.
* `Maths.Transport.boundaryProbe` is the two-edge transport testing a pair of port points.

## Main results

* `Maths.Transport.boundaryReach_elementsGraph_iff` reads port reachability as a walk map.
* `Maths.Transport.stable_boundaryProbe_iff` says the Boolean seed is stable exactly when
  the selected port pair is unreachable in the piece.
* `Maths.Transport.boundaryReach_eq_iff_stableAfterGluing` characterizes interchangeable
  pieces by their port-to-port reachability.
-/

@[expose] public section

namespace Maths.Transport

open EdgeGraph Relation

universe uP uF uX uD

variable {P : Type uP} {F : P → Type uF} {X : Type uX}
variable {V E : Type*} (G : EdgeGraph V E) (i : (Σ p, F p) → V)

/-- Reachability between marked points in a transport's graph of elements is realized by
a base walk carrying the first point to the second. -/
theorem boundaryReach_elementsGraph_iff {A : V → Type*} (T : Transport G A) {B : Type*}
    (mark : B → Σ v, A v) (a b : B) :
    T.elementsGraph.BoundaryReach mark a b ↔
      ∃ w : G.Walk (mark a).1 (mark b).1, T.walkMap w (mark a).2 = (mark b).2 := by
  constructor
  · rintro ⟨walk⟩
    refine ⟨walk.map T.elementsProjection, ?_⟩
    exact (eq_of_heq (Sigma.mk.inj (finish_eq_of_walk walk)).2).symm
  · rintro ⟨w, hw⟩
    exact ⟨(T.liftWalk (mark a).2 w).castFinish (Sigma.ext rfl (heq_of_eq hw))⟩

/-- A port record as a vertex of the surrounding graph of elements. -/
abbrev portPoint (K : X → Type uF) (a : Σ p, F p) :
    Σ v, Sum.elim F K v := ⟨.inl a.1, a.2⟩

/-- A seed is stable when every walk returning to its external fiber brings it back unchanged.
The piece and the graph of elements of the surrounding transport share the port points. -/
def StableAfterGluing {K : X → Type uF} {D : Type uD} {H : EdgeGraph (P ⊕ X) D}
    (T : Transport H (Sum.elim F K)) (s : X) (seed : K s) : Prop :=
  ∀ y : K s, ReflTransGen (GlueStep G i T.elementsGraph (portPoint K))
    (.inr ⟨.inr s, seed⟩) (.inr ⟨.inr s, y⟩) → y = seed

/-- The probe has an edge from the external vertex to the input port and one from the
output port to the external vertex. -/
def boundaryProbeGraph (s : X) (p q : P) : EdgeGraph (P ⊕ X) (ULift.{uD} Bool) where
  source e := if e.down then .inl q else .inr s
  target e := if e.down then .inr s else .inl p

/-- The entering edge resets to the chosen input. The returning edge reports an equality
test on the output fiber. Both conversions are total. -/
noncomputable def boundaryProbe (s : X) (a b : Σ p, F p) :
    Transport (boundaryProbeGraph.{uP, uX, uD} s a.1 b.1)
      (Sum.elim F (fun _ ↦ ULift.{uF} Bool)) where
  edgeMap := by
    classical
    rintro ⟨_ | _⟩
    · exact fun _ ↦ a.2
    · exact fun y ↦ ⟨decide (y = b.2)⟩

/-- The probe can change its Boolean seed exactly when the selected pair is reachable. -/
theorem stable_boundaryProbe_iff (s : X) (a b : Σ p, F p) :
    StableAfterGluing G i (boundaryProbe.{uP, uF, uX, uD} s a b) s ⟨false⟩ ↔
      ¬ G.BoundaryReach i a b := by
  classical
  let T := boundaryProbe.{uP, uF, uX, uD} s a b
  let K := fun _ : X ↦ ULift.{uF} Bool
  let step := BoundaryStep T.elementsGraph (portPoint K) (G.BoundaryReach i)
  let root (flag : Bool) : Σ v, Sum.elim F K v := ⟨.inr s, ⟨flag⟩⟩
  constructor
  · intro stable hab
    have enter : step (root false) (portPoint K a) :=
      BoundaryStep.edge (H := T.elementsGraph) (j := portPoint K) (R := G.BoundaryReach i)
        ⟨⟨false⟩, ⟨false⟩⟩
    have leave : step (portPoint K b) (root true) := by
      simpa [step, T, boundaryProbe, boundaryProbeGraph, root, portPoint] using
        (BoundaryStep.edge (H := T.elementsGraph) (j := portPoint K) (R := G.BoundaryReach i)
          ⟨⟨true⟩, b.2⟩)
    have path := (ReflTransGen.single enter).tail (.excursion hab) |>.tail leave
    exact Bool.noConfusion (congrArg ULift.down
      (stable ⟨true⟩ ((glue_reaches_iff G i T.elementsGraph (portPoint K) _ _).2 path)))
  · intro hab value path
    have reaches := (glue_reaches_iff G i T.elementsGraph (portPoint K) _ _).1 path
    let invariant : (Σ v, Sum.elim F K v) → Prop
      | ⟨.inl p, x⟩ => G.BoundaryReach i a ⟨p, x⟩
      | ⟨.inr _, flag⟩ => flag.down = false
    suffices ∀ z, ReflTransGen step (root false) z → invariant z by
      exact ULift.ext (this _ reaches)
    intro z hz
    induction hz with
    | refl => rfl
    | tail _ hop ih =>
      cases hop with
      | edge e =>
        obtain ⟨⟨_ | _⟩, x⟩ := e
        · exact ⟨.nil⟩
        · change decide (x = b.2) = false
          apply decide_eq_false
          rintro rfl
          exact hab ih
      | excursion h =>
        obtain ⟨first⟩ := ih
        obtain ⟨last⟩ := h
        exact ⟨first.append last⟩

/-- Two pieces have the same port reachability if and only if every external seed has the
same stability in both, for every surrounding graph of total conversions. -/
theorem boundaryReach_eq_iff_stableAfterGluing {V' E' : Type*} (G' : EdgeGraph V' E')
    (i' : (Σ p, F p) → V') :
    G.BoundaryReach i = G'.BoundaryReach i' ↔
      ∀ (X : Type uX) (K : X → Type uF) (D : Type uD) (H : EdgeGraph (P ⊕ X) D)
        (T : Transport H (Sum.elim F K)) (s : X) (seed : K s),
        StableAfterGluing G i T s seed ↔ StableAfterGluing G' i' T s seed := by
  constructor
  · intro h X K D H T s seed
    unfold StableAfterGluing
    exact forall_congr' fun y ↦ imp_congr_left (glue_reaches_congr G i _ _ G' i' h _ _)
  · intro h
    funext a b
    apply propext
    classical
    have test := h PUnit (fun _ ↦ ULift Bool) _ _ (boundaryProbe PUnit.unit a b) PUnit.unit ⟨false⟩
    rw [stable_boundaryProbe_iff, stable_boundaryProbe_iff] at test
    exact not_iff_not.mp test

end Maths.Transport
