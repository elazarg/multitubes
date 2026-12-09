/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.HolonomyGeneration
public import Maths.Multitubes.JointSupport
public import Mathlib.Dynamics.FixedPoints.Defs
import Maths.Graph.SimplePaths
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Seeds on tight simple cycles

For a solution of the max-equations, choose a vertex on each tight simple cycle. The lower
data and the solution values at the chosen vertices recover the solution in one Bellman round
per edge. Each stored value is fixed by a simple-cycle holonomy at its vertex.

A set meeting every simple cycle of the graph can therefore serve all solutions. At each of
its vertices one can record an optional holonomy fixed point. Counting these possibilities
bounds the number of solutions, since distinct solutions give distinct records.

## Main definitions

* `Maths.Transport.simpleCycleFixedPoints` collects the holonomy fixed points of the simple
  cycles based at a vertex.

## Main results

* `Maths.Transport.simpleCycleSeedEmbedding` encodes all solutions on any fixed set meeting
  every simple cycle of the graph.
* `Maths.Transport.isLeast_of_meets_tight_simpleCycles` and
  `Maths.Transport.iterate_finiteBellman_of_meets_tight_simpleCycles` give leastness and
  finite reconstruction from any set meeting every tight simple cycle.
* `Maths.Transport.finite_fixedPoints_finiteBellman` gives finiteness assuming each simple-cycle
  holonomy has finitely many fixed points.
* `Maths.Transport.card_fixedPoints_finiteBellman_le` bounds the number of solutions by the
  product over vertices of one plus the number of simple-cycle holonomy fixed points there.
-/

@[expose] public section

namespace Maths.Transport

variable {V E : Type*} {G : EdgeGraph V E} {F : V → Type*} {T : Transport G F}

/-- The union of the fixed-point sets of the holonomies of the simple cycles based at `v`. -/
def simpleCycleFixedPoints (T : Transport G F) (v : V) : Set (F v) :=
  ⋃ c : {c : G.Walk v v // c.IsSimpleCycle}, Function.fixedPoints (T.holonomy c.val)

/-- A tight closed walk gives a simple-cycle holonomy fixing the value at the same base. -/
theorem IsTightCycleVertex.mem_simpleCycleFixedPoints {x : ∀ v, F v} {v : V}
    (hv : T.IsTightCycleVertex x v) : x v ∈ T.simpleCycleFixedPoints v := by
  obtain ⟨w, hp, hw⟩ := hv
  obtain ⟨c, hc, hsub⟩ := w.exists_isSimpleCycle_same_base hp
  exact Set.mem_iUnion.mpr ⟨⟨c, hc⟩, walkMap_eq_of_forall_isTightAt c fun e he => hw e (hsub he)⟩

/-- There are finitely many candidate values at a vertex if each of its simple-cycle
holonomies has finitely many fixed points. -/
theorem finite_simpleCycleFixedPoints [Finite E] (v : V)
    (hfin : ∀ c : G.Walk v v, c.IsSimpleCycle → (Function.fixedPoints (T.holonomy c)).Finite) :
    (T.simpleCycleFixedPoints v).Finite :=
  Set.finite_iUnion fun c => hfin c.val c.property

/-- The target of each edge of a tight closed walk is itself a tight cycle vertex. -/
theorem isTightCycleVertex_target_of_mem {x : ∀ v, F v} {v : V} (c : G.Walk v v)
    (ht : ∀ e ∈ c.edges, T.IsTightAt x e) {e : E} (he : e ∈ c.edges) :
    T.IsTightCycleVertex x (G.target e) := by
  obtain ⟨before, after, h⟩ := c.exists_splitAtEdge e he
  refine ⟨(after.append before).concat e, by simp, fun f hf => ht f ?_⟩
  simpa [h, List.mem_append, or_assoc, or_comm, or_left_comm] using hf

variable [Finite E] [∀ v, LinearOrder (F v)] {lower x : ∀ v, F v}

/-- The edges tight at a solution of the max-equations jointly support that solution. -/
theorem isJointSupport_isTightAt (hx : T.finiteBellman lower x = x) :
    T.IsJointSupport lower x {e | T.IsTightAt x e} := by
  obtain ⟨hl, he⟩ := finiteBellman_le_iff.mp hx.le
  intro v
  refine ⟨?_, fun z hz => ?_⟩
  · rintro _ (rfl | ⟨e, _, rfl, rfl⟩)
    · exact hl v
    · exact he e
  · rcases finiteBellman_apply_eq_or (T := T) lower x v with h | ⟨e, rfl, h⟩
    · rw [hx] at h
      exact h ▸ hz (Set.mem_insert _ _)
    · rw [hx, fiberCast_rfl] at h
      exact hz (.inr ⟨e, h.symm, rfl, h.symm⟩)

/-- A solution is least among the lax sections above the lower data and its values on a set
meeting every tight simple cycle. -/
theorem isLeast_of_meets_tight_simpleCycles (hmono : T.IsMonotone)
    (hx : T.finiteBellman lower x = x) {cut : Set V}
    (hit : ∀ b (c : G.Walk b b), c.IsSimpleCycle → (∀ e ∈ c.edges, T.IsTightAt x e) →
      ∃ e ∈ c.edges, G.target e ∈ cut) :
    IsLeast {y | lower ≤ y ∧ T.IsLaxSection y ∧ ∀ v ∈ cut, x v ≤ y v} x :=
  (isJointSupport_isTightAt hx).isLeast_of_meets_cycles hmono (finiteBellman_le_iff.mp hx.le).2
    (EdgeGraph.Walk.meets_of_forall_isSimpleCycle hit)

/-- Starting between the lower data and a solution, with equality to the solution at a vertex
on every tight simple cycle, one finite Bellman round per edge recovers the solution. -/
theorem iterate_finiteBellman_of_meets_tight_simpleCycles (hmono : T.IsMonotone)
    (hx : T.finiteBellman lower x = x) {seed : ∀ v, F v} (hl : lower ≤ seed) (hu : seed ≤ x)
    (hit : ∀ b (c : G.Walk b b), c.IsSimpleCycle → (∀ e ∈ c.edges, T.IsTightAt x e) →
      ∃ e ∈ c.edges, x (G.target e) ≤ seed (G.target e)) :
    (T.finiteBellman seed)^[Nat.card E] seed = x :=
  (isJointSupport_isTightAt hx).iterate_finiteBellman_of_meets_cycles hmono
    (finiteBellman_le_iff.mp hx.le).2 hl hu
    (EdgeGraph.Walk.meets_of_forall_isSimpleCycle (Q := fun v => x v ≤ seed v) hit)

/-- Recording a solution at the bases of its tight closed walks among the selected vertices
gives an injection into optional simple-cycle holonomy fixed points whenever the selected
vertices meet every simple cycle of the graph. -/
noncomputable def simpleCycleSeedEmbedding (hmono : T.IsMonotone) (lower : ∀ v, F v)
    {ι : Type*} (vertex : ι → V) (hit : ∀ b (c : G.Walk b b), c.IsSimpleCycle →
      ∃ e ∈ c.edges, G.target e ∈ Set.range vertex) :
    Function.fixedPoints (T.finiteBellman lower) ↪
      ((i : ι) → Option (T.simpleCycleFixedPoints (vertex i))) := by
  classical
  let record (x : ∀ v, F v) (i : ι) : Option (T.simpleCycleFixedPoints (vertex i)) :=
    if h : T.IsTightCycleVertex x (vertex i) then some ⟨_, h.mem_simpleCycleFixedPoints⟩ else none
  refine ⟨fun x => record x.val, ?_⟩
  have compare {x y : Function.fixedPoints (T.finiteBellman lower)}
      (h : record x.val = record y.val) : x.val ≤ y.val := by
    let cut := {v | v ∈ Set.range vertex ∧ T.IsTightCycleVertex x.val v}
    apply (isLeast_of_meets_tight_simpleCycles hmono x.property (cut := cut) ?_).2
    · obtain ⟨hl, hy⟩ := finiteBellman_le_iff.mp (Function.mem_fixedPoints_iff.mp y.property).le
      refine ⟨hl, hy, ?_⟩
      rintro _ ⟨⟨i, rfl⟩, hx⟩
      have hi := congrFun h i
      by_cases ht : T.IsTightCycleVertex y.val (vertex i)
      · have heq : x.val (vertex i) = y.val (vertex i) := by
          simpa [record, hx, ht] using congrArg (Option.map Subtype.val) hi
        exact heq.le
      · simp [record, hx, ht] at hi
    · intro b c hc ht
      obtain ⟨e, he, hv⟩ := hit b c hc
      exact ⟨e, he, hv, isTightCycleVertex_target_of_mem c ht he⟩
  exact fun x y h => Subtype.ext (le_antisymm (compare h) (compare h.symm))

/-- With finitely many edges, finite fixed-point sets for the simple-cycle holonomies imply
finitely many solutions of the max-equations, even with infinitely many isolated vertices. -/
theorem finite_fixedPoints_finiteBellman (hmono : T.IsMonotone) (lower : ∀ v, F v)
    (hfin : ∀ v (c : G.Walk v v), c.IsSimpleCycle → (Function.fixedPoints (T.holonomy c)).Finite) :
    (Function.fixedPoints (T.finiteBellman lower)).Finite := by
  have (v : V) : Finite (T.simpleCycleFixedPoints v) := finite_simpleCycleFixedPoints v (hfin v)
  apply Finite.of_injective _ (simpleCycleSeedEmbedding hmono lower G.target ?_).injective
  intro v c hc
  obtain ⟨e, before, _, he⟩ := c.exists_last_edge hc.1
  exact ⟨e, by simp [he], Set.mem_range_self e⟩

/-- The product bound needs only the vertices of a finite set meeting every simple cycle.
Only their candidate sets need to be finite. -/
theorem card_fixedPoints_finiteBellman_le_of_meets_simpleCycles (hmono : T.IsMonotone)
    (lower : ∀ v, F v) {ι : Type*} [Fintype ι] (vertex : ι → V)
    (hit : ∀ b (c : G.Walk b b), c.IsSimpleCycle → ∃ e ∈ c.edges, G.target e ∈ Set.range vertex)
    (hfin : ∀ i, (T.simpleCycleFixedPoints (vertex i)).Finite) :
    Nat.card (Function.fixedPoints (T.finiteBellman lower)) ≤
      ∏ i, (Nat.card (T.simpleCycleFixedPoints (vertex i)) + 1) := by
  have (i : ι) : Finite (T.simpleCycleFixedPoints (vertex i)) := hfin i
  simpa only [Nat.card_pi, Finite.card_option] using
    Finite.card_le_of_embedding (simpleCycleSeedEmbedding hmono lower vertex hit)

/-- On a finite vertex set the number of solutions is bounded by the product of the numbers
of optional simple-cycle holonomy fixed points at the vertices. -/
theorem card_fixedPoints_finiteBellman_le [Fintype V] (hmono : T.IsMonotone) (lower : ∀ v, F v)
    (hfin : ∀ v (c : G.Walk v v), c.IsSimpleCycle → (Function.fixedPoints (T.holonomy c)).Finite) :
    Nat.card (Function.fixedPoints (T.finiteBellman lower)) ≤
      ∏ v, (Nat.card (T.simpleCycleFixedPoints v) + 1) := by
  apply card_fixedPoints_finiteBellman_le_of_meets_simpleCycles hmono lower id
    (hfin := fun v => finite_simpleCycleFixedPoints v (hfin v))
  intro v c hc
  obtain ⟨e, before, _, he⟩ := c.exists_last_edge hc.1
  exact ⟨e, by simp [he], Set.mem_range_self (G.target e)⟩

end Maths.Transport
