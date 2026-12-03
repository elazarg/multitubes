/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import QuantumTransport.Instruments

/-!
# Faithful states and exactness on closed walks

A compatible family of faithful states evaluates the positive slack of a lax section
on each process edge. The sum of these expectations on a forward walk is the
difference of the endpoint expectations. On a closed walk the difference vanishes,
so each slack vanishes and the base observable is fixed by the Heisenberg holonomy.

## Main definitions

* `QuantumTransport.FaithfulState` is a normalized positive faithful functional.
* `QuantumTransport.PreservesVertexStates` states compatibility with Heisenberg pullback.
* `QuantumTransport.sectionSlack` is the difference in the edgewise lax constraint.

## Main results

* `QuantumTransport.sum_expectation_slack` telescopes the expected slack along a walk.
* `QuantumTransport.edge_eq_of_return_walk` forces exactness on returning edges.
* `QuantumTransport.isSection_of_stronglyConnected` upgrades lax sections to exact sections.
* `QuantumTransport.holonomy_eq_of_laxSection` fixes a lax section's value on closed walks.
* `QuantumTransport.exists_eq_scalar_of_section` propagates a common scalar to vertices
  reaching the base by forward walks.
* `QuantumTransport.exists_eq_scalar_of_laxSection` gives scalar rigidity on the
  strongly connected component of the base.
-/

@[expose] public section

namespace QuantumTransport

open Maths
open scoped CStarAlgebra ComplexOrder

/-- A normalized complex linear functional that is strictly positive on nonzero
positive observables. -/
structure FaithfulState (A : Type*) [CStarAlgebra A] [PartialOrder A] where
  /-- The complex linear functional underlying the state. -/
  toLinearMap : A →ₗ[ℂ] ℂ
  /-- The state has unit expectation on the identity observable. -/
  normalized : toLinearMap 1 = 1
  /-- Positive observables have nonnegative expectation. -/
  positive : ∀ x, 0 ≤ x → 0 ≤ toLinearMap x
  /-- A positive observable of zero expectation must vanish. -/
  faithful : ∀ x, 0 ≤ x → (toLinearMap x).re = 0 → x = 0

/-- The real expectation of an observable. -/
def FaithfulState.expectation {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (state : FaithfulState A) (x : A) : ℝ :=
  (state.toLinearMap x).re

variable {V E : Type*} (G : EdgeGraph V E) (Fiber : V → Type*)
    [∀ v, CStarAlgebra (Fiber v)] [∀ v, PartialOrder (Fiber v)] [∀ v, StarOrderedRing (Fiber v)]
    (branch : ∀ e, Fiber (G.target e) →CP Fiber (G.source e))

/-- Pulling back an observable preserves its expectation under the respective vertex states. -/
def PreservesVertexStates (state : ∀ v, FaithfulState (Fiber v)) : Prop :=
  ∀ e x, (state (G.source e)).toLinearMap (branch e x) = (state (G.target e)).toLinearMap x

/-- The slack of the Heisenberg lax inequality at a process edge. -/
def sectionSlack (b : ∀ v, Fiber v) (e : E) : Fiber (G.source e) :=
  b (G.source e) - branch e (b (G.target e))

variable {G Fiber branch}
    {state : ∀ v, FaithfulState (Fiber v)} {b : ∀ v, Fiber v}

/-- The edge slack of a lax section is positive. -/
theorem sectionSlack_nonneg (hb : (cpPullback G Fiber branch).IsLaxSection b) (e : E) :
    0 ≤ sectionSlack G Fiber branch b e :=
  sub_nonneg.mpr (hb e)

/-- A walk's sum of slack expectations equals the difference of its endpoint expectations. -/
theorem sum_expectation_slack (hstate : PreservesVertexStates G Fiber branch state)
    {s t : V} (w : G.Walk s t) :
    (w.edges.map (fun e =>
      (state (G.source e)).expectation (sectionSlack G Fiber branch b e))).sum =
      (state s).expectation (b s) - (state t).expectation (b t) := by
  induction w with
  | nil => simp
  | concat e w ih =>
      simp only [EdgeGraph.Walk.edges_concat, List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero, ih]
      simp only [FaithfulState.expectation, sectionSlack, map_sub, Complex.sub_re]
      rw [hstate e]
      abel

/-- Every edge occurring on a closed walk is exact in a lax section under compatible
faithful states. -/
theorem edge_eq_of_mem_closed_walk (hstate : PreservesVertexStates G Fiber branch state)
    (hb : (cpPullback G Fiber branch).IsLaxSection b)
    {base : V} (w : G.Walk base base) {e : E} (he : e ∈ w.edges) :
    branch e (b (G.target e)) = b (G.source e) := by
  let f (e : E) := (state (G.source e)).expectation (sectionSlack G Fiber branch b e)
  have hpos : ∀ x ∈ w.edges.map f, 0 ≤ x := by
    rintro x hx
    obtain ⟨edge, _, rfl⟩ := List.mem_map.mp hx
    exact (Complex.nonneg_iff.mp
      ((state (G.source edge)).positive _ (sectionSlack_nonneg hb edge))).1
  have hzero : (w.edges.map f).sum = 0 := by
    simpa only [sub_self] using sum_expectation_slack (b := b) hstate w
  have hfe : f e = 0 :=
    List.all_zero_of_le_zero_le_of_sum_eq_zero hpos hzero (List.mem_map.mpr ⟨e, he, rfl⟩)
  exact (sub_eq_zero.mp
    ((state (G.source e)).faithful _ (sectionSlack_nonneg hb e) hfe)).symm

/-- An edge with a return walk is exact in a lax section under compatible faithful states. -/
theorem edge_eq_of_return_walk (hstate : PreservesVertexStates G Fiber branch state)
    (hb : (cpPullback G Fiber branch).IsLaxSection b) (e : E)
    (returnWalk : G.Walk (G.target e) (G.source e)) :
    branch e (b (G.target e)) = b (G.source e) :=
  edge_eq_of_mem_closed_walk hstate hb ((EdgeGraph.Walk.singleton e).append returnWalk) (by simp)

/-- On a strongly connected process graph, compatible faithful states make every lax section
exact. -/
theorem isSection_of_stronglyConnected (hstate : PreservesVertexStates G Fiber branch state)
    (hb : (cpPullback G Fiber branch).IsLaxSection b) (hG : G.IsStronglyConnected) :
    (cpPullback G Fiber branch).IsSection b := by
  intro e
  obtain ⟨w⟩ := hG (G.target e) (G.source e)
  exact edge_eq_of_return_walk hstate hb e w

private theorem walkMap_eq_of_edges_exact {s t : V} (w : G.reverse.Walk s t)
    (hw : ∀ e ∈ w.edges, branch e (b (G.target e)) = b (G.source e)) :
    (cpPullback G Fiber branch).walkMap w (b s) = b t := by
  induction w with
  | nil => rfl
  | concat e w ih =>
      rw [Transport.walkMap_concat, ih (fun e' he' => hw e' (by simp [he']))]
      exact hw e (by simp)

/-- Every closed-walk Heisenberg holonomy fixes the base value of a lax section under
compatible faithful states. -/
theorem holonomy_eq_of_laxSection (hstate : PreservesVertexStates G Fiber branch state)
    (hb : (cpPullback G Fiber branch).IsLaxSection b) {base : V}
    (w : G.reverse.Walk base base) :
    (cpPullback G Fiber branch).holonomy w (b base) = b base :=
  walkMap_eq_of_edges_exact w fun e he =>
    edge_eq_of_mem_closed_walk hstate hb w.reverse (by simpa using he)

/-- The pullback of a scalar observable along a walk of unital maps is the same scalar
observable in the other fiber. -/
theorem walkMap_scalar (hunital : ∀ e, branch e 1 = 1)
    {s t : V} (w : G.reverse.Walk s t) (c : ℂ) :
    (cpPullback G Fiber branch).walkMap w (c • 1) = c • 1 := by
  induction w with
  | nil => rfl
  | concat e w ih =>
      rw [Transport.walkMap_concat, ih]
      change branch e (c • 1) = c • 1
      rw [map_smul, hunital e]

/-- If the only common fixed observables of the base holonomies are scalar, an exact
section has that same scalar at each vertex that can reach the base. -/
theorem exists_eq_scalar_of_section (hunital : ∀ e, branch e 1 = 1)
    (hb : (cpPullback G Fiber branch).IsSection b) {base : V}
    (hfixed : ∀ x : Fiber base,
      (∀ w : G.reverse.Walk base base, (cpPullback G Fiber branch).holonomy w x = x) →
      ∃ c : ℂ, x = c • 1) :
    ∃ c : ℂ, ∀ v, Nonempty (G.Walk v base) → b v = c • 1 := by
  obtain ⟨c, hc⟩ := hfixed (b base) (fun w => hb.holonomy_eq w)
  refine ⟨c, ?_⟩
  rintro v ⟨w⟩
  rw [← hb.walkMap_eq w.reverse, hc, walkMap_scalar hunital]

/-- If the only common fixed observables of the base holonomies are scalar, a lax section
under compatible faithful states has a common scalar on all vertices linked to the base. -/
theorem exists_eq_scalar_of_laxSection (hstate : PreservesVertexStates G Fiber branch state)
    (hunital : ∀ e, branch e 1 = 1) (hb : (cpPullback G Fiber branch).IsLaxSection b)
    {base : V} (hfixed : ∀ x : Fiber base,
      (∀ w : G.reverse.Walk base base, (cpPullback G Fiber branch).holonomy w x = x) →
      ∃ c : ℂ, x = c • 1) :
    ∃ c : ℂ, ∀ v, LinkedTo G base v → b v = c • 1 := by
  obtain ⟨c, hc⟩ := hfixed (b base) (holonomy_eq_of_laxSection hstate hb)
  refine ⟨c, ?_⟩
  rintro v ⟨⟨outward⟩, ⟨returnWalk⟩⟩
  have heq : (cpPullback G Fiber branch).walkMap returnWalk.reverse (b base) = b v :=
    walkMap_eq_of_edges_exact returnWalk.reverse (fun e he =>
      edge_eq_of_mem_closed_walk hstate hb (outward.append returnWalk)
        (by
          rw [EdgeGraph.Walk.edges_append, List.mem_append]
          exact Or.inr (by simpa using he)))
  rw [← heq, hc, walkMap_scalar hunital]

end QuantumTransport
