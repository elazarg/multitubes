/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Graph.BoundaryCost
public import Mathlib.Data.ENat.Basic
import Mathlib.Data.Nat.Find

/-!
# Distances between marked vertices

A monotone budget query on the natural numbers is determined by its least successful
budget, with infinity denoting failure at every budget. Applied to walks with nonnegative
integer edge costs this gives the distance matrix on a shared boundary.

## Main definitions

* `Maths.leastBudget`: the first successful budget or infinity.
* `Maths.EdgeGraph.boundaryDistance`: the least walk cost between marked vertices.

## Main results

* `Maths.EdgeGraph.boundaryDistance_le_iff`: a finite upper bound is witnessed by a walk.
* `Maths.EdgeGraph.boundaryDistance_eq_iff`: boundary distances determine all budget
  queries and conversely.
-/

@[expose] public section

namespace Maths

open Classical in
/-- The least successful natural budget for a query, with infinity for no success. -/
noncomputable def leastBudget (Q : ℕ → Prop) : ℕ∞ :=
  if h : ∃ k, Q k then (Nat.find h : ℕ∞) else ⊤

/-- A monotone query succeeds precisely at the budgets above its minimum. -/
theorem leastBudget_le_iff {Q : ℕ → Prop} (hQ : Monotone Q) (k : ℕ) :
    leastBudget Q ≤ k ↔ Q k := by
  classical
  unfold leastBudget
  split_ifs with h
  · rw [ENat.natCast_le_natCast]
    exact ⟨fun hk => hQ hk (Nat.find_spec h), Nat.find_min' h⟩
  · exact iff_of_false (not_le_of_gt (ENat.natCast_lt_top k)) fun hk => h ⟨k, hk⟩

/-- Equal least budgets distinguish exactly the same inputs for monotone queries. -/
theorem leastBudget_eq_iff {Q R : ℕ → Prop} (hQ : Monotone Q) (hR : Monotone R) :
    leastBudget Q = leastBudget R ↔ ∀ k, Q k ↔ R k := by
  constructor
  · intro he k
    rw [← leastBudget_le_iff hQ, ← leastBudget_le_iff hR, he]
  · intro h
    rw [show Q = R from funext fun k => propext (h k)]

namespace EdgeGraph

variable {V E B : Type*} (G : EdgeGraph V E) (cost : E → ℕ) (i : B → V)

/-- The least cost of a walk between two marked vertices, or infinity if unreachable. -/
noncomputable def boundaryDistance (a b : B) : ℕ∞ :=
  leastBudget (G.BoundaryBudgetReach cost i a b)

/-- A boundary distance is within a finite budget exactly when a walk meets the budget. -/
theorem boundaryDistance_le_iff (a b : B) (k : ℕ) :
    G.boundaryDistance cost i a b ≤ k ↔ G.BoundaryBudgetReach cost i a b k := by
  apply leastBudget_le_iff
  rintro _ _ h ⟨p, hp⟩
  exact ⟨p, hp.trans h⟩

/-- The boundary distance matrix and the family of queries at all finite budgets
determine one another. -/
theorem boundaryDistance_eq_iff {V' E' : Type*} (G' : EdgeGraph V' E') (cost' : E' → ℕ)
    (i' : B → V') :
    G.boundaryDistance cost i = G'.boundaryDistance cost' i' ↔
      G.BoundaryBudgetReach cost i = G'.BoundaryBudgetReach cost' i' := by
  constructor
  · intro h
    funext a b k
    apply propext
    rw [← boundaryDistance_le_iff, ← boundaryDistance_le_iff, h]
  · intro h
    funext a b
    rw [boundaryDistance, boundaryDistance, h]

end EdgeGraph

end Maths
