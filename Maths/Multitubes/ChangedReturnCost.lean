/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Graph.BoundaryDistance
public import Maths.Multitubes.BoundaryCostStability

/-!
# Cheapest changed returns through a graph piece

A surrounding transport observes the least cost of a walk that returns to the external
seed's fiber at another point. The cost is infinite if no such walk exists. Two pieces
give the same observations in every context exactly when their distance matrices on
marked points agree. A context with two external records recovers any one distance.

## Main definitions

* `Maths.Transport.changedReturnCost`: the least cost of changing an external seed.

## Main results

* `Maths.Transport.changedReturnCost_boundaryProbe`: observation of one boundary distance.
* `Maths.Transport.boundaryDistance_eq_iff_changedReturnCost`: the boundary distance matrix
  characterizes preservation of every cheapest changed return.
-/

@[expose] public section

namespace Maths.Transport

open EdgeGraph

universe uP uF uX uD

variable {P : Type uP} {F : P → Type uF} {X : Type uX}
variable {V E : Type*} (G : EdgeGraph V E) (cost : E → ℕ) (i : (Σ p, F p) → V)
variable {K : X → Type uF} {D : Type uD} {H : EdgeGraph (P ⊕ X) D}

/-- The cost of the cheapest return to the external fiber at a different point, with
infinity for the absence of such a return. -/
noncomputable def changedReturnCost (T : Transport H (Sum.elim F K)) (outerCost : D → ℕ)
    (s : X) (seed : K s) : ℕ∞ :=
  leastBudget (ChangesWithinBudget G cost i T outerCost s seed)

/-- Increasing the budget preserves the existence of a changed return. -/
theorem monotone_changesWithinBudget (T : Transport H (Sum.elim F K)) (outerCost : D → ℕ)
    (s : X) (seed : K s) : Monotone (ChangesWithinBudget G cost i T outerCost s seed) := by
  rintro _ _ h ⟨y, hy, t, ht, path⟩
  exact ⟨y, hy, t, ht.trans h, path⟩

/-- The least cost is within budget exactly when a changed return is possible within it. -/
theorem changedReturnCost_le_iff (T : Transport H (Sum.elim F K)) (outerCost : D → ℕ)
    (s : X) (seed : K s) (k : ℕ) :
    changedReturnCost G cost i T outerCost s seed ≤ k ↔
      ChangesWithinBudget G cost i T outerCost s seed k :=
  leastBudget_le_iff (monotone_changesWithinBudget G cost i T outerCost s seed) k

/-- Two zero-cost conversions and a two-point external fiber recover one entry of the
boundary distance matrix, including an infinite entry. -/
theorem changedReturnCost_boundaryProbe (s : X) (a b : Σ p, F p) :
    changedReturnCost G cost i (boundaryProbe.{uP, uF, uX, uD} s a b) (fun _ => 0)
      s ⟨false⟩ = G.boundaryDistance cost i a b := by
  unfold changedReturnCost boundaryDistance
  congr 1
  funext k
  exact propext (changesWithinBudget_boundaryProbe_iff G cost i s a b k)

/-- Preserving all cheapest changed returns in arbitrary surrounding transports is
equivalent to preserving the boundary distance matrix. -/
theorem boundaryDistance_eq_iff_changedReturnCost {V' E' : Type*} (G' : EdgeGraph V' E')
    (cost' : E' → ℕ) (i' : (Σ p, F p) → V') :
    G.boundaryDistance cost i = G'.boundaryDistance cost' i' ↔
      ∀ (X : Type uX) (K : X → Type uF) (D : Type uD) (H : EdgeGraph (P ⊕ X) D)
        (T : Transport H (Sum.elim F K)) (outerCost : D → ℕ) (s : X) (seed : K s),
        changedReturnCost G cost i T outerCost s seed =
          changedReturnCost G' cost' i' T outerCost s seed := by
  rw [boundaryDistance_eq_iff]
  simp only [changedReturnCost, leastBudget_eq_iff (monotone_changesWithinBudget _ _ _ _ _ _ _)
    (monotone_changesWithinBudget _ _ _ _ _ _ _)]
  exact boundaryBudgetReach_eq_iff_changesWithinBudget G cost i G' cost' i'

end Maths.Transport
