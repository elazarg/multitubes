/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Graph.EdgeGraph

/-!
# Vertex-disjoint directed cycles

A cycle packing uses each vertex at most once across its simple cycles. The targets of the
edges of a nonempty closed walk are exactly its visited vertices, including its base.

## Main definitions

* `Maths.EdgeGraph.CyclePackingBound` bounds the size of every finite cycle packing.
-/

@[expose] public section

namespace Maths

variable {V E : Type*}

/-- Every family of pairwise vertex-disjoint simple cycles has size at most `k`.
The targets of the edges of a nonempty closed walk are all its vertices. -/
def EdgeGraph.CyclePackingBound (G : EdgeGraph V E) (k : ℕ) : Prop :=
  ∀ (n : ℕ) (base : Fin n → V) (c : ∀ i, G.Walk (base i) (base i)),
    (∀ i, (c i).IsSimpleCycle) →
    (∀ i j, ∀ e ∈ (c i).edges, ∀ f ∈ (c j).edges, G.target e = G.target f → i = j) →
    n ≤ k

end Maths
