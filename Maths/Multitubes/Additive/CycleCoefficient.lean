/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Graph.Circulation
public import Maths.LinearProgramming.FiniteInequality.Quantitative

import Mathlib.Algebra.BigOperators.Field

/-!
# Normalized edge multiplicities

A nonempty closed walk gives each edge a mass equal to its multiplicity divided by the
length of the walk. Pairing these masses with edge weights recovers the cycle mean.

## Main definitions

* `Maths.AdditiveTransport.cycleCoefficient` assigns the normalized edge multiplicities.

## Main results

* `Maths.AdditiveTransport.certificateValue_cycleCoefficient` expresses the weighted sum
  of the edge masses as the mean weight of the closed walk.
-/

@[expose] public section

namespace Maths.AdditiveTransport

noncomputable section

variable {V E : Type*}

/-- The probability distribution of edge occurrences in a nonempty closed
walk. -/
def cycleCoefficient [DecidableEq E] {G : EdgeGraph V E} {base : V}
    (cycle : G.Walk base base) (edge : E) : ℝ :=
  cycle.edgeMultiplicity edge / cycle.length

/-- The normalized edge-count vector determined by an untyped edge list. -/
def edgeListCoefficient [DecidableEq E] (edges : List E) (edge : E) : ℝ :=
  edges.count edge / edges.length

/-- The normalized edge counts of a closed walk depend only on its list of edges. -/
theorem cycleCoefficient_eq_edgeListCoefficient [DecidableEq E]
    {G : EdgeGraph V E} {base : V} (cycle : G.Walk base base) :
    cycleCoefficient cycle = edgeListCoefficient cycle.edges := by
  funext edge
  simp only [cycleCoefficient, edgeListCoefficient,
    cycle.edgeMultiplicity_eq_count, EdgeGraph.Walk.edges_length]

/-- Weighting each edge by the number of times a walk traverses it recovers the walk sum. -/
theorem sum_edgeMultiplicity_mul_eq_walkSum
    [Fintype E] [DecidableEq E] {G : EdgeGraph V E}
    (weight : E → ℝ) {start finish : V} (walk : G.Walk start finish) :
    ∑ edge, (walk.edgeMultiplicity edge : ℝ) * weight edge =
      walkSum weight walk := by
  simpa only [nsmul_eq_mul] using walk.sum_edgeMultiplicity_nsmul_eq_walkSum weight

/-- The objective of a closed-walk certificate is the mean weight of its closed walk, in any graph
and for any edge weight. -/
theorem certificateValue_cycleCoefficient
    [Fintype E] [DecidableEq E] {G : EdgeGraph V E} (weight : E → ℝ)
    {base : V} (cycle : G.Walk base base) :
    FiniteInequality.certificateValue weight (cycleCoefficient cycle) =
      walkSum weight cycle / cycle.length := by
  simp only [FiniteInequality.certificateValue, cycleCoefficient,
    div_mul_eq_mul_div, ← Finset.sum_div]
  rw [sum_edgeMultiplicity_mul_eq_walkSum]

end

end Maths.AdditiveTransport
