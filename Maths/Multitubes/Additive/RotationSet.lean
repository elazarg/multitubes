/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.Additive.DirectedCirculation

/-!
# Rotation sets of edge rewards

The mean reward of a normalized circulation is the sum of the edge rewards weighted by
their masses. On a finite directed multigraph these means form the convex hull of the
mean rewards of simple cycles. The rewards may take values in any real module.

## Main definitions

* `Maths.AdditiveTransport.meanReward` sends edge masses to their weighted reward sum.
* `Maths.AdditiveTransport.rotationSet` is the set of means of normalized circulations.

## Main results

* `Maths.AdditiveTransport.meanReward_cycleCoefficient` computes the mean reward of a closed walk.
* `Maths.AdditiveTransport.rotationSet_eq_convexHull` describes the rotation set by simple cycles.

## References

* K. Ziemian, *Rotation sets for subshifts of finite type*, Fund. Math. 146 (1995), 189–201.

## Tags

rotation set, simple cycle, normalized circulation, mean reward
-/

@[expose] public section

namespace Maths.AdditiveTransport

variable {V E A : Type*} [Fintype E] [AddCommMonoid A] [Module ℝ A]

/-- The linear map sending edge masses to their weighted reward sum. -/
def meanReward (reward : E → A) : (E → ℝ) →ₗ[ℝ] A where
  toFun flow := ∑ edge, flow edge • reward edge
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.smul_sum, mul_smul]

/-- The mean reward of a normalized multiplicity vector is the walk sum divided by its length. -/
theorem meanReward_cycleCoefficient [DecidableEq E] {G : EdgeGraph V E}
    (reward : E → A) {base : V} (cycle : G.Walk base base) :
    meanReward reward (cycleCoefficient cycle) =
      (cycle.length : ℝ)⁻¹ • walkSum reward cycle := by
  change ∑ e, (_ / _ : ℝ) • reward e = _
  simp_rw [div_eq_inv_mul, mul_smul, ← Finset.smul_sum, Nat.cast_smul_eq_nsmul]
  rw [cycle.sum_edgeMultiplicity_nsmul_eq_walkSum]

/-- The set of mean rewards of normalized circulations. -/
def rotationSet [DecidableEq V] (G : EdgeGraph V E) (reward : E → A) : Set A :=
  meanReward reward '' {flow | IsNormalizedCirculation G flow}

/-- On a finite directed multigraph the rotation set is the convex hull of the simple-cycle
means. On an acyclic graph both sets are empty. -/
theorem rotationSet_eq_convexHull [Fintype V] [DecidableEq V] (G : EdgeGraph V E)
    (reward : E → A) :
    rotationSet G reward = convexHull ℝ {x | ∃ (v : V) (cycle : G.Walk v v),
      cycle.IsSimpleCycle ∧ (cycle.length : ℝ)⁻¹ • walkSum reward cycle = x} := by
  classical
  rw [rotationSet, normalizedCirculation_eq_convexHull_simpleCycles, LinearMap.image_convexHull]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨v, cycle, hs, rfl⟩, rfl⟩
    exact ⟨v, cycle, hs, (meanReward_cycleCoefficient reward cycle).symm⟩
  · rintro ⟨v, cycle, hs, rfl⟩
    exact ⟨_, ⟨v, cycle, hs, rfl⟩, meanReward_cycleCoefficient reward cycle⟩

end Maths.AdditiveTransport
