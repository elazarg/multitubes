/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Tactic.Linarith

/-!
# Pre-fixed sets of increasing bijections of the real line

Every closed subset of the real line is the pre-fixed point set of an increasing bijection
lying above the identity. For a nonempty closed set, move each point to the right by half
its distance to the set. The distance is Lipschitz with constant one, so the resulting map
is strictly increasing. In particular a single monotone loop can have a residue with
infinitely many order-connected components.

## Main results

* `Maths.isClosed_iff_exists_orderIso_prefixed`: the pre-fixed sets of extensive real order
  isomorphisms are exactly the closed sets.
-/

@[expose] public section

namespace Maths

/-- The pre-fixed sets of increasing bijections of the real line above the identity are
exactly the closed sets. Each such set is also the fixed point set of the same bijection. -/
theorem isClosed_iff_exists_orderIso_prefixed (s : Set ℝ) :
    IsClosed s ↔ ∃ f : ℝ ≃o ℝ, (∀ x, x ≤ f x) ∧ s = {x | f x ≤ x} := by
  constructor
  · intro hs
    rcases s.eq_empty_or_nonempty with rfl | hn
    · refine ⟨OrderIso.addRight 1, fun x => ?_, ?_⟩
      · change x ≤ x + 1
        linarith
      · ext x
        change False ↔ x + 1 ≤ x
        simp
    let f (x : ℝ) := x + Metric.infDist x s / 2
    have hm : StrictMono f := by
      intro x y hxy
      have h := Metric.infDist_le_infDist_add_dist (s := s) (x := x) (y := y)
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy.le)] at h
      dsimp [f]
      linarith
    have hcont : Continuous f := continuous_id.add ((Metric.continuous_infDist_pt s).div_const 2)
    have hge (x : ℝ) : x ≤ f x := by
      dsimp [f]
      linarith [Metric.infDist_nonneg (x := x) (s := s)]
    have hsurj : Function.Surjective f := by
      intro y
      obtain ⟨c, hc⟩ := hn
      let a := min c (2 * y - c)
      have hac : a ≤ c := min_le_left ..
      have hay : a ≤ 2 * y - c := min_le_right ..
      have hdist := Metric.infDist_le_dist_of_mem (x := a) hc
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hac)] at hdist
      have hlow : f a ≤ y := by dsimp [f]; linarith
      obtain ⟨x, _, hx⟩ := intermediate_value_Icc ((hge a).trans hlow) hcont.continuousOn
        (show y ∈ Set.Icc (f a) (f y) from ⟨hlow, hge y⟩)
      exact ⟨x, hx⟩
    refine ⟨hm.orderIsoOfSurjective f hsurj, hge, ?_⟩
    ext x
    change x ∈ s ↔ x + Metric.infDist x s / 2 ≤ x
    rw [hs.mem_iff_infDist_zero hn]
    constructor <;> intro h <;> linarith [Metric.infDist_nonneg (x := x) (s := s)]
  · rintro ⟨f, _, rfl⟩
    exact isClosed_le f.continuous continuous_id

end Maths
