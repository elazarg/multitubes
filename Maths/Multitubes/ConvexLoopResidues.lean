/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.LoopResidues
public import Mathlib.Analysis.Convex.Function

/-!
# A simple-path feasibility test for convex edge maps

For nondecreasing convex maps of a linearly ordered field, every loop residue is an interval.
After intersecting the simple loop residues at each vertex, a single vertex-simple path
without compatible endpoint values witnesses infeasibility. No choice of components is needed.

## Main results

* `Maths.Transport.ordConnected_loopResidue_of_convexOn`: convex monotone maps have
  order-connected simple loop residues.
* `Maths.Transport.exists_isLaxSection_iff_simplePaths_of_convexOn`: the interval
  compatibility tests on simple paths characterize feasibility.
-/

@[expose] public section

namespace Maths.Transport

variable {K V E : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {G : EdgeGraph V E} {T : Transport G fun _ => K}

omit [IsStrictOrderedRing K] in
/-- Walk maps of a monotone convex transport are convex. -/
theorem convexOn_walkMap (hm : T.IsMonotone) (hc : ∀ e, ConvexOn K Set.univ (T.edgeMap e))
    {u v : V} (w : G.Walk u v) : ConvexOn K Set.univ (T.walkMap w) := by
  induction w with
  | nil => exact convexOn_id convex_univ
  | concat e w ih =>
    refine ⟨convex_univ, fun x hx y hy a b ha hb hab => ?_⟩
    exact ((hm e) (ih.2 hx hy ha hb hab)).trans
      ((hc e).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab)

/-- For nondecreasing convex edges, the common simple loop residue is an interval, possibly
empty or unbounded. -/
theorem ordConnected_loopResidue_of_convexOn (hm : T.IsMonotone)
    (hc : ∀ e, ConvexOn K Set.univ (T.edgeMap e)) (v : V) : (T.loopResidue v).OrdConnected := by
  apply Convex.ordConnected
  intro x hx y hy a b ha hb hab c hsimple
  have hw := (convexOn_walkMap hm hc c).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  exact hw.trans (add_le_add (mul_le_mul_of_nonneg_left (hx c hsimple) ha)
    (mul_le_mul_of_nonneg_left (hy c hsimple) hb))

/-- For monotone convex edges, a lax section exists exactly when every simple path can send a
value in its source loop residue below some value in its target loop residue. -/
theorem exists_isLaxSection_iff_simplePaths_of_convexOn [Finite E] (hm : T.IsMonotone)
    (hc : ∀ e, ConvexOn K Set.univ (T.edgeMap e)) :
    (∃ x, T.IsLaxSection x) ↔ ∀ u v (w : G.Walk u v), w.visited.Nodup →
      ∃ a ∈ T.loopResidue u, ∃ b ∈ T.loopResidue v, T.walkMap w a ≤ b := by
  rw [← exists_isLaxSection_mem_iff_simplePaths hm T.loopResidue
    (ordConnected_loopResidue_of_convexOn hm hc) (fun _ => Set.Subset.rfl)]
  exact ⟨fun ⟨x, hx⟩ => ⟨x, hx, fun _ c _ => hx.walkMap_le hm c⟩, fun ⟨x, hx, _⟩ => ⟨x, hx⟩⟩

end Maths.Transport
