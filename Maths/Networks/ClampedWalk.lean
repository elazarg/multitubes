/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.ClampedMobius

/-!
# A single clamp for a clamped Möbius walk

The walk map of a clamped Möbius network is the unclamped walk map followed by a single clamp.
Its endpoints are the clamped walk map's values at `0` and `∞`. The formula holds for every
choice of clamp endpoints, since a clamp whose lower endpoint exceeds its upper endpoint is
constant.

## Main results

* `Maths.Transport.clampedMobius_walkMap_eq_inf_sup`: the walk map as a single clamp of the
  unclamped walk map.
* `Maths.Transport.clampedMobius_walkMap_zero_le_top`: the resulting clamp endpoints are ordered.
-/

@[expose] public section

namespace Maths.Transport

open scoped ENNReal

variable {V E : Type*} {G : EdgeGraph V E} {M : E → Matrix (Fin 2) (Fin 2) ℝ}
  {low high : E → ℝ≥0∞} {start finish : V}

private theorem clamp_clamp {α : Type*} [LinearOrder α] (lo hi lo' hi' z : α) :
    min hi (max lo (min hi' (max lo' z))) =
      min (min hi (max lo hi')) (max (min hi (max lo lo')) z) := by
  rw [max_min_distrib_left, ← max_assoc, ← min_assoc, max_min_distrib_right, ← min_assoc,
    min_eq_left (le_trans (min_le_left _ _) (le_max_left hi z))]

/-- A clamped Möbius walk map is the unclamped walk map clamped between the values of the
clamped walk map at zero and infinity. -/
theorem clampedMobius_walkMap_eq_inf_sup (walk : G.Walk start finish) (x : ℝ≥0∞) :
    (clampedMobius G M low high).walkMap walk x =
      (clampedMobius G M low high).walkMap walk ⊤ ⊓
        ((clampedMobius G M low high).walkMap walk 0 ⊔
          (ofMobius G M).ennrealExtension.walkMap walk x) := by
  induction walk with
  | nil =>
    change x = (⊤ : ℝ≥0∞) ⊓ ((⊥ : ℝ≥0∞) ⊔ x)
    rw [bot_sup_eq, top_inf_eq]
  | concat edge walk ih =>
    simp only [walkMap_concat, clampedMobius_edgeMap]
    rw [ih, (isMonotone_ennrealExtension (ofMobius G M) edge).map_inf,
      (isMonotone_ennrealExtension (ofMobius G M) edge).map_sup]
    exact clamp_clamp _ _ _ _ _

/-- The zero and infinity values of a clamped Möbius walk are ordered. -/
theorem clampedMobius_walkMap_zero_le_top (walk : G.Walk start finish) :
    (clampedMobius G M low high).walkMap walk 0 ≤ (clampedMobius G M low high).walkMap walk ⊤ :=
  isMonotone_clampedMobius.walkMap walk le_top

end Maths.Transport
