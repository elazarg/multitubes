/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.ClampedMobius

/-!
# Min-coupled subhomogeneous networks

A *min-coupled network* on `[0, ∞]` with upper data `u` has the equations
`x_w = u_w ⊓ ⨅_{e : v → w} E_e (x_v)`, and its greatest fixed point `x̄` is the reciprocal of the
least lax majorant `x̂*` of the reciprocal transport `z ↦ (E_e z⁻¹)⁻¹` above `u⁻¹`
(`Maths.Transport.gfp_minMaxBellmanOrderHom_min`).  Reciprocal conjugation keeps edge maps
nondecreasing and continuous, and it keeps them subhomogeneous
(`Maths.Subhomogeneous.IsSubhomogeneous.reciprocal`): for finite `c ≥ 1`, `f y ≤ c f (c⁻¹ y)`
inverts to the inequality for the conjugate.  So the threshold theory of
`Maths.Networks.SubhomogeneousNetwork` transfers to min-coupled networks of nondecreasing,
continuous, subhomogeneous maps, among them the clamped Möbius maps
`y ↦ K ⊓ (L ⊔ T y)` (`Maths.Transport.clampedMobius`), with every vertex minimizing.

**The finite set.**  The vertices where `x̄` is finite are those where `x̂*` is positive, which by
the positivity reduction form the least *finiteness-closed* set
(`Maths.Transport.IsFinitenessClosed`, `Maths.Transport.isLeast_setOf_gfp_lt_top`): a set
containing every vertex with finite upper data and the target of every edge with `E_e ∞ < ∞`, and
closed along every edge whose map is finite at every finite input.  Its complement, the vertices
with `x̄ = ∞`, is therefore the largest set `J` of vertices with infinite upper data such that
every edge into `J` has `E_e ∞ = ∞` and starts in `J` unless its map takes the value `∞` at some
finite input.  For a clamped Möbius map `K ⊓ (L ⊔ T)` the map is finite at every finite input
unless `K = L = ∞` (`Maths.Transport.forall_clampedMobius_edgeMap_lt_top_iff`), and
`E_e ∞ = ∞` exactly when `K = ∞` and `L = ∞` or `T ∞ = ∞`
(`Maths.Transport.clampedMobius_edgeMap_top_lt_top_iff`).

**The lasso formula.**  Single-lasso generation transfers through the reciprocal: walk maps
conjugate (`Maths.Transport.reciprocal_walkMap`), and the reciprocal of the threshold of a
conjugated holonomy `h` is its *upper threshold* `sup {t < ∞ | t ≤ h t}`
(`Maths.Subhomogeneous.upperThreshold`, `Maths.Subhomogeneous.inv_threshold_reciprocal`).  So
`x̄_w` is the least value `T_W (s_v)` over walks `W : v → w` visiting pairwise distinct vertices,
where the seed `s_v` is `u_v`, met, when `x̄_v` is finite, with the upper thresholds of the
holonomies of the simple cycles based at `v` (`Maths.Transport.upperThresholdSeed`,
`Maths.Transport.isLeast_upperThresholdSeed`).

**Clamps in the backward oracle.**  The requirement `z ≤ K ⊓ (L ⊔ f y)` on a clamped edge map
holds for every `y` when `z` is at most its value at `0`, for no `y` when `z` exceeds its value at
`∞`, and in between exactly when `z ≤ f y`: there the floor lies below `z` and the cap above it
(`Maths.Transport.le_inf_sup_iff_of_lt_of_le`).

## Main definitions

* `Maths.Transport.IsFinitenessClosed`: sets closed under finiteness of the greatest fixed point.
* `Maths.Transport.upperThresholdSeed`: the upper data met with the upper thresholds of simple
  cycles.

## Main results

* `Maths.Transport.reciprocal_walkMap`: walk maps of the reciprocal transport.
* `Maths.Transport.isLeast_setOf_gfp_lt_top`: **the finite set of `x̄` is the least
  finiteness-closed set**.
* `Maths.Transport.isLeast_upperThresholdSeed`: **single-lasso generation for min-coupled
  networks**.
* `Maths.Transport.le_inf_sup_iff_of_lt_of_le`: the clamped requirement in the middle range.
* `Maths.Transport.isLeast_setOf_gfp_lt_top_clampedMobius`,
  `Maths.Transport.isLeast_upperThresholdSeed_clampedMobius`,
  `Maths.Transport.forall_clampedMobius_edgeMap_lt_top_iff`, and
  `Maths.Transport.clampedMobius_edgeMap_top_lt_top_iff`: the same for clamped Möbius maps.

## Tags

min-coupled network, greatest fixed point, reciprocal, subhomogeneous map, threshold, lasso,
clamp, Möbius transformation
-/

@[expose] public section

noncomputable section

namespace Maths.Transport

open Set Subhomogeneous ConcaveCrossing
open scoped ENNReal

universe uV uE

variable {V : Type uV} {E : Type uE} {G : EdgeGraph V E} {T : Transport G fun _ : V => ℝ≥0∞}

/-- Along a walk, the reciprocal transport is the reciprocal conjugate of the transport. -/
theorem reciprocal_walkMap {start finish : V} (walk : G.Walk start finish) (z : ℝ≥0∞) :
    T.reciprocal.walkMap walk z = (T.walkMap walk z⁻¹)⁻¹ := by
  induction walk with
  | nil => simp
  | concat edge walk ih => rw [walkMap_concat, walkMap_concat, ih, reciprocal_edgeMap, inv_inv]

/-- The reciprocal of a continuous edge map is continuous. -/
theorem continuous_reciprocal_edgeMap {edge : E} (hcont : Continuous (T.edgeMap edge)) :
    Continuous (T.reciprocal.edgeMap edge) := by
  change Continuous fun z => (T.edgeMap edge z⁻¹)⁻¹
  exact continuous_inv.comp (hcont.comp continuous_inv)

/-! ### The finite set -/

variable (T) in
/-- A set of vertices is *finiteness-closed* for upper data `u` when it contains every vertex with
finite upper data and the target of every edge whose map is finite at `∞`, and contains the
target of every edge from it whose map is finite at every finite input. -/
def IsFinitenessClosed (upper : V → ℝ≥0∞) (S : Set V) : Prop :=
  (∀ vertex, upper vertex < ⊤ → vertex ∈ S) ∧ (∀ edge, T.edgeMap edge ⊤ < ⊤ → G.target edge ∈ S) ∧
    ∀ edge, G.source edge ∈ S → (∀ y, y < ⊤ → T.edgeMap edge y < ⊤) → G.target edge ∈ S

/-- Finiteness-closed sets are the positivity-closed sets of the reciprocal transport. -/
theorem isFinitenessClosed_iff (upper : V → ℝ≥0∞) (S : Set V) :
    T.IsFinitenessClosed upper S ↔ T.reciprocal.IsPositivityClosed upper⁻¹ S := by
  have h1 : ∀ vertex, (⊥ < upper⁻¹ vertex ↔ upper vertex < ⊤) := fun vertex => by
    rw [Pi.inv_apply, bot_eq_zero, ENNReal.inv_pos, lt_top_iff_ne_top]
  have h2 : ∀ edge, (⊥ < T.reciprocal.edgeMap edge ⊥ ↔ T.edgeMap edge ⊤ < ⊤) := fun edge => by
    rw [reciprocal_edgeMap, bot_eq_zero, ENNReal.inv_zero, ENNReal.inv_pos, lt_top_iff_ne_top]
  have h3 : ∀ edge, ((∀ point, ⊥ < point → ⊥ < T.reciprocal.edgeMap edge point) ↔
      ∀ y, y < ⊤ → T.edgeMap edge y < ⊤) := fun edge => by
    constructor
    · intro h y hy
      have := h y⁻¹ (by rw [bot_eq_zero, ENNReal.inv_pos]; exact hy.ne)
      rwa [reciprocal_edgeMap, inv_inv, bot_eq_zero, ENNReal.inv_pos, ← lt_top_iff_ne_top] at this
    · intro h point hpoint
      rw [reciprocal_edgeMap, bot_eq_zero, ENNReal.inv_pos, ← lt_top_iff_ne_top]
      exact h _ (ENNReal.inv_lt_top.2 hpoint)
  simp only [IsFinitenessClosed, IsPositivityClosed, h1, h2, h3]

/-- The greatest fixed point is finite exactly where the least lax majorant of the reciprocal
transport is positive. -/
theorem gfp_lt_top_iff (hmono : T.IsMonotone) (upper : V → ℝ≥0∞) (vertex : V) :
    OrderHom.gfp (T.minMaxBellmanOrderHom hmono (fun _ => False) ⊥ upper) vertex < ⊤ ↔
      0 < T.reciprocal.leastLaxMajorant upper⁻¹ vertex := by
  rw [gfp_minMaxBellmanOrderHom_min hmono, Pi.inv_apply, ENNReal.inv_lt_top]

/-- **The finite set of a min-coupled network.**  For nondecreasing, continuous, subhomogeneous
edge maps, the vertices where the greatest fixed point is finite form the least
finiteness-closed set. -/
theorem isLeast_setOf_gfp_lt_top (hmono : T.IsMonotone)
    (hcont : ∀ edge, Continuous (T.edgeMap edge))
    (hsub : ∀ edge, IsSubhomogeneous (T.edgeMap edge)) (upper : V → ℝ≥0∞) :
    IsLeast {S | T.IsFinitenessClosed upper S}
      {vertex | OrderHom.gfp (T.minMaxBellmanOrderHom hmono (fun _ => False) ⊥ upper) vertex < ⊤}
    := by
  have h := isLeast_setOf_pos_leastLaxMajorant hmono.reciprocal
    (fun edge => continuous_reciprocal_edgeMap (hcont edge)) (fun edge => (hsub edge).reciprocal)
    upper⁻¹
  have hset : {vertex | OrderHom.gfp (T.minMaxBellmanOrderHom hmono (fun _ => False) ⊥ upper)
      vertex < ⊤} = {vertex | 0 < T.reciprocal.leastLaxMajorant upper⁻¹ vertex} :=
    Set.ext fun vertex => gfp_lt_top_iff hmono upper vertex
  have hS : {S | T.IsFinitenessClosed upper S} =
      {S | T.reciprocal.IsPositivityClosed upper⁻¹ S} :=
    Set.ext fun S => isFinitenessClosed_iff upper S
  rw [hset, hS]
  exact h

/-! ### The lasso formula -/

variable (T) in
/-- The *upper threshold seed* at a vertex: the upper data, met, when the family `bar` is finite
at the vertex, with the upper thresholds of the holonomies of the simple cycles based there. -/
def upperThresholdSeed (upper bar : V → ℝ≥0∞) (vertex : V) : ℝ≥0∞ :=
  upper vertex ⊓ ⨅ (cycle : G.Walk vertex vertex) (_ : cycle.IsSimpleCycle)
    (_ : bar vertex < ⊤), upperThreshold (T.holonomy cycle)

/-- The upper threshold seed at the greatest fixed point is the reciprocal of the threshold seed
of the reciprocal transport. -/
theorem upperThresholdSeed_gfp (hmono : T.IsMonotone) (upper : V → ℝ≥0∞) (vertex : V) :
    T.upperThresholdSeed upper
        (OrderHom.gfp (T.minMaxBellmanOrderHom hmono (fun _ => False) ⊥ upper)) vertex =
      (T.reciprocal.thresholdSeed upper⁻¹ vertex)⁻¹ := by
  rw [upperThresholdSeed, thresholdSeed, ENNReal.inv_strictAnti.antitone.map_max,
    Pi.inv_apply, inv_inv]
  congr 1
  simp only [ENNReal.inv_iSup]
  refine iInf_congr fun cycle => iInf_congr fun _ => ?_
  rw [iInf_congr_Prop (gfp_lt_top_iff hmono upper vertex) fun _ => rfl]
  refine iInf_congr fun _ => ?_
  have hhol : T.reciprocal.holonomy cycle = fun z => (T.holonomy cycle z⁻¹)⁻¹ :=
    funext fun z => reciprocal_walkMap cycle z
  rw [hhol, inv_threshold_reciprocal]

/-- **Single-lasso generation for min-coupled networks.**  For nondecreasing, continuous,
subhomogeneous edge maps on finitely many vertices and edges, the greatest fixed point `x̄` at a
vertex is the least value of the upper threshold seed transported to it along a walk visiting
pairwise distinct vertices; the empty walk is allowed. -/
theorem isLeast_upperThresholdSeed [Finite V] [Finite E] (hmono : T.IsMonotone)
    (hcont : ∀ edge, Continuous (T.edgeMap edge))
    (hsub : ∀ edge, IsSubhomogeneous (T.edgeMap edge)) (upper : V → ℝ≥0∞) (vertex : V) :
    IsLeast {y | ∃ (start : V) (walk : G.Walk start vertex), walk.visited.Nodup ∧
        T.walkMap walk (T.upperThresholdSeed upper
          (OrderHom.gfp (T.minMaxBellmanOrderHom hmono (fun _ => False) ⊥ upper)) start) = y}
      (OrderHom.gfp (T.minMaxBellmanOrderHom hmono (fun _ => False) ⊥ upper) vertex) := by
  have hgfp := gfp_minMaxBellmanOrderHom_min hmono upper
  obtain ⟨⟨start, walk, hnodup, hwalk⟩, hub⟩ := isGreatest_thresholdSeed hmono.reciprocal
    (fun edge => continuous_reciprocal_edgeMap (hcont edge)) (fun edge => (hsub edge).reciprocal)
    upper⁻¹ vertex
  refine ⟨⟨start, walk, hnodup, ?_⟩, ?_⟩
  · rw [upperThresholdSeed_gfp hmono, hgfp, Pi.inv_apply, ← hwalk, reciprocal_walkMap, inv_inv]
  · rintro y ⟨v, w, hnd, rfl⟩
    rw [upperThresholdSeed_gfp hmono, hgfp, Pi.inv_apply]
    have := hub ⟨v, w, hnd, rfl⟩
    rw [reciprocal_walkMap] at this
    exact ENNReal.inv_le_iff_inv_le.1 this

/-! ### Clamps -/

/-- **The clamped requirement in the middle range.**  If `z` exceeds `K ⊓ (L ⊔ f 0)` and is at
most `K ⊓ (L ⊔ f ∞)`, then `z ≤ K ⊓ (L ⊔ f y)` exactly when `z ≤ f y`: the floor lies below `z`
and the cap above it.  For nondecreasing `f`, below the first value the requirement holds for
every `y`, and above the second for none. -/
theorem le_inf_sup_iff_of_lt_of_le {f : ℝ≥0∞ → ℝ≥0∞} {low high z : ℝ≥0∞}
    (h0 : high ⊓ (low ⊔ f 0) < z) (h1 : z ≤ high ⊓ (low ⊔ f ⊤)) (y : ℝ≥0∞) :
    z ≤ high ⊓ (low ⊔ f y) ↔ z ≤ f y := by
  have hhigh : z ≤ high := h1.trans inf_le_left
  have hlow : low < z := by
    by_contra hle
    push Not at hle
    exact (le_inf hhigh (hle.trans le_sup_left)).not_gt h0
  rw [le_inf_iff, le_sup_iff]
  constructor
  · rintro ⟨-, h | h⟩
    · exact absurd h hlow.not_ge
    · exact h
  · exact fun h => ⟨hhigh, Or.inr h⟩

variable {M : E → Matrix (Fin 2) (Fin 2) ℝ} {low high : E → ℝ≥0∞}

/-- A clamped Möbius map is finite at every finite input unless both clamp endpoints are `∞`. -/
theorem forall_clampedMobius_edgeMap_lt_top_iff (hM : ∀ edge, IsNonnegMobius (M edge))
    (edge : E) :
    (∀ y, y < ⊤ → (clampedMobius G M low high).edgeMap edge y < ⊤) ↔
      high edge < ⊤ ∨ low edge < ⊤ := by
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    have := h 0 ENNReal.zero_lt_top
    rw [clampedMobius_edgeMap, top_le_iff.1 hnot.1, top_le_iff.1 hnot.2] at this
    simp at this
  · intro h y hy
    rw [clampedMobius_edgeMap, ennrealExtension_ofMobius_edgeMap_eq_mobiusExt]
    rcases h with h | h
    · exact inf_lt_of_left_lt h
    · refine inf_lt_of_right_lt (sup_lt_iff.2 ⟨h, ?_⟩)
      rw [← ENNReal.ofReal_toReal hy.ne, mobiusExt_ofReal (hM edge) ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_lt_top

/-- A clamped Möbius map is finite at `∞` unless its cap is `∞` and its floor or its Möbius map
is `∞` there. -/
theorem clampedMobius_edgeMap_top_lt_top_iff (edge : E) :
    (clampedMobius G M low high).edgeMap edge ⊤ < ⊤ ↔
      high edge < ⊤ ∨ low edge < ⊤ ∧ mobiusExt (M edge) ⊤ < ⊤ := by
  rw [clampedMobius_edgeMap, ennrealExtension_ofMobius_edgeMap_eq_mobiusExt, inf_lt_iff,
    sup_lt_iff]

/-- **The finite set of a min-coupled clamped Möbius network.** -/
theorem isLeast_setOf_gfp_lt_top_clampedMobius (hM : ∀ edge, IsNonnegMobius (M edge))
    (upper : V → ℝ≥0∞) :
    IsLeast {S | (clampedMobius G M low high).IsFinitenessClosed upper S}
      {vertex | OrderHom.gfp ((clampedMobius G M low high).minMaxBellmanOrderHom
        isMonotone_clampedMobius (fun _ => False) ⊥ upper) vertex < ⊤} :=
  isLeast_setOf_gfp_lt_top isMonotone_clampedMobius (continuous_clampedMobius_edgeMap hM)
    (isSubhomogeneous_clampedMobius_edgeMap hM) upper

/-- **Single-lasso generation for min-coupled clamped Möbius networks.** -/
theorem isLeast_upperThresholdSeed_clampedMobius [Finite V] [Finite E]
    (hM : ∀ edge, IsNonnegMobius (M edge)) (upper : V → ℝ≥0∞) (vertex : V) :
    IsLeast {y | ∃ (start : V) (walk : G.Walk start vertex), walk.visited.Nodup ∧
        (clampedMobius G M low high).walkMap walk ((clampedMobius G M low high).upperThresholdSeed
          upper (OrderHom.gfp ((clampedMobius G M low high).minMaxBellmanOrderHom
            isMonotone_clampedMobius (fun _ => False) ⊥ upper)) start) = y}
      (OrderHom.gfp ((clampedMobius G M low high).minMaxBellmanOrderHom
        isMonotone_clampedMobius (fun _ => False) ⊥ upper) vertex) :=
  isLeast_upperThresholdSeed isMonotone_clampedMobius (continuous_clampedMobius_edgeMap hM)
    (isSubhomogeneous_clampedMobius_edgeMap hM) upper vertex

end Maths.Transport

end
