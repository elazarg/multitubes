/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.ClampedMobius
import Mathlib.Data.Set.Finite.List

/-!
# Least fixed points from closed-walk thresholds

Let `T` be a transport with fibers `[0, ∞]` whose edge maps are nondecreasing, continuous and
subhomogeneous, on `n` vertices, with lower data `lower` and least lax majorant `x*`.  At a vertex
`b`, the *closed-walk threshold* `θ_b` is the largest threshold of the holonomy of a closed walk at
`b` with at most `n` edges (`Maths.Transport.closedWalkThreshold`), and the *return map* `H_b(t)`
is the largest value that such a closed walk brings back from the level `t`, the empty walk
included (`Maths.Transport.returnMap`).

* **Return map and threshold.**  For `t > 0`, `t < H_b(t)` exactly when `t < θ_b`
  (`Maths.Transport.lt_returnMap_iff`): some closed walk raises `t` exactly when `t` lies below its
  threshold, by the threshold theorem for subhomogeneous maps.  So `θ_b` can be found by evaluating
  `H_b`, which needs only forward evaluation of the edge maps.  A rule that jumps from a positive
  level `t` with `t < H_b(t)` to the threshold of a closed walk raising `t` moves strictly up
  (`Maths.Transport.lt_threshold_of_lt_holonomy`) to a value at most `θ_b`
  (`Maths.Transport.threshold_le_closedWalkThreshold`), among finitely many thresholds
  (`Maths.Transport.finite_thresholds`), and it can stop only at a level `t ≥ θ_b`
  (`Maths.Transport.closedWalkThreshold_le_of_returnMap_le`).  So it stops, and after its first
  jump it stops exactly at `θ_b`.
* **Forward selection.**  If `x*` is positive at every vertex, `n - 1` rounds of the Bellman
  operator with the *forward seeds* `s_b = lower b ⊔ θ_b` as lower data, started at the seeds,
  give `x*` (`Maths.Transport.iterate_bellman_forwardSeed`).  Every closed-walk threshold lies
  below `x*`, since `x*` is a positive pre-fixed point of every holonomy, so the rounds stay
  below `x*`.  Simple cycles have at most `n` edges, so the seeds dominate the threshold seeds of
  single-lasso generation (`Maths.Transport.isGreatest_thresholdSeed`), which reaches `x*`
  along walks visiting pairwise distinct vertices, at most `n - 1` edges, and `k` rounds reach
  along every walk of at most `k` edges (`Maths.Transport.walkMap_le_iterate_bellman`).
  Positivity is needed: on the loop `y ↦ 2 y` with lower data `0`, `x* = 0` while `θ = ∞`.  The
  positivity reduction (`Maths.Transport.isLeast_setOf_pos_leastLaxMajorant`) supplies it.
* Clamped Möbius maps satisfy the hypotheses
  (`Maths.Transport.iterate_bellman_forwardSeed_clampedMobius`).

## Main definitions

* `Maths.Transport.closedWalkThreshold`: the largest threshold of a closed walk with at most as
  many edges as vertices.
* `Maths.Transport.returnMap`: the largest value such closed walks bring back from a level.
* `Maths.Transport.forwardSeed`: the lower data joined with the closed-walk threshold.

## Main results

* `Maths.Transport.lt_returnMap_iff`: the return map exceeds a positive level exactly below the
  closed-walk threshold.
* `Maths.Transport.lt_threshold_of_lt_holonomy`,
  `Maths.Transport.threshold_le_closedWalkThreshold`, `Maths.Transport.finite_thresholds`, and
  `Maths.Transport.closedWalkThreshold_le_of_returnMap_le`: jumps to thresholds of raising closed
  walks rise, stay below the closed-walk threshold, take finitely many values, and stop only at
  or above it.
* `Maths.Transport.closedWalkThreshold_le_leastLaxMajorant`: closed-walk thresholds lie below
  positive values of the least lax majorant.
* `Maths.Transport.walkMap_le_iterate_bellman`: `k` Bellman rounds dominate the transport of the
  lower data along every walk of at most `k` edges.
* `Maths.Transport.iterate_bellman_forwardSeed`: **forward selection**, `n - 1` rounds from the
  forward seeds give the least lax majorant.
* `Maths.Transport.iterate_bellman_forwardSeed_clampedMobius`: the same for clamped Möbius
  networks.

## Tags

closed walk, threshold, return map, forward search, Bellman–Ford, least fixed point,
subhomogeneous map, Möbius transformation
-/

@[expose] public section

noncomputable section

namespace Maths.Transport

open Subhomogeneous
open scoped ENNReal

universe uV uE

variable {V : Type uV} {E : Type uE} {G : EdgeGraph V E} {T : Transport G fun _ : V => ℝ≥0∞}

variable (T) in
/-- The closed-walk threshold at a vertex: the largest threshold of the holonomy of a closed walk
at the vertex with at most as many edges as there are vertices.  The empty walk contributes the
threshold `0` of the identity. -/
def closedWalkThreshold [Fintype V] (base : V) : ℝ≥0∞ :=
  ⨆ (cycle : G.Walk base base) (_ : cycle.length ≤ Fintype.card V), threshold (T.holonomy cycle)

variable (T) in
/-- The return map at a vertex: the largest value that a closed walk at the vertex with at most
as many edges as there are vertices brings back from the level `t`, the empty walk included. -/
def returnMap [Fintype V] (base : V) (t : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (cycle : G.Walk base base) (_ : cycle.length ≤ Fintype.card V), T.holonomy cycle t

variable (T) in
/-- The forward seed at a vertex: the lower data joined with the closed-walk threshold. -/
def forwardSeed [Fintype V] (lower : V → ℝ≥0∞) (vertex : V) : ℝ≥0∞ :=
  lower vertex ⊔ T.closedWalkThreshold vertex

/-- The return map is at least the level, by the empty walk. -/
theorem le_returnMap [Fintype V] (base : V) (t : ℝ≥0∞) : t ≤ T.returnMap base t :=
  le_iSup₂_of_le (f := fun (cycle : G.Walk base base) (_ : cycle.length ≤ Fintype.card V) =>
    T.holonomy cycle t) .nil (Nat.zero_le _) le_rfl

/-- **Return map and closed-walk threshold.**  For nondecreasing, continuous, subhomogeneous edge
maps and a positive level `t`, the return map exceeds `t` exactly when `t` lies below the
closed-walk threshold. -/
theorem lt_returnMap_iff [Fintype V] (hmono : T.IsMonotone)
    (hcont : ∀ edge, Continuous (T.edgeMap edge))
    (hsub : ∀ edge, IsSubhomogeneous (T.edgeMap edge)) {base : V} {t : ℝ≥0∞} (ht : 0 < t) :
    t < T.returnMap base t ↔ t < T.closedWalkThreshold base := by
  simp only [returnMap, closedWalkThreshold, lt_iSup_iff]
  refine exists_congr fun cycle => exists_congr fun _ => ?_
  exact (isSubhomogeneous_walkMap hmono hsub cycle).lt_apply_iff_lt_threshold
    (continuous_walkMap hcont cycle).continuousAt ht

/-- The threshold of a closed walk with at most as many edges as there are vertices is at most
the closed-walk threshold. -/
theorem threshold_le_closedWalkThreshold [Fintype V] {base : V} (cycle : G.Walk base base)
    (hcycle : cycle.length ≤ Fintype.card V) :
    threshold (T.holonomy cycle) ≤ T.closedWalkThreshold base :=
  le_iSup₂_of_le (f := fun (cycle : G.Walk base base) (_ : cycle.length ≤ Fintype.card V) =>
    threshold (T.holonomy cycle)) cycle hcycle le_rfl

/-- **The stopping rule.**  A positive level that no closed walk raises is at least the
closed-walk threshold. -/
theorem closedWalkThreshold_le_of_returnMap_le [Fintype V] (hmono : T.IsMonotone)
    (hcont : ∀ edge, Continuous (T.edgeMap edge))
    (hsub : ∀ edge, IsSubhomogeneous (T.edgeMap edge)) {base : V} {t : ℝ≥0∞} (ht : 0 < t)
    (hstop : T.returnMap base t ≤ t) : T.closedWalkThreshold base ≤ t :=
  not_lt.1 fun hlt => (lt_returnMap_iff hmono hcont hsub ht).2 hlt |>.not_ge hstop

/-- **A jump rises.**  If a closed walk raises a positive level `t`, its threshold lies strictly
above `t`. -/
theorem lt_threshold_of_lt_holonomy (hmono : T.IsMonotone)
    (hcont : ∀ edge, Continuous (T.edgeMap edge))
    (hsub : ∀ edge, IsSubhomogeneous (T.edgeMap edge)) {base : V} (cycle : G.Walk base base)
    {t : ℝ≥0∞} (ht : 0 < t) (hlt : t < T.holonomy cycle t) : t < threshold (T.holonomy cycle) :=
  ((isSubhomogeneous_walkMap hmono hsub cycle).lt_apply_iff_lt_threshold
    (continuous_walkMap hcont cycle).continuousAt ht).1 hlt

/-- On finitely many vertices and edges, the closed walks at a vertex with at most as many edges
as there are vertices have finitely many thresholds. -/
theorem finite_thresholds [Fintype V] [Finite E] (base : V) :
    {θ | ∃ cycle : G.Walk base base, cycle.length ≤ Fintype.card V ∧
      threshold (T.holonomy cycle) = θ}.Finite := by
  have := Fintype.ofFinite E
  have hS : {cycle : G.Walk base base | cycle.length ≤ Fintype.card V}.Finite := by
    refine ((List.finite_length_le E (Fintype.card V)).preimage
      fun _ _ _ _ h => EdgeGraph.Walk.ext h).subset fun cycle hcycle => ?_
    change cycle.edges.length ≤ _
    rw [EdgeGraph.Walk.edges_length]
    exact hcycle
  refine (hS.image fun cycle => threshold (T.holonomy cycle)).subset ?_
  rintro _ ⟨cycle, hcycle, rfl⟩
  exact ⟨cycle, hcycle, rfl⟩

/-- Closed-walk thresholds lie below positive values of the least lax majorant: there the least
lax majorant is a positive pre-fixed point of every holonomy. -/
theorem closedWalkThreshold_le_leastLaxMajorant [Fintype V] (hmono : T.IsMonotone)
    (lower : V → ℝ≥0∞) {base : V} (hpos : 0 < T.leastLaxMajorant lower base) :
    T.closedWalkThreshold base ≤ T.leastLaxMajorant lower base :=
  iSup₂_le fun cycle _ =>
    threshold_le hpos ((isLaxSection_leastLaxMajorant hmono lower).holonomy_le hmono cycle)

/-- The threshold seeds of single-lasso generation lie below the forward seeds: simple cycles have
at most as many edges as there are vertices. -/
theorem thresholdSeed_le_forwardSeed [Fintype V] (lower : V → ℝ≥0∞) (vertex : V) :
    T.thresholdSeed lower vertex ≤ T.forwardSeed lower vertex :=
  sup_le_sup le_rfl (iSup₂_le fun cycle hcycle => iSup_le fun _ =>
    le_iSup₂_of_le (f := fun (cycle : G.Walk vertex vertex)
      (_ : cycle.length ≤ Fintype.card V) => threshold (T.holonomy cycle))
      cycle hcycle.length_le_card le_rfl)

/-- Bellman rounds started at the lower data stay above the lower data. -/
theorem le_iterate_bellman (seed : V → ℝ≥0∞) (k : ℕ) : seed ≤ (T.bellman seed)^[k] seed := by
  induction k with
  | zero => exact le_rfl
  | succ k _ =>
      rw [Function.iterate_succ_apply']
      exact le_sup_left

/-- **Rounds cover short walks.**  For nondecreasing edge maps, `k` rounds of the Bellman operator
with lower data `seed`, started at `seed`, dominate the transport of `seed` along every walk of
at most `k` edges. -/
theorem walkMap_le_iterate_bellman (hmono : T.IsMonotone) (seed : V → ℝ≥0∞) {start finish : V}
    (walk : G.Walk start finish) {k : ℕ} (hk : walk.length ≤ k) :
    T.walkMap walk (seed start) ≤ (T.bellman seed)^[k] seed finish := by
  induction walk generalizing k with
  | nil => exact le_iterate_bellman seed k start
  | concat edge walk ih =>
      rw [EdgeGraph.Walk.length_concat] at hk
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [walkMap_concat, Function.iterate_succ_apply']
      calc T.edgeMap edge (T.walkMap walk (seed start))
          ≤ T.edgeMap edge ((T.bellman seed)^[k] seed (G.source edge)) :=
            hmono edge (ih (by omega))
        _ ≤ T.incomingSup ((T.bellman seed)^[k] seed) (G.target edge) :=
            edgeMap_le_incomingSup _ edge
        _ ≤ T.bellman seed ((T.bellman seed)^[k] seed) (G.target edge) := le_sup_right

/-- Bellman rounds from lower data below the least lax majorant stay below it. -/
theorem iterate_bellman_le_leastLaxMajorant (hmono : T.IsMonotone) (lower : V → ℝ≥0∞)
    {seed : V → ℝ≥0∞} (hseed : seed ≤ T.leastLaxMajorant lower) (k : ℕ) :
    (T.bellman seed)^[k] seed ≤ T.leastLaxMajorant lower := by
  induction k with
  | zero => exact hseed
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (hmono.monotone_bellman seed ih).trans
        (bellman_le_iff.2 ⟨hseed, isLaxSection_leastLaxMajorant hmono lower⟩)

/-- **Forward selection.**  Let the edge maps be nondecreasing, continuous and subhomogeneous, on
`n` vertices and finitely many edges, and let the least lax majorant `x*` be positive at every
vertex.  Then `n - 1` rounds of the Bellman operator with the forward seeds as lower data,
started at the forward seeds, give `x*`. -/
theorem iterate_bellman_forwardSeed [Fintype V] [Finite E] (hmono : T.IsMonotone)
    (hcont : ∀ edge, Continuous (T.edgeMap edge))
    (hsub : ∀ edge, IsSubhomogeneous (T.edgeMap edge)) (lower : V → ℝ≥0∞)
    (hpos : ∀ vertex, 0 < T.leastLaxMajorant lower vertex) :
    (T.bellman (T.forwardSeed lower))^[Fintype.card V - 1] (T.forwardSeed lower) =
      T.leastLaxMajorant lower := by
  refine le_antisymm (iterate_bellman_le_leastLaxMajorant hmono lower (fun vertex =>
    sup_le (le_leastLaxMajorant lower vertex)
      (closedWalkThreshold_le_leastLaxMajorant hmono lower (hpos vertex))) _) fun vertex => ?_
  obtain ⟨start, walk, hnodup, hwalk⟩ := (isGreatest_thresholdSeed hmono hcont hsub lower vertex).1
  have hlength : walk.length ≤ Fintype.card V - 1 := by
    have hcard := hnodup.length_le_card
    rw [EdgeGraph.Walk.length_visited] at hcard
    omega
  rw [← hwalk]
  exact (hmono.walkMap walk (thresholdSeed_le_forwardSeed lower start)).trans
    (walkMap_le_iterate_bellman hmono _ walk hlength)

/-- **Forward selection for clamped Möbius networks.**  On a clamped Möbius network with finitely
many vertices and edges whose least fixed point is positive at every vertex, `n - 1` Bellman
rounds from the forward seeds give the least fixed point. -/
theorem iterate_bellman_forwardSeed_clampedMobius [Fintype V] [Finite E]
    {M : E → Matrix (Fin 2) (Fin 2) ℝ} {low high : E → ℝ≥0∞}
    (hM : ∀ edge, ConcaveCrossing.IsNonnegMobius (M edge)) (lower : V → ℝ≥0∞)
    (hpos : ∀ vertex, 0 < (clampedMobius G M low high).leastLaxMajorant lower vertex) :
    ((clampedMobius G M low high).bellman ((clampedMobius G M low high).forwardSeed lower))^[
        Fintype.card V - 1] ((clampedMobius G M low high).forwardSeed lower) =
      (clampedMobius G M low high).leastLaxMajorant lower :=
  iterate_bellman_forwardSeed isMonotone_clampedMobius (continuous_clampedMobius_edgeMap hM)
    (isSubhomogeneous_clampedMobius_edgeMap hM) lower hpos

end Maths.Transport

end
