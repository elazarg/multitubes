/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.MobiusFixedLattice
public import Maths.Networks.ReciprocalConjugation
public import Maths.Networks.SubhomogeneousNetwork
public import Maths.Recursion.MobiusField

/-!
# Clamped Möbius networks

On an edge `e` let `T_e(y) = (a y + b) / (c y + d)` be the linear-fractional map of a
nonnegative Möbius matrix (`Maths.ConcaveCrossing.IsNonnegMobius`), extended to `[0, ∞]` by its
limit at `∞`, and clamp it to an interval: `E_e(y) = min (K_e, max (k_e, T_e(y)))` with
`k_e, K_e ∈ [0, ∞]` (`Maths.Transport.clampedMobius`).  These edge maps are nondecreasing,
continuous and subhomogeneous, so the threshold theory of
`Maths.Networks.SubhomogeneousNetwork` applies to them with no further hypothesis: the decision
theorem of backward relaxation and single-lasso generation hold for the least fixed point `x*`
of every clamped Möbius network.  Without clamps, `k_e = 0` and `K_e = ∞`, the edge maps are the
extensions `Maths.Transport.ennrealExtension` of the Möbius maps.

**Exact values.**  When the matrices, the floors and the finite clamp endpoints are rational,
every finite value of `x*` is `p + q √r` with `p, q, r` rational
(`Maths.Transport.leastLaxMajorant_clampedMobius_eq_top_or`).  By single-lasso generation `x*`
at a vertex is a walk map applied to a floor or to the threshold of the holonomy of a simple
cycle.  An edge map sends a value of `ℚ(√r)`, or `∞`, to a value of `ℚ(√r)` or to `∞`: the clamp
endpoints are rational, a rational Möbius map preserves `ℚ(√r)`, and the value at `∞` is `a / c`,
`b / d` or `∞`.  For the threshold `θ` of the holonomy `h` of a closed walk, `0 < θ < ∞`, follow
the values of `θ` along the closed walk.  If one edge outputs a clamp endpoint, the values from
there on are rational, and so is `θ = h θ`.  Otherwise every edge acts by its Möbius map at
those values, and by continuity on a neighbourhood of `θ`, where `h` is therefore the
linear-fractional map of the rational walk label `R`
(`Maths.Transport.clampedMobius_walkMap_mem_or_eventuallyEq`).  So `θ` is a root of the
fixed-point quadratic `R₁₀ x² + (R₁₁ - R₀₀) x - R₀₁` of `R`.  That quadratic is not zero: else `h`
would be the identity near `θ`, while `h t > t` for `0 < t < θ`.  Its root `θ` lies in `ℚ(√r)`
for its discriminant `r` (`Maths.MobiusField.mem_quadraticSurds_of_quadratic`).

**The extension and the reciprocal.**  The extension of a Möbius map to `[0, ∞]` depends on its
matrix alone (`Maths.Transport.mobiusExt`).  Conjugating it by `y ↦ y⁻¹` gives the extension of
the reversed matrix when `a > 0` (`Maths.Transport.inv_mobiusExt_inv`): both sides are continuous
and agree on `(0, ∞)`.  When `a = 0` the map is the constant `b / d`
(`Maths.Transport.mobiusExt_eq_of_zero`).

## Main definitions

* `Maths.Transport.clampedMobius`: the transport on `[0, ∞]` whose edge maps are clamped
  Möbius maps.
* `Maths.Transport.mobiusExt`: the extension of a Möbius map to `[0, ∞]`.

## Main results

* `Maths.Transport.isMonotone_clampedMobius`,
  `Maths.Transport.continuous_clampedMobius_edgeMap`, and
  `Maths.Transport.isSubhomogeneous_clampedMobius_edgeMap`: clamped Möbius maps are
  nondecreasing, continuous and subhomogeneous.
* `Maths.Transport.leastLaxMajorant_le_iff_clampedMobius`: the decision theorem of backward
  relaxation for clamped Möbius networks.
* `Maths.Transport.isGreatest_thresholdSeed_clampedMobius`: single-lasso generation for clamped
  Möbius networks.
* `Maths.Transport.clampedMobius_walkMap_or_eventuallyEq` and
  `Maths.Transport.clampedMobius_walkMap_mem_or_eventuallyEq`: along a walk, a value either
  passes through a clamp endpoint or follows the Möbius maps near its start.
* `Maths.Transport.threshold_isRoot_of_eventuallyEq`: where the clamps are inactive, a positive
  finite threshold is a root of the nonzero fixed-point quadratic of the walk label.
* `Maths.Transport.exists_mem_quadraticSurds_threshold_clampedMobius`: the threshold of a
  holonomy of a rational clamped Möbius network lies in some `ℚ(√r)`.
* `Maths.Transport.leastLaxMajorant_clampedMobius_eq_top_or`: **every finite value of the least
  fixed point is `p + q √r`**.
* `Maths.Transport.inv_mobiusExt_inv`, `Maths.Transport.mobiusExt_eq_of_zero` and
  `Maths.Transport.mobiusExt_one`: the reciprocal conjugate of a Möbius map, constant Möbius
  maps, and the identity.

## Tags

Möbius transformation, linear-fractional map, clamp, least fixed point, threshold, quadratic
irrationality, exact arithmetic, max-coupled network
-/

@[expose] public section

noncomputable section

namespace Maths.Transport

open Set Filter Topology ConcaveCrossing Subhomogeneous MobiusField
open scoped ENNReal

universe uV uE

variable {V : Type uV} {E : Type uE} {G : EdgeGraph V E}
  {M : E → Matrix (Fin 2) (Fin 2) ℝ} {low high : E → ℝ≥0∞}

/-- The transport on `[0, ∞]` whose edge map at `e` is the extension to `[0, ∞]` of the
linear-fractional map of `M e`, clamped to the interval from `low e` to `high e`:
`y ↦ high e ⊓ (low e ⊔ T_e y)`. -/
def clampedMobius (G : EdgeGraph V E) (M : E → Matrix (Fin 2) (Fin 2) ℝ)
    (low high : E → ℝ≥0∞) : Transport G fun _ : V => ℝ≥0∞ where
  edgeMap edge x := high edge ⊓ (low edge ⊔ (ofMobius G M).ennrealExtension.edgeMap edge x)

theorem clampedMobius_edgeMap (edge : E) (x : ℝ≥0∞) :
    (clampedMobius G M low high).edgeMap edge x =
      high edge ⊓ (low edge ⊔ (ofMobius G M).ennrealExtension.edgeMap edge x) :=
  rfl

/-- Without clamps the edge maps are the extensions of the Möbius maps. -/
theorem clampedMobius_zero_top_edgeMap (edge : E) :
    (clampedMobius G M 0 ⊤).edgeMap edge = (ofMobius G M).ennrealExtension.edgeMap edge := by
  funext x
  simp [clampedMobius_edgeMap]

/-- Clamped Möbius maps are nondecreasing. -/
theorem isMonotone_clampedMobius : (clampedMobius G M low high).IsMonotone :=
  fun edge _ _ hxy =>
    inf_le_inf_left _ (sup_le_sup_left (isMonotone_ennrealExtension _ edge hxy) _)

/-- Clamped nonnegative Möbius maps are continuous on `[0, ∞]`. -/
theorem continuous_clampedMobius_edgeMap (hM : ∀ edge, IsNonnegMobius (M edge)) (edge : E) :
    Continuous ((clampedMobius G M low high).edgeMap edge) :=
  continuous_const.inf (continuous_const.sup (continuous_ennrealExtension_ofMobius_edgeMap
    (hM edge)))

/-- The extension of a nonnegative Möbius map agrees with it on finite values. -/
theorem ennrealExtension_ofMobius_edgeMap_ofReal {edge : E} (hM : IsNonnegMobius (M edge)) {x : ℝ}
    (hx : 0 ≤ x) : (ofMobius G M).ennrealExtension.edgeMap edge (ENNReal.ofReal x) =
      ENNReal.ofReal (mobius (M edge) x) :=
  ennrealExtension_edgeMap_ofReal hM.isConcaveMonotoneSelfMap.monotoneOn hx

/-- Clamped nonnegative Möbius maps are subhomogeneous. -/
theorem isSubhomogeneous_clampedMobius_edgeMap (hM : ∀ edge, IsNonnegMobius (M edge))
    (edge : E) : IsSubhomogeneous ((clampedMobius G M low high).edgeMap edge) :=
  ((isSubhomogeneous_of_isNonnegMobius (hM edge)
    fun _ hx => ennrealExtension_ofMobius_edgeMap_ofReal (hM edge) hx).const_sup
      (low edge)).const_inf (high edge)

/-- **The decision theorem for clamped Möbius networks.**  If the least lax majorant `x*` is
positive at every vertex, then `x* finish ≤ level` exactly when backward relaxation from `level`
at `finish` by the upper adjoints of the clamped Möbius maps becomes stable before round
`card V` at a family above the lower data. -/
theorem leastLaxMajorant_le_iff_clampedMobius [Fintype V] [DecidableEq V]
    (hM : ∀ edge, IsNonnegMobius (M edge)) (lower : V → ℝ≥0∞)
    (hpos : ∀ vertex, 0 < (clampedMobius G M low high).leastLaxMajorant lower vertex)
    (finish : V) (level : ℝ≥0∞) :
    (clampedMobius G M low high).leastLaxMajorant lower finish ≤ level ↔
      ∃ rounds < Fintype.card V,
        backwardRelaxation (G := G) (Fiber := fun _ => WithBot ℝ≥0∞)
            (fun edge => upperAdjoint (WithBot.map ((clampedMobius G M low high).edgeMap edge)))
            finish level (rounds + 1) =
          backwardRelaxation (G := G) (Fiber := fun _ => WithBot ℝ≥0∞)
            (fun edge => upperAdjoint (WithBot.map ((clampedMobius G M low high).edgeMap edge)))
            finish level rounds ∧
        (fun vertex => (lower vertex : WithBot ℝ≥0∞)) ≤
          backwardRelaxation (G := G) (Fiber := fun _ => WithBot ℝ≥0∞)
            (fun edge => upperAdjoint (WithBot.map ((clampedMobius G M low high).edgeMap edge)))
            finish level rounds :=
  leastLaxMajorant_le_iff_of_isSubhomogeneous isMonotone_clampedMobius
    (continuous_clampedMobius_edgeMap hM) (isSubhomogeneous_clampedMobius_edgeMap hM) lower hpos
    finish level

/-- **Single-lasso generation for clamped Möbius networks.**  On finitely many vertices and
edges, the least lax majorant at a vertex is the greatest threshold seed transported to it along
a walk visiting pairwise distinct vertices. -/
theorem isGreatest_thresholdSeed_clampedMobius [Finite V] [Finite E]
    (hM : ∀ edge, IsNonnegMobius (M edge)) (lower : V → ℝ≥0∞) (vertex : V) :
    IsGreatest {y | ∃ (start : V) (walk : G.Walk start vertex), walk.visited.Nodup ∧
        (clampedMobius G M low high).walkMap walk
          ((clampedMobius G M low high).thresholdSeed lower start) = y}
      ((clampedMobius G M low high).leastLaxMajorant lower vertex) :=
  isGreatest_thresholdSeed isMonotone_clampedMobius (continuous_clampedMobius_edgeMap hM)
    (isSubhomogeneous_clampedMobius_edgeMap hM) lower vertex

/-! ### The extension to `[0, ∞]` without a graph -/

/-- The extension of the linear-fractional map of `M` to `[0, ∞]`: at `x`, the supremum of its
values at the finite points below `x`. -/
def mobiusExt (M : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (y : ℝ) (_ : 0 ≤ y) (_ : ENNReal.ofReal y ≤ x), ENNReal.ofReal (mobius M y)

/-- The edge maps of the extension of a Möbius transport are the extensions of the matrices. -/
theorem ennrealExtension_ofMobius_edgeMap_eq_mobiusExt (edge : E) :
    (ofMobius G M).ennrealExtension.edgeMap edge = mobiusExt (M edge) :=
  rfl

variable {N : Matrix (Fin 2) (Fin 2) ℝ}

/-- On finite values the extension is the Möbius map. -/
theorem mobiusExt_ofReal (hN : IsNonnegMobius N) {x : ℝ} (hx : 0 ≤ x) :
    mobiusExt N (ENNReal.ofReal x) = ENNReal.ofReal (mobius N x) :=
  ennrealExtension_ofMobius_edgeMap_ofReal (G := (⟨fun _ => (), fun _ => ()⟩ : EdgeGraph Unit Unit))
    (M := fun _ => N) (edge := ()) hN hx

/-- The extension of a nonnegative Möbius map is continuous. -/
theorem continuous_mobiusExt (hN : IsNonnegMobius N) : Continuous (mobiusExt N) :=
  continuous_ennrealExtension_ofMobius_edgeMap
    (G := (⟨fun _ => (), fun _ => ()⟩ : EdgeGraph Unit Unit)) (M := fun _ => N) (edge := ()) hN

/-- The value of the extension at `∞`: `a / c`, `∞` or `b / d`. -/
theorem mobiusExt_top (hN : IsNonnegMobius N) :
    mobiusExt N ⊤ =
      if N 1 0 = 0 then (if N 0 0 = 0 then ENNReal.ofReal (N 0 1 / N 1 1) else ⊤)
      else ENNReal.ofReal (N 0 0 / N 1 0) :=
  ennrealExtension_ofMobius_edgeMap_top
    (G := (⟨fun _ => (), fun _ => ()⟩ : EdgeGraph Unit Unit)) (M := fun _ => N) (edge := ()) hN

/-- The extension of the identity matrix is the identity. -/
theorem mobiusExt_one (x : ℝ≥0∞) : mobiusExt 1 x = x := by
  rcases eq_or_ne x ⊤ with rfl | hx
  · rw [mobiusExt_top IsNonnegMobius.one]
    simp
  · rw [← ENNReal.ofReal_toReal hx, mobiusExt_ofReal IsNonnegMobius.one ENNReal.toReal_nonneg,
      mobius_one]

/-- **Constant Möbius maps.**  If `a = 0`, the extension is the constant `b / d`. -/
theorem mobiusExt_eq_of_zero (hN : IsNonnegMobius N) (h00 : N 0 0 = 0) (x : ℝ≥0∞) :
    mobiusExt N x = ENNReal.ofReal (N 0 1 / N 1 1) := by
  have hdet := hN.det_nonneg'
  rw [h00, zero_mul, zero_sub, neg_nonneg] at hdet
  have hbc : N 0 1 * N 1 0 = 0 :=
    le_antisymm hdet (mul_nonneg hN.nonneg_01 hN.nonneg_10)
  rcases eq_or_ne x ⊤ with rfl | hx
  · rw [mobiusExt_top hN]
    split_ifs with h10
    · rfl
    · have hb : N 0 1 = 0 := (mul_eq_zero.1 hbc).resolve_right h10
      rw [h00, hb, zero_div, zero_div]
  · rw [← ENNReal.ofReal_toReal hx, mobiusExt_ofReal hN ENNReal.toReal_nonneg]
    congr 1
    rcases mul_eq_zero.1 hbc with hb | hc
    · simp [mobius, h00, hb]
    · simp [mobius, h00, hc]

/-- **The reciprocal conjugate of a Möbius map.**  For a nonnegative Möbius matrix with `a > 0`,
`(T r⁻¹)⁻¹` is the extension of the reversed matrix `!![d, c; b, a]` at `r`, on all of
`[0, ∞]`. -/
theorem inv_mobiusExt_inv (hN : IsNonnegMobius N) (h00 : 0 < N 0 0) (r : ℝ≥0∞) :
    (mobiusExt N r⁻¹)⁻¹ = mobiusExt (reverseMatrix N) r := by
  have hdense : Dense (Set.Ioo (0 : ℝ≥0∞) ⊤) := by
    rw [dense_iff_closure_eq, closure_Ioo ENNReal.zero_ne_top, ← ENNReal.bot_eq_zero,
      Set.Icc_bot_top]
  refine congrFun (Continuous.ext_on hdense
    (continuous_inv.comp ((continuous_mobiusExt hN).comp continuous_inv))
    (continuous_mobiusExt (isNonnegMobius_reverseMatrix hN h00)) fun y hy => ?_) r
  have hytop : y ≠ ⊤ := ne_top_of_lt hy.2
  have hz : 0 < y.toReal := ENNReal.toReal_pos (ne_of_gt hy.1) hytop
  have hpos : 0 < mobius N y.toReal⁻¹ := by
    have := hN.denom_pos (inv_nonneg.2 hz.le)
    unfold mobius
    have : 0 < N 0 0 * y.toReal⁻¹ + N 0 1 :=
      add_pos_of_pos_of_nonneg (mul_pos h00 (inv_pos.2 hz)) hN.nonneg_01
    positivity
  change (mobiusExt N y⁻¹)⁻¹ = mobiusExt (reverseMatrix N) y
  rw [← ENNReal.ofReal_toReal hytop, ← ENNReal.ofReal_inv_of_pos hz,
    mobiusExt_ofReal hN (inv_nonneg.2 hz.le), ← ENNReal.ofReal_inv_of_pos hpos,
    mobiusExt_ofReal (isNonnegMobius_reverseMatrix hN h00) hz.le,
    mobius_reverseMatrix hN h00 hz]

/-! ### Rational data -/

/-- Walk labels of rational matrices are rational. -/
theorem exists_rat_walkLabel (hrat : ∀ edge i j, ∃ q : ℚ, M edge i j = q) {start finish : V}
    (walk : G.Walk start finish) (i j : Fin 2) : ∃ q : ℚ, walkLabel M walk i j = q := by
  induction walk generalizing i j with
  | nil =>
      refine ⟨if i = j then 1 else 0, ?_⟩
      rw [walkLabel_nil, Matrix.one_apply]
      split_ifs <;> simp
  | concat edge walk ih =>
      rw [walkLabel_concat, Matrix.mul_apply, Fin.sum_univ_two]
      obtain ⟨a, ha⟩ := hrat edge i 0
      obtain ⟨b, hb⟩ := hrat edge i 1
      obtain ⟨c, hc⟩ := ih 0 j
      obtain ⟨d, hd⟩ := ih 1 j
      exact ⟨a * c + b * d, by rw [ha, hb, hc, hd]; push_cast; ring⟩

/-- The real part of an extended real whose real part is rational lies in every `ℚ(√r)`. -/
theorem toReal_mem_quadraticSurds_of_rat {x : ℝ≥0∞} (hx : ∃ q : ℚ, x.toReal = q) (r : ℚ) :
    x.toReal ∈ quadraticSurds r := by
  obtain ⟨q, hq⟩ := hx
  exact hq ▸ ratCast_mem_quadraticSurds r q

variable (hM : ∀ edge, IsNonnegMobius (M edge)) (hrat : ∀ edge i j, ∃ q : ℚ, M edge i j = q)
  (hlow : ∀ edge, ∃ q : ℚ, (low edge).toReal = q) (hhigh : ∀ edge, ∃ q : ℚ, (high edge).toReal = q)

include hM hrat in
/-- An extended Möbius edge map with rational matrix sends `∞` or a value of `ℚ(√r)` to `∞` or a
value of `ℚ(√r)`; the real part of `∞` is `0`. -/
theorem toReal_ennrealExtension_ofMobius_edgeMap_mem {r : ℚ} (edge : E) {x : ℝ≥0∞}
    (hx : x.toReal ∈ quadraticSurds r) :
    ((ofMobius G M).ennrealExtension.edgeMap edge x).toReal ∈ quadraticSurds r := by
  have hmem : ∀ i j, M edge i j ∈ quadraticSurds r := fun i j => by
    obtain ⟨q, hq⟩ := hrat edge i j
    exact hq ▸ ratCast_mem_quadraticSurds r q
  rcases eq_or_ne x ⊤ with rfl | hxtop
  · rw [ennrealExtension_ofMobius_edgeMap_top (hM edge)]
    split_ifs
    · rw [ENNReal.toReal_ofReal (div_nonneg (hM edge).nonneg_01 (hM edge).pos_11.le)]
      exact div_mem (hmem 0 1) (hmem 1 1)
    · exact zero_mem _
    · rw [ENNReal.toReal_ofReal (div_nonneg (hM edge).nonneg_00 (hM edge).nonneg_10)]
      exact div_mem (hmem 0 0) (hmem 1 0)
  · rw [← ENNReal.ofReal_toReal hxtop,
      ennrealExtension_ofMobius_edgeMap_ofReal (hM edge) ENNReal.toReal_nonneg,
      ENNReal.toReal_ofReal ((hM edge).mapsTo (mem_Ici.2 ENNReal.toReal_nonneg))]
    exact mobius_mem_quadraticSurds (hrat edge) hx

include hM hrat hlow hhigh in
/-- A clamped Möbius edge map with rational data sends `∞` or a value of `ℚ(√r)` to `∞` or a
value of `ℚ(√r)`. -/
theorem toReal_clampedMobius_edgeMap_mem {r : ℚ} (edge : E) {x : ℝ≥0∞}
    (hx : x.toReal ∈ quadraticSurds r) :
    ((clampedMobius G M low high).edgeMap edge x).toReal ∈ quadraticSurds r := by
  rw [clampedMobius_edgeMap]
  set y := (ofMobius G M).ennrealExtension.edgeMap edge x
  have hy : y.toReal ∈ quadraticSurds r :=
    toReal_ennrealExtension_ofMobius_edgeMap_mem hM hrat edge hx
  have hjoin : (low edge ⊔ y).toReal ∈ quadraticSurds r := by
    rcases le_total (low edge) y with h | h
    · rwa [sup_eq_right.2 h]
    · rw [sup_eq_left.2 h]
      exact toReal_mem_quadraticSurds_of_rat (hlow edge) r
  rcases le_total (high edge) (low edge ⊔ y) with h | h
  · rw [inf_eq_left.2 h]
    exact toReal_mem_quadraticSurds_of_rat (hhigh edge) r
  · rwa [inf_eq_right.2 h]

include hM hrat hlow hhigh in
/-- Walk maps of clamped Möbius networks with rational data send `∞` or a value of `ℚ(√r)` to
`∞` or a value of `ℚ(√r)`. -/
theorem toReal_clampedMobius_walkMap_mem {r : ℚ} {start finish : V}
    (walk : G.Walk start finish) {x : ℝ≥0∞} (hx : x.toReal ∈ quadraticSurds r) :
    ((clampedMobius G M low high).walkMap walk x).toReal ∈ quadraticSurds r := by
  induction walk with
  | nil => exact hx
  | concat edge walk ih =>
      rw [walkMap_concat]
      exact toReal_clampedMobius_edgeMap_mem hM hrat hlow hhigh edge ih

include hM in
/-- **A value passes through a clamp endpoint or follows the Möbius maps.**  Let `P k` be a
property of values that holds for every clamp endpoint at `k + 1` and passes from `x` at `k` to
the image of `x` under an edge map at `k + 1`.  Along a walk of length `k`, `P k` holds for the
image of `x`, or else the clamped walk map agrees near `x` with the walk map of the unclamped
extensions. -/
theorem clampedMobius_walkMap_or_eventuallyEq (P : ℕ → ℝ≥0∞ → Prop)
    (hlowP : ∀ edge k, P (k + 1) (low edge)) (hhighP : ∀ edge k, P (k + 1) (high edge))
    (hstep : ∀ edge k x, P k x → P (k + 1) ((clampedMobius G M low high).edgeMap edge x))
    {start finish : V} (walk : G.Walk start finish) (x : ℝ≥0∞) :
    P walk.length ((clampedMobius G M low high).walkMap walk x) ∨
      (clampedMobius G M low high).walkMap walk =ᶠ[𝓝 x]
        (ofMobius G M).ennrealExtension.walkMap walk := by
  induction walk with
  | nil => exact Or.inr (Filter.Eventually.of_forall fun _ => rfl)
  | concat edge walk ih =>
      rcases ih with hA | hB
      · left
        rw [walkMap_concat, EdgeGraph.Walk.length_concat]
        exact hstep edge _ _ hA
      set U := (ofMobius G M).ennrealExtension
      have hx0 : (clampedMobius G M low high).walkMap walk x = U.walkMap walk x :=
        hB.eq_of_nhds
      set z := U.edgeMap edge (U.walkMap walk x) with hz
      by_cases hbind : (clampedMobius G M low high).edgeMap edge (U.walkMap walk x) = low edge ∨
          (clampedMobius G M low high).edgeMap edge (U.walkMap walk x) = high edge
      · left
        rw [walkMap_concat, hx0, EdgeGraph.Walk.length_concat]
        rcases hbind with h | h <;> rw [h]
        · exact hlowP edge _
        · exact hhighP edge _
      right
      push Not at hbind
      rw [clampedMobius_edgeMap, ← hz] at hbind
      have hlz : low edge < z := by
        by_contra hle
        push Not at hle
        rw [sup_eq_left.2 hle] at hbind
        rcases le_total (high edge) (low edge) with h | h
        · exact hbind.2 (inf_eq_left.2 h)
        · exact hbind.1 (inf_eq_right.2 h)
      have hzh : z < high edge := by
        by_contra hle
        push Not at hle
        exact hbind.2 (inf_eq_left.2 (hle.trans le_sup_right))
      have hcontU : ∀ e, Continuous (U.edgeMap e) := fun e =>
        continuous_ennrealExtension_ofMobius_edgeMap (hM e)
      have hφ : ContinuousAt (fun w => U.edgeMap edge (U.walkMap walk w)) x :=
        ((hcontU edge).comp (continuous_walkMap hcontU walk)).continuousAt
      filter_upwards [hB, hφ.eventually (Ioi_mem_nhds hlz), hφ.eventually (Iio_mem_nhds hzh)]
        with w hw h1 h2
      rw [walkMap_concat, walkMap_concat, hw, clampedMobius_edgeMap, sup_eq_right.2 (le_of_lt h1),
        inf_eq_right.2 (le_of_lt h2)]

include hM hrat hlow hhigh in
/-- **A value passes through a clamp endpoint or follows the Möbius maps, with rational data.**
Along a walk of a clamped Möbius network with rational data, the image of `x` is `∞` or
rational, or else the clamped walk map agrees near `x` with the walk map of the unclamped
extensions. -/
theorem clampedMobius_walkMap_mem_or_eventuallyEq {start finish : V}
    (walk : G.Walk start finish) (x : ℝ≥0∞) :
    ((clampedMobius G M low high).walkMap walk x).toReal ∈ quadraticSurds 0 ∨
      (clampedMobius G M low high).walkMap walk =ᶠ[𝓝 x]
        (ofMobius G M).ennrealExtension.walkMap walk :=
  clampedMobius_walkMap_or_eventuallyEq hM (fun _ y => y.toReal ∈ quadraticSurds 0)
    (fun edge _ => toReal_mem_quadraticSurds_of_rat (hlow edge) 0)
    (fun edge _ => toReal_mem_quadraticSurds_of_rat (hhigh edge) 0)
    (fun edge _ _ h => toReal_clampedMobius_edgeMap_mem hM hrat hlow hhigh edge h) walk x

include hM in
/-- **A threshold where the clamps are inactive is a root of the fixed-point quadratic.**  If the
clamped holonomy of a closed walk agrees near its positive finite threshold `θ` with the
unclamped one, then `θ` is a root of `R₁₀ x² + (R₁₁ - R₀₀) x - R₀₁` for the walk label `R`, and
that quadratic is not zero: otherwise the holonomy would be the identity near `θ`, while it raises
every level below `θ`. -/
theorem threshold_isRoot_of_eventuallyEq {base : V} (cycle : G.Walk base base)
    (h0 : 0 < threshold ((clampedMobius G M low high).holonomy cycle))
    (htop : threshold ((clampedMobius G M low high).holonomy cycle) ≠ ⊤)
    (hB : (clampedMobius G M low high).walkMap cycle
      =ᶠ[𝓝 (threshold ((clampedMobius G M low high).holonomy cycle))]
        (ofMobius G M).ennrealExtension.walkMap cycle) :
    InverseCoordinate.projectiveFixedPolynomial (walkLabel M cycle)
        (threshold ((clampedMobius G M low high).holonomy cycle)).toReal = 0 ∧
      (walkLabel M cycle 1 0 ≠ 0 ∨ walkLabel M cycle 1 1 ≠ walkLabel M cycle 0 0 ∨
        walkLabel M cycle 0 1 ≠ 0) := by
  set T := clampedMobius G M low high
  set U := (ofMobius G M).ennrealExtension
  set θ := threshold (T.holonomy cycle) with hθ
  have hcont : Continuous (T.holonomy cycle) :=
    continuous_walkMap (continuous_clampedMobius_edgeMap hM) cycle
  have hsub : IsSubhomogeneous (T.holonomy cycle) :=
    isSubhomogeneous_walkMap isMonotone_clampedMobius (isSubhomogeneous_clampedMobius_edgeMap hM)
      cycle
  have hfix : T.holonomy cycle θ = θ := hsub.apply_threshold hcont.continuousAt h0
  set R := walkLabel M cycle
  have hR : IsNonnegMobius R := isNonnegMobius_walkLabel hM cycle
  have hconc : IsConcaveOnFinite U (ofMobius G M) :=
    isConcaveOnFinite_ennrealExtension fun edge => (hM edge).isConcaveMonotoneSelfMap
  have hU : ∀ t : ℝ, 0 ≤ t → U.walkMap cycle (ENNReal.ofReal t) = ENNReal.ofReal (mobius R t) :=
    fun t ht => by rw [hconc.walkMap_ofReal cycle ht, walkMap_ofMobius hM cycle ht]
  set t := θ.toReal with ht
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  have hθt : θ = ENNReal.ofReal t := (ENNReal.ofReal_toReal htop).symm
  have hmob : mobius R t = t := by
    have h1 : T.holonomy cycle θ = U.walkMap cycle θ := hB.eq_of_nhds
    rw [hfix, hθt, hU t ht0] at h1
    exact ((ENNReal.ofReal_eq_ofReal_iff (hR.mapsTo (mem_Ici.2 ht0)) ht0).1 h1.symm)
  refine ⟨(InverseCoordinate.projectiveStep_eq_self_iff (hR.denom_pos ht0).ne').1 hmob, ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨h10, h11, h01⟩ := hnot
  have hid : ∀ s : ℝ, mobius R s = s := fun s => by
    rw [mobius, h10, h01, ← h11, zero_mul, zero_add, add_zero]
    exact mul_div_cancel_left₀ s hR.pos_11.ne'
  have hev : ∀ᶠ w in 𝓝 θ, T.holonomy cycle w = w := by
    filter_upwards [hB, ENNReal.isOpen_ne_top.mem_nhds htop] with w hw hwtop
    rw [holonomy, hw, ← ENNReal.ofReal_toReal hwtop, hU _ ENNReal.toReal_nonneg, hid]
  have : (𝓝[<] θ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0⟩
  have hev' : ∀ᶠ w in 𝓝[<] θ, T.holonomy cycle w = w := nhdsWithin_le_nhds hev
  obtain ⟨w, hw, hw0, hwθ⟩ := (hev'.and (Ioo_mem_nhdsLT h0)).exists
  have hlt := lt_apply_of_lt_threshold hw0 hwθ
  rw [hw] at hlt
  exact lt_irrefl _ hlt

include hM hrat hlow hhigh in
/-- **Thresholds of rational clamped Möbius networks.**  The threshold of the holonomy of a closed
walk lies in some `ℚ(√r)`, or is `∞`. -/
theorem exists_mem_quadraticSurds_threshold_clampedMobius {base : V} (cycle : G.Walk base base) :
    ∃ r : ℚ, (threshold ((clampedMobius G M low high).holonomy cycle)).toReal ∈
      quadraticSurds r := by
  set T := clampedMobius G M low high
  set θ := threshold (T.holonomy cycle) with hθ
  rcases eq_or_ne θ 0 with h0 | h0
  · exact ⟨0, by rw [h0, ENNReal.toReal_zero]; exact zero_mem _⟩
  rcases eq_or_ne θ ⊤ with htop | htop
  · exact ⟨0, by rw [htop, ENNReal.toReal_top]; exact zero_mem _⟩
  have hθpos : 0 < θ := pos_iff_ne_zero.2 h0
  have hcont : Continuous (T.holonomy cycle) :=
    continuous_walkMap (continuous_clampedMobius_edgeMap hM) cycle
  have hsub : IsSubhomogeneous (T.holonomy cycle) :=
    isSubhomogeneous_walkMap isMonotone_clampedMobius (isSubhomogeneous_clampedMobius_edgeMap hM)
      cycle
  have hfix : T.holonomy cycle θ = θ := hsub.apply_threshold hcont.continuousAt hθpos
  rcases clampedMobius_walkMap_mem_or_eventuallyEq hM hrat hlow hhigh cycle θ with hA | hB
  · exact ⟨0, by rw [← hfix]; exact hA⟩
  obtain ⟨hpoly, hnondeg⟩ := threshold_isRoot_of_eventuallyEq hM cycle hθpos htop hB
  set R := walkLabel M cycle
  obtain ⟨a, ha⟩ : ∃ q : ℚ, R 1 0 = q := exists_rat_walkLabel hrat cycle 1 0
  obtain ⟨d, hd⟩ : ∃ q : ℚ, R 1 1 = q := exists_rat_walkLabel hrat cycle 1 1
  obtain ⟨a', ha'⟩ : ∃ q : ℚ, R 0 0 = q := exists_rat_walkLabel hrat cycle 0 0
  obtain ⟨b, hb⟩ : ∃ q : ℚ, R 0 1 = q := exists_rat_walkLabel hrat cycle 0 1
  refine ⟨_, mem_quadraticSurds_of_quadratic (a := a) (b := d - a') (c := -b) ?_ ?_⟩
  · rcases hnondeg with h | h | h
    · exact Or.inl fun h' => h (by rw [ha, h', Rat.cast_zero])
    · exact Or.inr (Or.inl fun h' => h (by rw [hd, ha', sub_eq_zero.1 h']))
    · exact Or.inr (Or.inr fun h' => h (by rw [hb, neg_eq_zero.1 h', Rat.cast_zero]))
  · rw [InverseCoordinate.projectiveFixedPolynomial, ha, hd, ha', hb] at hpoly
    push_cast
    linear_combination hpoly

include hM hrat hlow hhigh in
/-- **Finite values of rational clamped Möbius networks are `p + q √r`.**  Let the matrices,
the lower data and the finite clamp endpoints be rational, on finitely many vertices and edges.
Every value of the least lax majorant is `∞` or `p + q √r` with `p, q, r` rational. -/
theorem leastLaxMajorant_clampedMobius_eq_top_or [Finite V] [Finite E] (lower : V → ℝ≥0∞)
    (hlower : ∀ vertex, ∃ q : ℚ, (lower vertex).toReal = q) (vertex : V) :
    (clampedMobius G M low high).leastLaxMajorant lower vertex = ⊤ ∨
      ∃ p q r : ℚ, (clampedMobius G M low high).leastLaxMajorant lower vertex =
        ENNReal.ofReal (p + q * √(r : ℝ)) := by
  set T := clampedMobius G M low high
  obtain ⟨start, walk, -, hwalk⟩ := (isGreatest_thresholdSeed_clampedMobius hM lower vertex).1
  have hseed : ∃ r : ℚ, (T.thresholdSeed lower start).toReal ∈ quadraticSurds r := by
    rcases thresholdSeed_eq_or_exists (T := T) lower start with hs | ⟨cycle, -, -, hs⟩
    · exact ⟨0, hs ▸ toReal_mem_quadraticSurds_of_rat (hlower start) 0⟩
    · rw [hs]
      exact exists_mem_quadraticSurds_threshold_clampedMobius hM hrat hlow hhigh cycle
  obtain ⟨r, hr⟩ := hseed
  have hmem := toReal_clampedMobius_walkMap_mem hM hrat hlow hhigh walk hr
  rw [hwalk] at hmem
  rcases eq_or_ne (T.leastLaxMajorant lower vertex) ⊤ with htop | hne
  · exact Or.inl htop
  · obtain ⟨p, q, hpq⟩ := hmem
    exact Or.inr ⟨p, q, r, by rw [← hpq, ENNReal.ofReal_toReal hne]⟩

end Maths.Transport

end
