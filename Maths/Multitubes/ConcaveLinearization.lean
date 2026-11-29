/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.Linearization
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Rates of convergence at fixed points of concave networks

Let `T` be a transport with fibers `[0, ∞]`, concave on finite values, on finitely many vertices
and edges, with Bellman operator `B = T.bellman lower`, and let `y` be a finite fixed point with
zero set `Z = {v | y v = 0}`.  The rate at which orbits near `y` approach it is read off the
slopes at zero of the edge maps inside `Z` and the left derivatives on the support of `y`.

* **Slope at zero one.**  If a nonempty closed walk inside `Z` has a real holonomy `h` with slope
  at zero at least `1`, then `y` is not exponentially stable: for every `ρ' < 1` the holonomy lies
  above `t ↦ ρ' * t` near `0`, so a perturbation `δ` at the base still has size `ρ' ^ k * δ` after
  `k` turns.  With every slope at zero inside `Z` at most `1` and one equal to `1`, `y` is
  asymptotically stable but not exponentially stable: the degenerate class.
* **Exponential stability.**  If every nonempty closed walk inside `Z` has product of the slopes
  at zero of its edge maps below `1`, every edge from `Z` into the support and every edge inside
  `Z` of infinite slope at zero is Hölder at `0`, and every nonempty tight closed walk through
  positive values has product of left derivatives below `1`, then `y` is exponentially stable.
  The edges from the support into `Z` vanish at finite values, so deviations on `Z` are
  governed by the edges inside `Z`.  There, along closed walks, the slopes at zero are finite and
  give a contractive gauge, while an edge of infinite slope at zero lies on no closed walk of
  nonzero edge maps and is Hölder.  On the support, concavity puts the chords to the right of a
  point below its left derivative, so left derivatives bound deviations on both sides.

The Hölder condition is needed only at the edges from `Z` into the support and at the edges
inside `Z` of infinite slope at zero; each such edge on a walk lowers the exponent of the
geometric rate.

## Main results

* `Maths.ConcaveCrossing.exists_abs_sub_le_of_hasDerivWithinAt_Iio`: a left derivative of a concave
  nondecreasing map bounds its local Lipschitz constant on both sides.
* `Maths.Transport.IsConcaveOnFinite.eventually_edgeMap_mem_Icc_of_holder` and
  `Maths.Transport.IsConcaveOnFinite.continuousWithinAt_of_holder`: Hölder bounds at `0`.
* `Maths.Transport.IsConcaveOnFinite.not_isExponentiallyStable_bellman`: **no exponential
  stability** at a zero-set closed walk of slope at zero at least `1`.
* `Maths.Transport.IsConcaveOnFinite.isAsymptoticallyStable_and_not_isExponentiallyStable_bellman`:
  **the degenerate class**, asymptotically but not exponentially stable.
* `Maths.Transport.IsConcaveOnFinite.isExponentiallyStable_bellman_of_walkProd_slopeAtZero_lt_one`:
  **exponential stability from the zero set**.

## Implementation notes

The product of the slopes at zero along a closed walk is taken in `[0, ∞]`, where `0 * ∞ = 0`;
for edge maps fixing `0` it is the slope at zero of the real holonomy.  The left derivative at a
positive value is `derivWithin f (Iio p) p`, which exists for a concave map.  No continuity of the
real edge maps is assumed: concavity gives it at positive values and the Hölder bounds at `0`.
Without the Hölder condition the exponential bound fails.  Take a loop `t ↦ t / 2` at `u` and an
edge from `u` to `v` with an edge map equal to `t ↦ 1 / log (1 / t)` near `0`, lower data `0`, and
the fixed point `0`.  The closed walks inside its zero set are the turns of the loop, of slope at
zero at most `1 / 2`, yet a perturbation `δ` at `u` gives the value
`1 / (t * log 2 + log (1 / δ))` at `v` after `t + 1` steps.

## Tags

exponential stability, rate of convergence, slope at zero, Hölder continuity, left derivative,
degenerate fixed point, concave map, Bellman operator, max-coupled network
-/

@[expose] public section

noncomputable section

namespace Maths

open Set Filter Topology
open scoped ENNReal

/-! ### One-sided bounds for concave maps -/

namespace ConcaveCrossing

/-- At a positive point, a left derivative of a map nondecreasing on `[0, ∞)` is nonnegative. -/
private theorem nonneg_of_hasDerivWithinAt_Iio {f : ℝ → ℝ} (hmono : MonotoneOn f (Ici 0))
    {p f' : ℝ} (hp : 0 < p) (hd : HasDerivWithinAt f f' (Iio p) p) : 0 ≤ f' := by
  refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).1 hd) ?_
  filter_upwards [Ioo_mem_nhdsLT hp] with z hz
  rw [slope_def_field]
  exact div_nonneg_of_nonpos
    (sub_nonpos.2 (hmono (mem_Ici.2 hz.1.le) (mem_Ici.2 hp.le) hz.2.le)) (sub_nonpos.2 hz.2.le)

/-- **Two-sided bound from a left derivative.**  At a positive point `p`, a left derivative `f'`
of a map `f` concave and nondecreasing on `[0, ∞)` bounds its local Lipschitz constant: for
`k > f'` the map moves by at most `k * |z - p|` at the points `z ≥ 0` near `p`.  To the left of
`p` this is the left derivative; to the right, concavity puts the chords from `p` below it. -/
theorem exists_abs_sub_le_of_hasDerivWithinAt_Iio {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ici 0) f)
    (hmono : MonotoneOn f (Ici 0)) {p f' k : ℝ} (hp : 0 < p)
    (hd : HasDerivWithinAt f f' (Iio p) p) (hk : f' < k) :
    ∃ δ > 0, ∀ z, 0 ≤ z → |z - p| < δ → |f z - f p| ≤ k * |z - p| := by
  have hf' := nonneg_of_hasDerivWithinAt_Iio hmono hp hd
  obtain ⟨δ, hδ, hleft⟩ :=
    exists_abs_sub_le_of_hasDerivWithinAt hd (by rwa [abs_of_nonneg hf'])
  have hright : ∀ z, p < z → f z - f p ≤ f' * (z - p) := by
    intro z hpz
    have hchord : (f z - f p) / (z - p) ≤ f' := by
      refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).1 hd) ?_
      filter_upwards [Ioo_mem_nhdsLT hp] with w hw
      rw [slope_def_field, show (f w - f p) / (w - p) = (f p - f w) / (p - w) by
        rw [← neg_sub (f p), ← neg_sub p, neg_div_neg_eq]]
      exact hf.slope_anti_adjacent (mem_Ici.2 hw.1.le) (mem_Ici.2 (hp.le.trans hpz.le)) hw.2 hpz
    rwa [div_le_iff₀ (sub_pos.2 hpz)] at hchord
  refine ⟨δ, hδ, fun z hz hzp => ?_⟩
  rcases lt_trichotomy z p with hlt | rfl | hgt
  · exact hleft z hlt hzp
  · simp
  · have hnn : 0 ≤ f z - f p := sub_nonneg.2 (hmono (mem_Ici.2 hp.le) (mem_Ici.2 hz) hgt.le)
    rw [abs_of_nonneg hnn, abs_of_pos (sub_pos.2 hgt)]
    exact (hright z hgt).trans (mul_le_mul_of_nonneg_right hk.le (sub_pos.2 hgt).le)

end ConcaveCrossing

namespace Transport

open ConcaveCrossing

universe uV uE

variable {V : Type uV} {E : Type uE} {G : EdgeGraph V E}
variable {T : Transport G fun _ : V => ℝ≥0∞} {R : Transport G fun _ : V => ℝ}

/-! ### Walks, products and slopes at zero -/

/-- Products along a walk agree for edge data agreeing on its edges. -/
private theorem walkProd_congr {M : Type*} [Monoid M] {f g : E → M} {start finish : V}
    (walk : G.Walk start finish) (h : ∀ e ∈ walk.edges, f e = g e) :
    walkProd f walk = walkProd g walk := by
  simp only [walkProd]
  congr 1
  exact List.map_congr_left h

/-- The real parts of a product in `[0, ∞]` along a walk multiply along it. -/
private theorem walkProd_toReal (g : E → ℝ≥0∞) {start finish : V} (walk : G.Walk start finish) :
    walkProd (fun e => (g e).toReal) walk = (walkProd g walk).toReal := by
  induction walk with
  | nil => simp
  | concat edge walk ih => rw [walkProd_concat, walkProd_concat, ih, ENNReal.toReal_mul]

/-- A finite product in `[0, ∞]` along a walk of nonzero factors has finite factors. -/
private theorem ne_top_of_walkProd_ne_top (g : E → ℝ≥0∞) {start finish : V}
    (walk : G.Walk start finish) (hprod : walkProd g walk ≠ ⊤)
    (hzero : ∀ e ∈ walk.edges, g e ≠ 0) : ∀ e ∈ walk.edges, g e ≠ ⊤ := by
  induction walk with
  | nil => simp
  | concat edge walk ih =>
      have hmem : ∀ e ∈ walk.edges, e ∈ (walk.concat edge).edges := fun e he => by
        rw [EdgeGraph.Walk.edges_concat]
        exact List.mem_append_left _ he
      have hlast : edge ∈ (walk.concat edge).edges := by
        rw [EdgeGraph.Walk.edges_concat]
        exact List.mem_append_right _ (List.mem_singleton_self _)
      have hne : walkProd g walk ≠ 0 := by
        simp only [walkProd]
        refine List.prod_ne_zero fun h => ?_
        obtain ⟨e, he, he0⟩ := List.mem_map.1 h
        exact hzero e (hmem e he) he0
      rw [walkProd_concat] at hprod
      have hwalk : walkProd g walk ≠ ⊤ := fun h =>
        hprod (by rw [h, ENNReal.top_mul (hzero _ hlast)])
      intro e he
      rw [EdgeGraph.Walk.edges_concat, List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact ih hwalk (fun e he => hzero e (hmem e he)) e he
      · exact fun h => hprod (by rw [h, ENNReal.mul_top hne])

/-- Along a walk whose edges pull vanishing target values back to vanishing source values, a
vanishing finish value forces vanishing values at both ends of every edge. -/
private theorem forall_eq_zero_of_walk {y : V → ℝ≥0∞} {S : E → Prop}
    (hS : ∀ e, S e → y (G.target e) = 0 → y (G.source e) = 0) {start finish : V}
    (walk : G.Walk start finish) (hwalk : ∀ e ∈ walk.edges, S e) (hfinish : y finish = 0) :
    ∀ e ∈ walk.edges, y (G.source e) = 0 ∧ y (G.target e) = 0 := by
  induction walk with
  | nil => simp
  | concat edge walk ih =>
      have hmem : ∀ e ∈ walk.edges, e ∈ (walk.concat edge).edges := fun e he => by
        rw [EdgeGraph.Walk.edges_concat]
        exact List.mem_append_left _ he
      have hlast : edge ∈ (walk.concat edge).edges := by
        rw [EdgeGraph.Walk.edges_concat]
        exact List.mem_append_right _ (List.mem_singleton_self _)
      have hsrc : y (G.source edge) = 0 := hS edge (hwalk edge hlast) hfinish
      intro e he
      rw [EdgeGraph.Walk.edges_concat, List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact ih (fun e he => hwalk e (hmem e he)) hsrc e he
      · exact ⟨hsrc, hfinish⟩

/-- Along a walk whose edges pull vanishing target values back to vanishing source values, a
positive start value keeps every value along the walk positive. -/
private theorem forall_ne_zero_of_walk {y : V → ℝ≥0∞} {S : E → Prop}
    (hS : ∀ e, S e → y (G.target e) = 0 → y (G.source e) = 0) {start finish : V}
    (walk : G.Walk start finish) (hwalk : ∀ e ∈ walk.edges, S e) (hstart : y start ≠ 0) :
    y finish ≠ 0 ∧ ∀ e ∈ walk.edges, y (G.source e) ≠ 0 := by
  induction walk with
  | nil => exact ⟨hstart, by simp⟩
  | concat edge walk ih =>
      have hmem : ∀ e ∈ walk.edges, e ∈ (walk.concat edge).edges := fun e he => by
        rw [EdgeGraph.Walk.edges_concat]
        exact List.mem_append_left _ he
      have hlast : edge ∈ (walk.concat edge).edges := by
        rw [EdgeGraph.Walk.edges_concat]
        exact List.mem_append_right _ (List.mem_singleton_self _)
      obtain ⟨hsrc, hall⟩ := ih fun e he => hwalk e (hmem e he)
      refine ⟨fun h => hsrc (hS edge (hwalk edge hlast) h), fun e he => ?_⟩
      rw [EdgeGraph.Walk.edges_concat, List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact hall e he
      · exact hsrc

/-- A map with finite slope at zero lies below the line through `0` with that slope on
`(0, ∞)`. -/
private theorem apply_le_toReal_slopeAtZero_mul {f : ℝ → ℝ} (hf : slopeAtZero f ≠ ⊤) {z : ℝ}
    (hz : 0 < z) : f z ≤ (slopeAtZero f).toReal * z := by
  have h : ENNReal.ofReal (f z / z) ≤ slopeAtZero f :=
    le_iSup₂ (f := fun s (_ : 0 < s) => ENNReal.ofReal (f s / s)) z hz
  rwa [ENNReal.ofReal_le_iff_le_toReal hf, div_le_iff₀ hz] at h

namespace IsConcaveOnFinite

/-- **Hölder bounds at a vanishing value.**  If the real edge map satisfies
`f t - f 0 ≤ C * t ^ α` for small `t ≥ 0`, then for all small `s` the edge map carries `[0, s]`
into the order interval of radius `max C 0 * s ^ α` around its value at `0`. -/
theorem eventually_edgeMap_mem_Icc_of_holder (hT : IsConcaveOnFinite T R) {edge : E}
    {C α : ℝ} (hα : 0 < α)
    (hC : ∀ᶠ t in 𝓝[≥] 0, R.edgeMap edge t - R.edgeMap edge 0 ≤ C * t ^ α) :
    ∀ᶠ s in 𝓝 (0 : ℝ≥0∞), ∀ a ∈ Icc (0 - s) (0 + s), T.edgeMap edge a ∈
      Icc (T.edgeMap edge 0 - ENNReal.ofReal (max C 0) * s ^ α)
        (T.edgeMap edge 0 + ENNReal.ofReal (max C 0) * s ^ α) := by
  obtain ⟨t₀, ht₀, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hC
  have hmono := (hT.isConcaveMonotoneSelfMap edge).monotoneOn
  filter_upwards [gt_mem_nhds (ENNReal.ofReal_pos.2 (mem_Ioi.1 ht₀))] with s hs a ha
  have hstop : s ≠ ⊤ := ne_top_of_lt (hs.trans ENNReal.ofReal_lt_top)
  have hst : s.toReal < t₀ := ENNReal.toReal_lt_of_lt_ofReal hs
  have hb : ∀ z, 0 ≤ z → |z - (0 : ℝ≥0∞).toReal| ≤ s.toReal →
      |R.edgeMap edge z - R.edgeMap edge (0 : ℝ≥0∞).toReal| ≤ max C 0 * s.toReal ^ α := by
    intro z hz hzs
    rw [ENNReal.toReal_zero, sub_zero, abs_of_nonneg hz] at hzs
    rw [ENNReal.toReal_zero,
      abs_of_nonneg (sub_nonneg.2 (hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hz) hz))]
    have h1 : R.edgeMap edge z - R.edgeMap edge 0 ≤ C * z ^ α := hsub ⟨hz, hzs.trans_lt hst⟩
    calc R.edgeMap edge z - R.edgeMap edge 0 ≤ C * z ^ α := h1
      _ ≤ max C 0 * z ^ α := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hz _)
      _ ≤ max C 0 * s.toReal ^ α :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hz hzs hα.le) (le_max_right _ _)
  have h := hT.isRealOnFinite.edgeMap_mem_Icc edge ENNReal.zero_ne_top hstop hb ha
  rwa [ENNReal.ofReal_mul (le_max_right _ _),
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hα.le, ENNReal.ofReal_toReal hstop] at h

/-- A Hölder bound at `0` makes the real edge map continuous within `[0, ∞)` at `0`. -/
theorem continuousWithinAt_of_holder (hT : IsConcaveOnFinite T R) {edge : E} {C α : ℝ}
    (hα : 0 < α) (hC : ∀ᶠ t in 𝓝[≥] 0, R.edgeMap edge t - R.edgeMap edge 0 ≤ C * t ^ α) :
    ContinuousWithinAt (R.edgeMap edge) (Ici 0) 0 := by
  have hmono := (hT.isConcaveMonotoneSelfMap edge).monotoneOn
  have hpow : Tendsto (fun t : ℝ => R.edgeMap edge 0 + max C 0 * t ^ α) (𝓝[≥] 0)
      (𝓝 (R.edgeMap edge 0)) := by
    have h := ((Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto.const_mul
      (max C 0)).const_add (R.edgeMap edge 0)
    rw [Real.zero_rpow hα.ne', mul_zero, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 ≤ t)
    exact hmono (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  · filter_upwards [hC, self_mem_nhdsWithin] with t ht (ht0 : 0 ≤ t)
    have := mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg ht0 α)
    linarith

/-! ### Slope at zero one -/

/-- **No exponential stability at slope at zero one.**  Let `T` be a monotone transport with
fibers `[0, ∞]`, concave on finite values, and let `y` vanish at the base of a nonempty closed
walk whose real holonomy `h` has slope at zero at least `1`.  Then `y` is not exponentially stable
for the Bellman operator.  Given a rate `ρ < 1`, choose `ρ'` between `ρ ^ L`, for the length `L`
of the closed walk, and `1`: near `0` the holonomy lies above `t ↦ ρ' * t`, so raising `y` at the
base to `δ`, the value there after `k * L` iterations is at least `ρ' ^ k * δ`, which is not
`O(ρ ^ (k * L))`. -/
theorem not_isExponentiallyStable_bellman (hmono : T.IsMonotone) (hT : IsConcaveOnFinite T R)
    {lower y : V → ℝ≥0∞} {base : V} (hbase : y base = 0) (cycle : G.Walk base base)
    (hpos : 0 < cycle.length) (hslope : 1 ≤ slopeAtZero (R.holonomy cycle)) :
    ¬IsExponentiallyStable (T.bellman lower) y := by
  classical
  rintro ⟨-, C, hC, ρ, hρ, hev⟩
  have hcycle := hT.isConcaveMonotoneSelfMap_walkMap cycle
  have hρtop : ρ ≠ ⊤ := ne_top_of_lt (hρ.trans ENNReal.one_lt_top)
  have hρ1 : ρ.toReal < 1 := ENNReal.toReal_lt_of_lt_ofReal (by rwa [ENNReal.ofReal_one])
  have hq0 : 0 ≤ ρ.toReal ^ cycle.length := pow_nonneg ENNReal.toReal_nonneg _
  have hq1 : ρ.toReal ^ cycle.length < 1 := pow_lt_one₀ ENNReal.toReal_nonneg hρ1 hpos.ne'
  obtain ⟨ρ', hqρ', hρ'1⟩ := exists_between hq1
  have hρ'0 : 0 < ρ' := hq0.trans_lt hqρ'
  -- Near `0` the real holonomy lies above `t ↦ ρ' * t`.
  have hev' : ∀ᶠ s in 𝓝[>] 0, ENNReal.ofReal ρ' < ENNReal.ofReal (R.holonomy cycle s / s) :=
    (tendsto_slopeAtZero hcycle.concaveOn (hcycle.mapsTo (mem_Ici.2 le_rfl))).eventually
      (lt_mem_nhds ((ENNReal.ofReal_lt_one.2 hρ'1).trans_le hslope))
  obtain ⟨t₀, ht₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev'
  have hgrow : ∀ s, 0 < s → s < t₀ → ρ' * s ≤ R.holonomy cycle s := by
    intro s hs hst
    have h1 : ENNReal.ofReal ρ' < ENNReal.ofReal (R.holonomy cycle s / s) := hsub ⟨hs, hst⟩
    rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg hρ'0.le, lt_div_iff₀ hs] at h1
    exact h1.le
  have hiter : ∀ δ, 0 < δ → δ < t₀ → ∀ k : ℕ, ρ' ^ k * δ ≤ (R.holonomy cycle)^[k] δ := by
    intro δ hδ hδt k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Function.iterate_succ_apply', pow_succ]
        have hpos' : 0 < ρ' ^ k * δ := mul_pos (pow_pos hρ'0 k) hδ
        have hlt' : ρ' ^ k * δ < t₀ :=
          (mul_le_of_le_one_left hδ.le (pow_le_one₀ hρ'0.le hρ'1.le)).trans_lt hδt
        calc ρ' ^ k * ρ' * δ = ρ' * (ρ' ^ k * δ) := by ring
          _ ≤ R.holonomy cycle (ρ' ^ k * δ) := hgrow _ hpos' hlt'
          _ ≤ R.holonomy cycle ((R.holonomy cycle)^[k] δ) :=
            hcycle.monotoneOn (mem_Ici.2 hpos'.le) (mem_Ici.2 (hpos'.le.trans ih)) ih
  -- Perturbations at the base.
  have hpert : Tendsto (fun δ : ℝ => Function.update y base (ENNReal.ofReal δ)) (𝓝[>] 0)
      (𝓝 y) := by
    refine tendsto_pi_nhds.2 fun v => ?_
    by_cases hv : v = base
    · subst hv
      simp only [Function.update_self]
      rw [hbase, ← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (tendsto_id.mono_left nhdsWithin_le_nhds)
    · simp only [Function.update_of_ne hv]
      exact tendsto_const_nhds
  obtain ⟨δ, ⟨hδev, hδt⟩, hδpos⟩ :=
    (((hpert.eventually hev).and (Ioo_mem_nhdsGT (mem_Ioi.1 ht₀))).and
      self_mem_nhdsWithin).exists
  have hbound : ∀ k : ℕ, ρ' ^ k * δ ≤ C.toReal * (ρ.toReal ^ cycle.length) ^ k := by
    intro k
    have hlow := hT.ofReal_holonomy_iterate_le_bellman_iterate hmono lower
      (Function.update y base (ENNReal.ofReal δ)) cycle (le_of_lt hδpos) (by simp) k
    have hup := (hδev (k * cycle.length) base).2
    rw [hbase, zero_add] at hup
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hC (ENNReal.pow_ne_top hρtop))
      ((ENNReal.ofReal_le_ofReal (hiter δ hδpos hδt.2 k)).trans (hlow.trans hup))
    rwa [ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hρ'0.le k) (le_of_lt hδpos)),
      ENNReal.toReal_mul, ENNReal.toReal_pow, pow_mul'] at h
  have hratio : Tendsto (fun k : ℕ => C.toReal * (ρ.toReal ^ cycle.length / ρ') ^ k) atTop
      (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hq0 hρ'0.le)
      ((div_lt_one hρ'0).2 hqρ')).const_mul C.toReal
  obtain ⟨k, hk⟩ := (hratio.eventually (gt_mem_nhds hδpos)).exists
  have hpk : 0 < ρ' ^ k := pow_pos hρ'0 k
  rw [div_pow, mul_div_assoc', div_lt_iff₀ hpk] at hk
  have := hbound k
  linarith [mul_comm (ρ' ^ k) δ]

/-- **The degenerate class.**  Let `T` be a monotone transport with fibers `[0, ∞]`, concave on
finite values with continuous real edge maps, on finitely many vertices and edges, without
identity holonomies on tight closed walks above the least fixed point at any finite fixed point.
A finite Bellman fixed point all of whose nonempty closed walks inside its zero set have real
holonomies of slope at zero at most `1`, one of them exactly `1`, is asymptotically stable but not
exponentially stable. -/
theorem isAsymptoticallyStable_and_not_isExponentiallyStable_bellman [Finite V] [Finite E]
    (hmono : T.IsMonotone) (hT : IsConcaveOnFinite T R)
    (hcont : ∀ edge, ContinuousOn (R.edgeMap edge) (Ici 0)) {lower y : V → ℝ≥0∞}
    (hray : ∀ w, T.bellman lower w = w → (∀ vertex, w vertex ≠ ⊤) →
      ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ edge ∈ cycle.edges, T.IsTightAt w edge) → T.leastLaxMajorant lower base < w base →
      ¬EqOn (R.holonomy cycle) id (Icc 0 (w base).toReal))
    (hy : T.bellman lower y = y) (hyfin : ∀ vertex, y vertex ≠ ⊤)
    (hslope : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ edge ∈ cycle.edges, y (G.source edge) = 0) → slopeAtZero (R.holonomy cycle) ≤ 1)
    {base : V} (cycle : G.Walk base base) (hpos : 0 < cycle.length)
    (hzero : ∀ edge ∈ cycle.edges, y (G.source edge) = 0)
    (hone : 1 ≤ slopeAtZero (R.holonomy cycle)) :
    IsAsymptoticallyStable (T.bellman lower) y ∧ ¬IsExponentiallyStable (T.bellman lower) y := by
  have hne : cycle.edges ≠ [] :=
    List.ne_nil_of_length_pos (by rwa [EdgeGraph.Walk.edges_length])
  have hbase : y base = 0 := by
    have h := hzero _ (List.head_mem hne)
    rwa [EdgeGraph.Walk.source_head] at h
  exact ⟨hT.isAsymptoticallyStable_bellman hmono hcont hray hy hyfin hslope,
    hT.not_isExponentiallyStable_bellman hmono hbase cycle hpos hone⟩

/-! ### Exponential stability from the zero set -/

/-- **Exponential stability from the zero set.**  Let `T` be a transport with fibers `[0, ∞]`,
concave on finite values, on finitely many vertices and edges, and let `y` be a finite Bellman
fixed point.  Suppose that

* every nonempty closed walk inside the zero set of `y` has product of the slopes at zero of its
  real edge maps below `1`, with `0 * ∞ = 0`;
* every edge from the zero set into the support, and every edge inside the zero set of infinite
  slope at zero, is Hölder at `0`: `f t - f 0 ≤ C * t ^ α` for small `t ≥ 0`, with `α > 0`;
* every nonempty tight closed walk through positive values has product of the left derivatives of
  its real edge maps at the source values below `1`.

Then `y` is exponentially stable.  On the zero set the slopes at zero are finite along closed
walks and give a contractive gauge, the edges of infinite slope at zero and the edges into the
support carry Hölder bounds, the edges from the support into the zero set vanish at finite values,
and on the support the left derivatives bound the deviations of concave maps on both sides. -/
theorem isExponentiallyStable_bellman_of_walkProd_slopeAtZero_lt_one [Finite V] [Finite E]
    (hT : IsConcaveOnFinite T R) {lower y : V → ℝ≥0∞} (hy : T.bellman lower y = y)
    (hyfin : ∀ v, y v ≠ ⊤)
    (hslope : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ e ∈ cycle.edges, y (G.source e) = 0) →
        walkProd (fun e => slopeAtZero (R.edgeMap e)) cycle < 1)
    (hholder : ∀ e, y (G.source e) = 0 →
      (y (G.target e) ≠ 0 ∨ slopeAtZero (R.edgeMap e) = ⊤) → ∃ C α : ℝ, 0 < α ∧
        ∀ᶠ t in 𝓝[≥] 0, R.edgeMap e t - R.edgeMap e 0 ≤ C * t ^ α)
    (hsupp : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ e ∈ cycle.edges, T.IsTightAt y e) → (∀ e ∈ cycle.edges, y (G.source e) ≠ 0) →
        walkProd (fun e => derivWithin (R.edgeMap e) (Iio (y (G.source e)).toReal)
          (y (G.source e)).toReal) cycle < 1) :
    IsExponentiallyStable (T.bellman lower) y := by
  classical
  obtain ⟨-, hlax⟩ := bellman_le_iff.1 hy.le
  have hR := hT.isRealOnFinite
  have hconc : ∀ e, ConcaveOn ℝ (Ici 0) (R.edgeMap e) := fun e =>
    (hT.isConcaveMonotoneSelfMap e).concaveOn
  have hmonoR : ∀ e, MonotoneOn (R.edgeMap e) (Ici 0) := fun e =>
    (hT.isConcaveMonotoneSelfMap e).monotoneOn
  have hpos : ∀ v, y v ≠ 0 → 0 < (y v).toReal := fun v hv => ENNReal.toReal_pos hv (hyfin v)
  have hleft : ∀ e, y (G.source e) ≠ 0 → HasDerivWithinAt (R.edgeMap e)
      (derivWithin (R.edgeMap e) (Iio (y (G.source e)).toReal) (y (G.source e)).toReal)
      (Iio (y (G.source e)).toReal) (y (G.source e)).toReal := by
    intro e he
    have hint : (y (G.source e)).toReal ∈ interior (Ici (0 : ℝ)) := by
      rw [interior_Ici]
      exact hpos _ he
    have hdiff := ((hconc e).neg.differentiableWithinAt_Iio_of_mem_interior hint).neg
    simp only [neg_neg] at hdiff
    exact hdiff.hasDerivWithinAt
  -- A tight edge into the zero set from the zero set has real edge map vanishing at `0`.
  have hf0 : ∀ e, T.IsTightAt y e → y (G.source e) = 0 → y (G.target e) = 0 →
      R.edgeMap e 0 = 0 := by
    intro e ht hu hv
    have h0 : T.edgeMap e (y (G.source e)) = y (G.target e) := ht
    rw [hu, hv, ← ENNReal.ofReal_zero, hR.edgeMap_ofReal e le_rfl, ENNReal.ofReal_zero,
      ENNReal.ofReal_eq_zero] at h0
    exact le_antisymm h0 (hR.mapsTo e (mem_Ici.2 le_rfl))
  set S : E → Prop := fun e => T.IsTightAt y e ∧
    (y (G.target e) = 0 → y (G.source e) = 0 ∧ slopeAtZero (R.edgeMap e) ≠ 0)
  set L : E → Prop := fun e => y (G.source e) ≠ 0 ∨
    (y (G.target e) = 0 ∧ slopeAtZero (R.edgeMap e) ≠ ⊤)
  set slope : E → ℝ := fun e => if y (G.source e) = 0 then (slopeAtZero (R.edgeMap e)).toReal
    else derivWithin (R.edgeMap e) (Iio (y (G.source e)).toReal) (y (G.source e)).toReal
    with hslopedef
  have hS0 : ∀ e, S e → y (G.target e) = 0 → y (G.source e) = 0 := fun e he h => (he.2 h).1
  have hslope0 : ∀ e, S e → L e → 0 ≤ slope e := by
    intro e _ _
    by_cases hu : y (G.source e) = 0
    · have h : slope e = (slopeAtZero (R.edgeMap e)).toReal := by simp [hslopedef, hu]
      rw [h]
      exact ENNReal.toReal_nonneg
    · have h : slope e = derivWithin (R.edgeMap e) (Iio (y (G.source e)).toReal)
          (y (G.source e)).toReal := by simp [hslopedef, hu]
      rw [h]
      exact nonneg_of_hasDerivWithinAt_Iio (hmonoR e) (hpos _ hu) (hleft e hu)
  refine isExponentiallyStable_bellman_of_mem_Icc hy hyfin S L slope hslope0 ?_ ?_ ?_ ?_ ?_
  · -- Closed walks of `S` lie in the zero set or in the support.
    intro base cycle hpos' hS
    by_cases hb : y base = 0
    · have hZ := forall_eq_zero_of_walk hS0 cycle hS hb
      have hne0 : ∀ e ∈ cycle.edges, slopeAtZero (R.edgeMap e) ≠ 0 := fun e he =>
        ((hS e he).2 (hZ e he).2).2
      have hlt := hslope base cycle hpos' fun e he => (hZ e he).1
      have hnetop := ne_top_of_walkProd_ne_top _ cycle
        (ne_top_of_lt (hlt.trans ENNReal.one_lt_top)) hne0
      refine ⟨fun e he => Or.inr ⟨(hZ e he).2, hnetop e he⟩, ?_⟩
      rw [walkProd_congr cycle (f := slope) (g := fun e => (slopeAtZero (R.edgeMap e)).toReal)
        fun e he => by simp [hslopedef, (hZ e he).1], walkProd_toReal]
      exact ENNReal.toReal_lt_of_lt_ofReal (by rwa [ENNReal.ofReal_one])
    · obtain ⟨-, hP⟩ := forall_ne_zero_of_walk hS0 cycle hS hb
      refine ⟨fun e he => Or.inl (hP e he), ?_⟩
      rw [walkProd_congr cycle (f := slope) (g := fun e => derivWithin (R.edgeMap e)
        (Iio (y (G.source e)).toReal) (y (G.source e)).toReal)
        fun e he => by simp [hslopedef, hP e he]]
      exact hsupp base cycle hpos' (fun e he => (hS e he).1) hP
  · -- Linear edges.
    intro e hS hL κ hκ
    obtain ⟨k, hk, hslopek, hkκ⟩ := ENNReal.lt_iff_exists_real_btwn.1 hκ
    rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hslope0 e hS hL)] at hslopek
    suffices hb : ∃ δ > 0, ∀ z, 0 ≤ z → |z - (y (G.source e)).toReal| < δ →
        |R.edgeMap e z - R.edgeMap e (y (G.source e)).toReal| ≤
          k * |z - (y (G.source e)).toReal| by
      obtain ⟨δ, hδ, hbound⟩ := hb
      filter_upwards [hR.eventually_edgeMap_mem_Icc hS.1 (hyfin _) hk hδ hbound] with s hs a ha
      exact Icc_tsub_add_subset (mul_le_mul' hkκ.le le_rfl) (hs a ha)
    by_cases hu : y (G.source e) = 0
    · have hv : y (G.target e) = 0 ∧ slopeAtZero (R.edgeMap e) ≠ ⊤ :=
        hL.resolve_left (not_not.2 hu)
      have hslope_eq : slope e = (slopeAtZero (R.edgeMap e)).toReal := by
        simp [hslopedef, hu]
      rw [hslope_eq] at hslopek
      refine ⟨1, one_pos, fun z hz _ => ?_⟩
      rw [hu, ENNReal.toReal_zero, sub_zero, hf0 e hS.1 hu hv.1, sub_zero, abs_of_nonneg hz,
        abs_of_nonneg (mem_Ici.1 (hR.mapsTo e (mem_Ici.2 hz)))]
      rcases hz.eq_or_lt with rfl | hz
      · rw [hf0 e hS.1 hu hv.1, mul_zero]
      · exact (apply_le_toReal_slopeAtZero_mul hv.2 hz).trans
          (mul_le_mul_of_nonneg_right hslopek.le hz.le)
    · have hslope_eq : slope e = derivWithin (R.edgeMap e) (Iio (y (G.source e)).toReal)
          (y (G.source e)).toReal := by
        simp [hslopedef, hu]
      rw [hslope_eq] at hslopek
      exact exists_abs_sub_le_of_hasDerivWithinAt_Iio (hconc e) (hmonoR e) (hpos _ hu)
        (hleft e hu) hslopek
  · -- Hölder edges.
    intro e hS hL
    have hu : y (G.source e) = 0 := by
      by_contra h
      exact hL (Or.inl h)
    have hcase : y (G.target e) ≠ 0 ∨ slopeAtZero (R.edgeMap e) = ⊤ := by
      by_contra h
      push Not at h
      exact hL (Or.inr h)
    obtain ⟨C, α, hα, hC⟩ := hholder e hu hcase
    refine ⟨ENNReal.ofReal (max C 0), ENNReal.ofReal_ne_top, α, hα, ?_⟩
    have htight : T.edgeMap e (y (G.source e)) = y (G.target e) := hS.1
    rw [← htight, hu]
    exact hT.eventually_edgeMap_mem_Icc_of_holder hα hC
  · -- Edges outside `S` stay below their target values.
    intro e hS
    by_cases ht : T.IsTightAt y e
    · have h2 : ¬(y (G.target e) = 0 →
          y (G.source e) = 0 ∧ slopeAtZero (R.edgeMap e) ≠ 0) := fun h => hS ⟨ht, h⟩
      rw [not_imp] at h2
      filter_upwards [ENNReal.isOpen_ne_top.mem_nhds (hyfin (G.source e))] with a ha
      rw [h2.1]
      by_cases hu : y (G.source e) = 0
      · have hs0 : slopeAtZero (R.edgeMap e) = 0 := by
          by_contra h
          exact h2.2 ⟨hu, h⟩
        rw [← ENNReal.ofReal_toReal ha, hR.edgeMap_ofReal e ENNReal.toReal_nonneg]
        refine (ENNReal.ofReal_eq_zero.2 ?_).le
        rcases ENNReal.toReal_nonneg.eq_or_lt with h | h
        · rw [← h, hf0 e ht hu h2.1]
        · have hne : slopeAtZero (R.edgeMap e) ≠ ⊤ := by
            rw [hs0]
            exact ENNReal.zero_ne_top
          have := apply_le_toReal_slopeAtZero_mul hne h
          rwa [hs0, ENNReal.toReal_zero, zero_mul] at this
      · exact (hT.edgeMap_eq_zero_of_isLaxSection hlax hu (hyfin _) h2.1 ha).le
    · have hlt : T.edgeMap e (y (G.source e)) < y (G.target e) := lt_of_le_of_ne (hlax e) ht
      refine hR.eventually_edgeMap_le (hyfin _) ?_ hlt
      by_cases hu : y (G.source e) = 0
      · have hv : y (G.target e) ≠ 0 := fun hv =>
          ht (le_antisymm (hlax e) (by rw [hv]; exact zero_le))
        obtain ⟨C, α, hα, hC⟩ := hholder e hu (Or.inl hv)
        rw [hu, ENNReal.toReal_zero]
        exact hT.continuousWithinAt_of_holder hα hC
      · have hint : (y (G.source e)).toReal ∈ Ioi (0 : ℝ) := hpos _ hu
        rw [← interior_Ici] at hint
        exact ((hconc e).continuousOn_interior.continuousAt
          (isOpen_interior.mem_nhds hint)).continuousWithinAt
  · exact fun e ht hv => ⟨ht, fun h => absurd h hv⟩

end IsConcaveOnFinite

end Transport

end Maths
