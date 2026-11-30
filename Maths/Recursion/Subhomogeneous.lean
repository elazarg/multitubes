/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Recursion.ConcaveCrossing
public import Maths.Recursion.InverseCoordinate
public import Mathlib.Order.GaloisConnection.Defs
public import Mathlib.Topology.Instances.ENNReal.Lemmas

import Mathlib.Topology.Order.Monotone

/-!
# Subhomogeneous maps of `[0, ∞]`, thresholds, and upper adjoints

A map `h` of `[0, ∞]` is *subhomogeneous* when `h (c * y) ≤ c * h y` for every finite `c ≥ 1`.
Concave maps with `0 ≤ h 0` are subhomogeneous, since `h y` lies above the chord from `(0, h 0)`
to `(c * y, h (c * y))`; so are the nonnegative Möbius maps, constants, binary maxima, and
clamps from above and from below, and subhomogeneity passes to composites whose outer map is
nondecreasing.

**Thresholds.**  For a subhomogeneous `h`, the positive pre-fixed points `{t | 0 < t ∧ h t ≤ t}`
form an up-set: if `0 < t ≤ z` and `h t ≤ t`, then `h z ≤ (z / t) * h t ≤ z`.  Their infimum is
the *threshold* `Maths.Subhomogeneous.threshold h`, which is `∞` when `∞` is the only positive
pre-fixed point.  At every positive `t` where `h` is continuous, `t < h t` exactly when `t` lies
below the threshold, and a continuous `h` fixes a positive threshold.  So a positive pre-fixed
point stays pre-fixed when it is raised.  Read on the holonomies of a network, this is what
lets upper bounds on a least fixed point propagate backwards along closed walks.

**Möbius maps.**  For a map given on finite values by a nonnegative Möbius matrix `M`, a positive
finite threshold is a fixed point, hence a root of the fixed-point quadratic
`Maths.InverseCoordinate.projectiveFixedPolynomial M`.  That quadratic is not the zero
polynomial: if it were, the map would be the identity, whose threshold is `0`.

**Positivity.**  A nondecreasing subhomogeneous map continuous at `∞` is positive at every
positive input or vanishes identically: a zero at a positive input propagates upwards by
subhomogeneity, downwards by monotonicity, and to `∞` by continuity.

**Upper adjoints.**  The upper adjoint `z ↦ sSup {y | f y ≤ z}` of a map between complete
lattices is the upper adjoint of a Galois connection for every map preserving suprema, and is
then the only one; upper adjoints of composites compose in reverse order.  A nondecreasing map
continuous on `[0, ∞]` need not fix `0`, and then it has no upper adjoint, since a lower adjoint
preserves `⊥`.  Adjoining a bottom element `⊥`, fixed by the map, repairs this: for a map
preserving the suprema of nonempty sets, the lifted map has an upper adjoint, which takes the
value `⊥`, meaning that no input qualifies, exactly at `⊥` and at the levels not above the value
of the map at `⊥`.

## Main definitions

* `Maths.Subhomogeneous.IsSubhomogeneous`: `h (c * y) ≤ c * h y` for every finite `c ≥ 1`.
* `Maths.Subhomogeneous.threshold`: the infimum of the positive pre-fixed points.
* `Maths.Subhomogeneous.upperThreshold`: the supremum of the finite post-fixed points.
* `Maths.Subhomogeneous.upperAdjoint`: the map `z ↦ sSup {y | f y ≤ z}`.

## Main results

* `Maths.Subhomogeneous.IsSubhomogeneous.reciprocal`: the reciprocal conjugate `z ↦ (f z⁻¹)⁻¹`
  of a subhomogeneous map is subhomogeneous.
* `Maths.Subhomogeneous.IsSubhomogeneous.comp`, `Maths.Subhomogeneous.IsSubhomogeneous.sup`,
  `Maths.Subhomogeneous.IsSubhomogeneous.const_inf`: closure under composition, binary maxima,
  and clamps from above.
* `Maths.Subhomogeneous.isSubhomogeneous_of_ofReal`: maps agreeing on finite values with a
  concave, nondecreasing self-map of `[0, ∞)` are subhomogeneous, in particular nonnegative
  Möbius maps (`Maths.Subhomogeneous.isSubhomogeneous_of_isNonnegMobius`).
* `Maths.Subhomogeneous.inv_threshold_reciprocal`: the upper threshold is the reciprocal of the
  threshold of the reciprocal conjugate.
* `Maths.Subhomogeneous.IsSubhomogeneous.isUpperSet`: positive pre-fixed points form an up-set.
* `Maths.Subhomogeneous.IsSubhomogeneous.lt_apply_iff_lt_threshold` and
  `Maths.Subhomogeneous.IsSubhomogeneous.apply_le_iff_threshold_le`: **the threshold theorem**.
* `Maths.Subhomogeneous.IsSubhomogeneous.apply_threshold`: a positive threshold is a fixed point.
* `Maths.Subhomogeneous.IsSubhomogeneous.pos_or_eq_zero`: uniform positivity.
* `Maths.Subhomogeneous.threshold_isRoot_of_isNonnegMobius`: a positive finite threshold of a
  nonnegative Möbius map is a root of its nonzero fixed-point quadratic.
* `Maths.Subhomogeneous.galoisConnection_upperAdjoint` and
  `Maths.Subhomogeneous.upperAdjoint_eq_of_galoisConnection`: the upper adjoint of a map
  preserving suprema, and its uniqueness.
* `Maths.Subhomogeneous.upperAdjoint_comp`: upper adjoints compose in reverse order.
* `Maths.Subhomogeneous.galoisConnection_withBotMap`: the upper adjoint of a map preserving
  nonempty suprema, lifted by adjoining `⊥`; `Maths.Subhomogeneous.upperAdjoint_withBotMap_coe`
  computes it, and `Maths.Subhomogeneous.preservesNonemptySSup_of_continuous` supplies the
  hypothesis for nondecreasing continuous maps of complete linear orders.

## References

* U. Krause, *Concave Perron–Frobenius theory and applications*, Nonlinear Anal. 47 (2001),
  1457-1466, for subhomogeneous and concave maps of cones.
* T. S. Blyth and M. F. Janowitz, *Residuation Theory*, Pergamon (1972), for residuated maps
  and their residuals, the upper adjoints here.

## Tags

subhomogeneous map, threshold, pre-fixed point, concave map, residual, residuated map,
Galois connection, upper adjoint
-/

@[expose] public section

noncomputable section

namespace Maths.Subhomogeneous

open Set Filter Topology
open scoped ENNReal

/-! ### Subhomogeneity -/

/-- A map `h` of `[0, ∞]` is subhomogeneous when `h (c * y) ≤ c * h y` for every finite `c ≥ 1`
and every `y`. -/
def IsSubhomogeneous (h : ℝ≥0∞ → ℝ≥0∞) : Prop :=
  ∀ c : ℝ≥0∞, 1 ≤ c → c ≠ ∞ → ∀ y, h (c * y) ≤ c * h y

/-- The identity is subhomogeneous. -/
theorem isSubhomogeneous_id : IsSubhomogeneous id := fun _ _ _ _ => le_rfl

/-- Constant maps are subhomogeneous. -/
theorem isSubhomogeneous_const (K : ℝ≥0∞) : IsSubhomogeneous fun _ => K :=
  fun _ hc _ _ => le_mul_of_one_le_left zero_le hc

namespace IsSubhomogeneous

variable {f g h : ℝ≥0∞ → ℝ≥0∞}

/-- Subhomogeneity passes to composites whose outer map is nondecreasing. -/
theorem comp (hg : IsSubhomogeneous g) (hgmono : Monotone g) (hf : IsSubhomogeneous f) :
    IsSubhomogeneous (g ∘ f) :=
  fun c hc hctop y => (hgmono (hf c hc hctop y)).trans (hg c hc hctop (f y))

/-- The pointwise maximum of two subhomogeneous maps is subhomogeneous. -/
theorem sup (hf : IsSubhomogeneous f) (hg : IsSubhomogeneous g) :
    IsSubhomogeneous fun y => f y ⊔ g y := fun c hc hctop y =>
  sup_le ((hf c hc hctop y).trans (mul_le_mul_right le_sup_left c))
    ((hg c hc hctop y).trans (mul_le_mul_right le_sup_right c))

/-- Clamping a subhomogeneous map from above by a constant keeps it subhomogeneous. -/
theorem const_inf (hf : IsSubhomogeneous f) (K : ℝ≥0∞) :
    IsSubhomogeneous fun y => K ⊓ f y := fun c hc hctop y => by
  change K ⊓ f (c * y) ≤ c * (K ⊓ f y)
  rcases le_total K (f y) with hK | hK
  · rw [inf_eq_left.2 hK]
    exact inf_le_left.trans (le_mul_of_one_le_left zero_le hc)
  · rw [inf_eq_right.2 hK]
    exact inf_le_right.trans (hf c hc hctop y)

/-- Raising a subhomogeneous map from below to a constant keeps it subhomogeneous. -/
theorem const_sup (hf : IsSubhomogeneous f) (L : ℝ≥0∞) :
    IsSubhomogeneous fun y => L ⊔ f y :=
  (isSubhomogeneous_const L).sup hf

/-- **The reciprocal conjugate of a subhomogeneous map is subhomogeneous.**  For finite `c ≥ 1`,
subhomogeneity at `c⁻¹ y` gives `f y ≤ c f (c⁻¹ y)`, which inverts to the inequality for
`z ↦ (f z⁻¹)⁻¹`. -/
theorem reciprocal (hf : IsSubhomogeneous f) : IsSubhomogeneous fun z => (f z⁻¹)⁻¹ := by
  intro c hc hctop z
  have hc0 : c ≠ 0 := (zero_lt_one.trans_le hc).ne'
  have hcinv : c * c⁻¹ = 1 := ENNReal.mul_inv_cancel hc0 hctop
  have hkey : f z⁻¹ ≤ c * f (c⁻¹ * z⁻¹) := by
    have := hf c hc hctop (c⁻¹ * z⁻¹)
    rwa [← mul_assoc, hcinv, one_mul] at this
  have hmul : (c * z)⁻¹ = c⁻¹ * z⁻¹ := ENNReal.mul_inv (Or.inl hc0) (Or.inl hctop)
  have hrhs : c * (f z⁻¹)⁻¹ = (c⁻¹ * f z⁻¹)⁻¹ := by
    rw [ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.2 hctop)) (Or.inl (ENNReal.inv_ne_top.2 hc0)),
      inv_inv]
  change (f (c * z)⁻¹)⁻¹ ≤ c * (f z⁻¹)⁻¹
  rw [hmul, hrhs]
  refine ENNReal.inv_le_inv.2 ?_
  calc c⁻¹ * f z⁻¹ ≤ c⁻¹ * (c * f (c⁻¹ * z⁻¹)) := mul_le_mul_right hkey _
    _ = f (c⁻¹ * z⁻¹) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]

end IsSubhomogeneous

/-- A map concave on `[0, ∞)` and nonnegative at `0` satisfies `f (c * y) ≤ c * f y` for
`c ≥ 1` and `y ≥ 0`: the point `y` divides the segment from `0` to `c * y` in the ratio
`1 / c`. -/
theorem apply_mul_le_of_concaveOn {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ici 0) f) (h0 : 0 ≤ f 0)
    {c y : ℝ} (hc : 1 ≤ c) (hy : 0 ≤ y) : f (c * y) ≤ c * f y := by
  have hcpos : 0 < c := zero_lt_one.trans_le hc
  have hcy : 0 ≤ c * y := mul_nonneg hcpos.le hy
  have hconv := hf.2 (mem_Ici.2 hcy) (mem_Ici.2 le_rfl) (inv_nonneg.2 hcpos.le)
    (sub_nonneg.2 (inv_le_one_of_one_le₀ hc)) (add_sub_cancel _ _)
  simp only [smul_eq_mul, mul_zero, add_zero] at hconv
  rw [← mul_assoc, inv_mul_cancel₀ hcpos.ne', one_mul] at hconv
  have hrest : 0 ≤ (1 - c⁻¹) * f 0 := mul_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ hc)) h0
  have hmain : c⁻¹ * f (c * y) ≤ f y := by linarith
  calc f (c * y) = c * (c⁻¹ * f (c * y)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul]
    _ ≤ c * f y := mul_le_mul_of_nonneg_left hmain hcpos.le

/-- **Concave maps are subhomogeneous.**  A map of `[0, ∞]` agreeing on finite values with a
concave, nondecreasing self-map of `[0, ∞)` is subhomogeneous. -/
theorem isSubhomogeneous_of_ofReal {h : ℝ≥0∞ → ℝ≥0∞} {f : ℝ → ℝ}
    (hf : ConcaveCrossing.IsConcaveMonotoneSelfMap f)
    (hh : ∀ x, 0 ≤ x → h (ENNReal.ofReal x) = ENNReal.ofReal (f x)) : IsSubhomogeneous h := by
  intro c hc hctop y
  rcases eq_or_ne y ∞ with rfl | hy
  · rw [ENNReal.mul_top (zero_lt_one.trans_le hc).ne']
    exact le_mul_of_one_le_left zero_le hc
  have hc' : 1 ≤ c.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hctop hc
  rw [← ENNReal.ofReal_toReal hctop, ← ENNReal.ofReal_toReal hy,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    hh _ (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg), hh _ ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal (apply_mul_le_of_concaveOn hf.concaveOn
    (hf.mapsTo (mem_Ici.2 le_rfl)) hc' ENNReal.toReal_nonneg)

/-- Maps of `[0, ∞]` agreeing on finite values with nonnegative Möbius maps are
subhomogeneous. -/
theorem isSubhomogeneous_of_isNonnegMobius {h : ℝ≥0∞ → ℝ≥0∞}
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : ConcaveCrossing.IsNonnegMobius M)
    (hh : ∀ x, 0 ≤ x → h (ENNReal.ofReal x) = ENNReal.ofReal (ConcaveCrossing.mobius M x)) :
    IsSubhomogeneous h :=
  isSubhomogeneous_of_ofReal hM.isConcaveMonotoneSelfMap hh

/-! ### Thresholds -/

/-- The threshold of a map of `[0, ∞]`: the infimum of its positive pre-fixed points.  Since `∞`
is always one, it is `∞` exactly when the map exceeds the identity at every positive finite
input. -/
def threshold (h : ℝ≥0∞ → ℝ≥0∞) : ℝ≥0∞ :=
  sInf {t | 0 < t ∧ h t ≤ t}

/-- The *upper threshold* of a map of `[0, ∞]`: the supremum of its finite post-fixed points
`t ≤ h t`. -/
def upperThreshold (h : ℝ≥0∞ → ℝ≥0∞) : ℝ≥0∞ :=
  sSup {t | t ≠ ∞ ∧ t ≤ h t}

/-- **The upper threshold is the reciprocal of the threshold of the reciprocal conjugate.** -/
theorem inv_threshold_reciprocal (h : ℝ≥0∞ → ℝ≥0∞) :
    (threshold fun z => (h z⁻¹)⁻¹)⁻¹ = upperThreshold h := by
  rw [threshold, ENNReal.inv_sInf, upperThreshold]
  refine le_antisymm (iSup₂_le fun a ha => le_sSup ⟨?_, ?_⟩) (sSup_le fun t ht => ?_)
  · exact ENNReal.inv_ne_top.2 ha.1.ne'
  · exact ENNReal.inv_le_iff_inv_le.1 ha.2
  · refine le_iSup₂_of_le t⁻¹ ⟨ENNReal.inv_pos.2 ht.1, ?_⟩ (by rw [inv_inv])
    simp only [inv_inv]
    exact ENNReal.inv_le_inv.2 ht.2

variable {h : ℝ≥0∞ → ℝ≥0∞} {t z : ℝ≥0∞}

/-- The threshold lies below every positive pre-fixed point. -/
theorem threshold_le (ht : 0 < t) (hfix : h t ≤ t) : threshold h ≤ t :=
  sInf_le ⟨ht, hfix⟩

/-- Below the threshold a positive input is strictly raised.  This needs no hypothesis on the
map. -/
theorem lt_apply_of_lt_threshold (ht : 0 < t) (hlt : t < threshold h) : t < h t :=
  lt_of_not_ge fun hle => (threshold_le ht hle).not_gt hlt

namespace IsSubhomogeneous

/-- **Raising a positive pre-fixed point.**  For a subhomogeneous map, every point above a
positive pre-fixed point is pre-fixed. -/
theorem apply_le_of_le (hh : IsSubhomogeneous h) (ht : 0 < t) (hfix : h t ≤ t) (htz : t ≤ z) :
    h z ≤ z := by
  rcases eq_or_ne z ∞ with rfl | hz
  · exact le_top
  have htop : t ≠ ∞ := ne_top_of_le_ne_top hz htz
  have hc : 1 ≤ z / t := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl ht.ne') (Or.inl htop), one_mul]
    exact htz
  have hzt : z / t * t = z := ENNReal.div_mul_cancel ht.ne' htop
  calc h z = h (z / t * t) := by rw [hzt]
    _ ≤ z / t * h t := hh _ hc (ENNReal.div_ne_top hz ht.ne') t
    _ ≤ z / t * t := mul_le_mul_right hfix _
    _ = z := hzt

/-- **Positive pre-fixed points form an up-set.** -/
theorem isUpperSet (hh : IsSubhomogeneous h) : IsUpperSet {t | 0 < t ∧ h t ≤ t} :=
  fun _ _ htz ht => ⟨ht.1.trans_le htz, hh.apply_le_of_le ht.1 ht.2 htz⟩

/-- Above the threshold every input is pre-fixed. -/
theorem apply_le_of_threshold_lt (hh : IsSubhomogeneous h) (htt : threshold h < t) :
    h t ≤ t := by
  obtain ⟨s, hs, hst⟩ := sInf_lt_iff.1 htt
  exact hh.apply_le_of_le hs.1 hs.2 hst.le

/-- A map continuous at its threshold has the threshold as a pre-fixed point: the positive
pre-fixed points are closed. -/
theorem apply_threshold_le (hh : IsSubhomogeneous h) (hc : ContinuousAt h (threshold h)) :
    h (threshold h) ≤ threshold h := by
  rcases eq_or_ne (threshold h) ∞ with htop | htop
  · rw [htop]
    exact le_top
  have : (𝓝[>] threshold h).NeBot := nhdsGT_neBot_of_exists_gt ⟨∞, htop.lt_top⟩
  exact le_of_tendsto_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_id.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Ioi (threshold h)) fun _ hs =>
      hh.apply_le_of_threshold_lt hs)

/-- **The threshold theorem.**  For a subhomogeneous map continuous at a positive input `t`,
`t < h t` exactly when `t` lies below the threshold. -/
theorem lt_apply_iff_lt_threshold (hh : IsSubhomogeneous h) (hc : ContinuousAt h t)
    (ht : 0 < t) : t < h t ↔ t < threshold h := by
  refine ⟨fun hlt => lt_of_not_ge fun hle => ?_, lt_apply_of_lt_threshold ht⟩
  rcases hle.lt_or_eq with hlt' | heq
  · exact (hh.apply_le_of_threshold_lt hlt').not_gt hlt
  · rw [← heq] at hlt hc
    exact (hh.apply_threshold_le hc).not_gt hlt

/-- **The threshold theorem**, in pre-fixed form: a positive input at which a subhomogeneous map
is continuous is pre-fixed exactly when it lies above the threshold. -/
theorem apply_le_iff_threshold_le (hh : IsSubhomogeneous h) (hc : ContinuousAt h t)
    (ht : 0 < t) : h t ≤ t ↔ threshold h ≤ t := by
  rw [← not_lt, hh.lt_apply_iff_lt_threshold hc ht, not_lt]

/-- A positive threshold at which the map is continuous is a fixed point.  When the threshold is
`∞`, continuity at `∞` makes `∞` a fixed point. -/
theorem apply_threshold (hh : IsSubhomogeneous h) (hc : ContinuousAt h (threshold h))
    (h0 : 0 < threshold h) : h (threshold h) = threshold h := by
  refine le_antisymm (hh.apply_threshold_le hc) ?_
  have : (nhdsWithin (threshold h) (Iio (threshold h))).NeBot :=
    nhdsLT_neBot_of_exists_lt ⟨0, h0⟩
  refine le_of_tendsto_of_tendsto
    (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Iio (threshold h))))
    (hc.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsLT h0] with s hs
  exact (lt_apply_of_lt_threshold hs.1 hs.2).le

/-- **Uniform positivity.**  A nondecreasing subhomogeneous map continuous at `∞` is positive at
every positive input, or vanishes identically. -/
theorem pos_or_eq_zero (hh : IsSubhomogeneous h) (hmono : Monotone h) (hc : ContinuousAt h ∞) :
    (∀ y, 0 < y → 0 < h y) ∨ ∀ y, h y = 0 := by
  by_cases hzero : ∃ y, 0 < y ∧ y ≠ ∞ ∧ h y = 0
  · obtain ⟨y, hy, hytop, hhy⟩ := hzero
    have hfin : ∀ z, z ≠ ∞ → h z = 0 := by
      intro z hz
      rcases le_total z y with hzy | hyz
      · exact le_antisymm ((hmono hzy).trans hhy.le) zero_le
      · refine le_antisymm ?_ zero_le
        have hc1 : 1 ≤ z / y := by
          rw [ENNReal.le_div_iff_mul_le (Or.inl hy.ne') (Or.inl hytop), one_mul]
          exact hyz
        calc h z = h (z / y * y) := by rw [ENNReal.div_mul_cancel hy.ne' hytop]
          _ ≤ z / y * h y := hh _ hc1 (ENNReal.div_ne_top hz hy.ne') y
          _ = 0 := by rw [hhy, mul_zero]
    refine Or.inr fun z => ?_
    rcases eq_or_ne z ∞ with rfl | hz
    · have : (nhdsWithin (∞ : ℝ≥0∞) (Iio ∞)).NeBot :=
        nhdsLT_neBot_of_exists_lt ⟨0, ENNReal.zero_lt_top⟩
      refine tendsto_nhds_unique (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio ∞))) ?_
      exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall (s := Iio ∞)
        fun s hs => (hfin s (ne_of_lt hs)).symm)
    · exact hfin z hz
  · push Not at hzero
    refine Or.inl fun z hz => ?_
    rcases eq_or_ne z ∞ with rfl | hztop
    · exact (pos_iff_ne_zero.2 (hzero 1 zero_lt_one ENNReal.one_ne_top)).trans_le
        (hmono le_top)
    · exact pos_iff_ne_zero.2 (hzero z hz hztop)

end IsSubhomogeneous

/-- **Thresholds of Möbius maps.**  Let `h` agree on finite values with a nonnegative Möbius map
of matrix `M` and be continuous at its threshold.  A positive finite threshold is a root of the
fixed-point quadratic `M 1 0 * x ^ 2 + (M 1 1 - M 0 0) * x - M 0 1`, and that quadratic is not
the zero polynomial. -/
theorem threshold_isRoot_of_isNonnegMobius {h : ℝ≥0∞ → ℝ≥0∞}
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : ConcaveCrossing.IsNonnegMobius M)
    (hh : ∀ x, 0 ≤ x → h (ENNReal.ofReal x) = ENNReal.ofReal (ConcaveCrossing.mobius M x))
    (hc : ContinuousAt h (threshold h)) (h0 : 0 < threshold h) (htop : threshold h ≠ ∞) :
    InverseCoordinate.projectiveFixedPolynomial M (threshold h).toReal = 0 ∧
      (M 1 0 ≠ 0 ∨ M 1 1 ≠ M 0 0 ∨ M 0 1 ≠ 0) := by
  have hsub := isSubhomogeneous_of_isNonnegMobius hM hh
  have hp : 0 ≤ (threshold h).toReal := ENNReal.toReal_nonneg
  refine ⟨?_, ?_⟩
  · have hfix := hsub.apply_threshold hc h0
    rw [← ENNReal.ofReal_toReal htop, hh _ hp] at hfix
    have hmob : ConcaveCrossing.mobius M (threshold h).toReal = (threshold h).toReal :=
      (ENNReal.ofReal_eq_ofReal_iff (hM.mapsTo (Set.mem_Ici.2 hp)) hp).1 hfix
    exact (InverseCoordinate.projectiveStep_eq_self_iff (hM.denom_pos hp).ne').1 hmob
  · by_contra htriv
    push Not at htriv
    obtain ⟨h10, h11, h01⟩ := htriv
    have hhalf : threshold h / 2 < threshold h := ENNReal.half_lt_self h0.ne' htop
    have hhalfpos : 0 < threshold h / 2 := ENNReal.half_pos h0.ne'
    have hhalftop : threshold h / 2 ≠ ∞ := ENNReal.div_ne_top htop two_ne_zero
    have hid : h (threshold h / 2) = threshold h / 2 := by
      rw [← ENNReal.ofReal_toReal hhalftop, hh _ ENNReal.toReal_nonneg]
      congr 1
      simp only [ConcaveCrossing.mobius, h10, h01, zero_mul, zero_add, add_zero, h11]
      exact mul_div_cancel_left₀ _ (h11 ▸ hM.pos_11).ne'
    exact (threshold_le hhalfpos hid.le).not_gt hhalf

/-! ### Upper adjoints -/

section UpperAdjoint

variable {α β γ : Type*} [CompleteLattice α] [CompleteLattice β] [CompleteLattice γ]

/-- The upper adjoint of a map between complete lattices, `z ↦ sSup {y | f y ≤ z}`.  For maps
preserving suprema it is the upper adjoint of a Galois connection
(`Maths.Subhomogeneous.galoisConnection_upperAdjoint`); it is also called the residual. -/
def upperAdjoint (f : α → β) (z : β) : α :=
  sSup {y | f y ≤ z}

/-- **The upper adjoint of a map preserving suprema.** -/
theorem galoisConnection_upperAdjoint {f : α → β}
    (hf : ∀ s : Set α, f (sSup s) = sSup (f '' s)) : GaloisConnection f (upperAdjoint f) := by
  intro y z
  refine ⟨fun hyz => le_sSup hyz, fun hy => ?_⟩
  have hins : sSup (insert y {y | f y ≤ z}) = upperAdjoint f z := by
    rw [sSup_insert]
    exact sup_eq_right.2 hy
  have hfy : f y ≤ f (upperAdjoint f z) := by
    rw [← hins, hf, image_insert_eq]
    exact le_sSup (mem_insert _ _)
  refine hfy.trans ?_
  rw [upperAdjoint, hf]
  exact sSup_le fun _ ⟨_, hx, hxz⟩ => hxz ▸ hx

/-- **Uniqueness of upper adjoints.**  Every upper adjoint of `f` is given by the formula
`z ↦ sSup {y | f y ≤ z}`. -/
theorem upperAdjoint_eq_of_galoisConnection {f : α → β} {u : β → α}
    (hgc : GaloisConnection f u) : upperAdjoint f = u := by
  funext z
  refine le_antisymm (sSup_le fun _ hy => (hgc _ _).1 hy) (le_sSup ?_)
  exact (hgc _ _).2 le_rfl

/-- The upper adjoint of a map with an upper adjoint is an upper adjoint. -/
theorem galoisConnection_upperAdjoint_of_galoisConnection {f : α → β} {u : β → α}
    (hgc : GaloisConnection f u) : GaloisConnection f (upperAdjoint f) := by
  rwa [upperAdjoint_eq_of_galoisConnection hgc]

/-- **Upper adjoints compose in reverse order.** -/
theorem upperAdjoint_comp {f : α → β} {g : β → γ} {u : β → α} {v : γ → β}
    (hf : GaloisConnection f u) (hg : GaloisConnection g v) :
    upperAdjoint (g ∘ f) = upperAdjoint f ∘ upperAdjoint g := by
  rw [upperAdjoint_eq_of_galoisConnection hf, upperAdjoint_eq_of_galoisConnection hg]
  exact upperAdjoint_eq_of_galoisConnection (hf.compose hg)

/-- A map preserving the suprema of nonempty sets is monotone. -/
theorem monotone_of_preservesNonemptySSup {f : α → β}
    (hf : ∀ s : Set α, s.Nonempty → f (sSup s) = sSup (f '' s)) : Monotone f := by
  intro a b hab
  have hpair := hf {a, b} (insert_nonempty _ _)
  rw [sSup_pair, sup_eq_right.2 hab, image_pair, sSup_pair] at hpair
  exact hpair ▸ le_sup_left

/-- The explicit upper adjoint of `WithBot.map f`: the value at `⊥` is `⊥`, the value at a level
below `f ⊥` is `⊥`, and the value at any other level `z` is `sSup {y | f y ≤ z}`. -/
private def withBotUpper (f : α → β) [DecidableLE β] : WithBot β → WithBot α
  | ⊥ => ⊥
  | (z : β) => if f ⊥ ≤ z then ((sSup {y | f y ≤ z} : α) : WithBot α) else ⊥

private theorem galoisConnection_withBotUpper {f : α → β} [DecidableLE β]
    (hf : ∀ s : Set α, s.Nonempty → f (sSup s) = sSup (f '' s)) :
    GaloisConnection (WithBot.map f) (withBotUpper f) := by
  have hmono := monotone_of_preservesNonemptySSup hf
  intro x z
  induction x with
  | bot => simp
  | coe a =>
    induction z with
    | bot => simp [withBotUpper]
    | coe b =>
      simp only [WithBot.map_coe, WithBot.coe_le_coe, withBotUpper]
      split_ifs with hbot
      · rw [WithBot.coe_le_coe]
        refine ⟨fun hab => le_sSup hab, fun ha => (hmono ha).trans ?_⟩
        rw [hf _ ⟨⊥, hbot⟩]
        exact sSup_le fun _ ⟨_, hx, hxz⟩ => hxz ▸ hx
      · simp only [le_bot_iff, WithBot.coe_ne_bot, iff_false]
        exact fun hab => hbot ((hmono bot_le).trans hab)

/-- **Adjoining `⊥`.**  For a map preserving the suprema of nonempty sets, its lift fixing an
adjoined bottom element has the upper adjoint `z ↦ sSup {y | WithBot.map f y ≤ z}`. -/
theorem galoisConnection_withBotMap {f : α → β}
    (hf : ∀ s : Set α, s.Nonempty → f (sSup s) = sSup (f '' s)) :
    GaloisConnection (WithBot.map f) (upperAdjoint (WithBot.map f)) := by
  classical
  exact galoisConnection_upperAdjoint_of_galoisConnection (galoisConnection_withBotUpper hf)

open scoped Classical in
/-- The upper adjoint of a lifted map at a level `z`: `sSup {y | f y ≤ z}` when `f ⊥ ≤ z`, and
the adjoined `⊥`, meaning that no input qualifies, otherwise. -/
theorem upperAdjoint_withBotMap_coe {f : α → β}
    (hf : ∀ s : Set α, s.Nonempty → f (sSup s) = sSup (f '' s)) (z : β) :
    upperAdjoint (WithBot.map f) (z : WithBot β) =
      if f ⊥ ≤ z then ((upperAdjoint f z : α) : WithBot α) else ⊥ := by
  classical
  rw [upperAdjoint_eq_of_galoisConnection (galoisConnection_withBotUpper hf)]
  rfl

/-- The upper adjoint of a lifted map sends `⊥` to `⊥`. -/
theorem upperAdjoint_withBotMap_bot (f : α → β) :
    upperAdjoint (WithBot.map f) (⊥ : WithBot β) = ⊥ := by
  refine le_antisymm (sSup_le fun y hy => ?_) bot_le
  induction y with
  | bot => exact le_rfl
  | coe a => simp at hy

end UpperAdjoint

/-- A nondecreasing continuous map of complete linear orders preserves the suprema of nonempty
sets. -/
theorem preservesNonemptySSup_of_continuous {α β : Type*} [CompleteLinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [CompleteLinearOrder β] [TopologicalSpace β]
    [OrderClosedTopology β] {f : α → β} (hmono : Monotone f) (hc : Continuous f) :
    ∀ s : Set α, s.Nonempty → f (sSup s) = sSup (f '' s) :=
  fun _ hs => hmono.map_csSup_of_continuousAt hc.continuousAt hs

end Maths.Subhomogeneous

end
