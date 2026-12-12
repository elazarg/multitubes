/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Recursion.Subhomogeneous

/-!
# Lower comparison for clamped subhomogeneous maps

A nondecreasing subhomogeneous map of `[0, ∞]` preserves lower comparison by a factor in
`(0, 1]`. An upper clamp preserves the same comparison. For a nonnegative Möbius map with a
positive denominator coefficient `c`, a lower bound at inputs above `H > 0` is `a / c`
multiplied by `1 - d / (c * H)`. For a constant denominator, the linear term at `H` gives a
lower bound. A scaled pre-fixed point admits quantitative lower bounds from a chord, a
positive Möbius root, or the drift of an affine map.

## Main results

* `Maths.Subhomogeneous.IsSubhomogeneous.mul_le_apply_of_mul_le`: comparison by a factor in
  `(0, 1]` is preserved by a nondecreasing subhomogeneous map.
* `Maths.Subhomogeneous.IsSubhomogeneous.mul_inf_le_inf_apply_of_mul_le`: the same comparison
  after clamping from above.
* `Maths.Subhomogeneous.min_le_mul_clamp` and
  `Maths.Subhomogeneous.threshold_clamp_le`: comparison at infinity and a threshold bound
  pass to a map clamped between constants.
* `Maths.ConcaveCrossing.mobius_lower_bound_of_pos_c` and
  `Maths.ConcaveCrossing.mobius_lower_bound_of_zero_c`: explicit Möbius lower bounds on the
  inputs above a prescribed threshold.
* `Maths.ConcaveCrossing.lower_bound_of_scaled_le_of_chord`: the bound from the chord joining
  the value at zero and a positive fixed point.
* `Maths.ConcaveCrossing.mobius_root_shift_of_scaled_le`: the shift of the root bound when
  scaling a Möbius map that vanishes at zero.
* `Maths.ConcaveCrossing.lt_scaled_affine_of_one_lt_gain` and
  `Maths.ConcaveCrossing.unit_gain_lower_bound_of_scaled_le`: expanding and unit-gain affine
  estimates.
-/

@[expose] public section

namespace Maths.Subhomogeneous.IsSubhomogeneous

open scoped ENNReal

variable {f : ℝ≥0∞ → ℝ≥0∞} {r x y : ℝ≥0∞}

/-- A nondecreasing subhomogeneous map preserves lower comparison by a positive factor at
most one. -/
theorem mul_le_apply_of_mul_le (hf : IsSubhomogeneous f) (hmono : Monotone f)
    (hr : 0 < r) (hr1 : r ≤ 1) (hxy : r * x ≤ y) : r * f x ≤ f y := by
  have hrtop : r ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hr1
  have hrinv : 1 ≤ r⁻¹ := by simpa using ENNReal.inv_le_inv.2 hr1
  have hsub := hf r⁻¹ hrinv (ENNReal.inv_ne_top.2 hr.ne') (r * x)
  rw [← mul_assoc, ENNReal.inv_mul_cancel hr.ne' hrtop, one_mul] at hsub
  calc
    r * f x ≤ r * (r⁻¹ * f (r * x)) := mul_le_mul_right hsub r
    _ = f (r * x) := by rw [← mul_assoc, ENNReal.mul_inv_cancel hr.ne' hrtop, one_mul]
    _ ≤ f y := hmono hxy

/-- Applying the same upper clamp to both outputs preserves lower comparison by a positive
factor at most one. -/
theorem mul_inf_le_inf_apply_of_mul_le (hf : IsSubhomogeneous f) (hmono : Monotone f)
    (cap : ℝ≥0∞) (hr : 0 < r) (hr1 : r ≤ 1) (hxy : r * x ≤ y) :
    r * (cap ⊓ f x) ≤ cap ⊓ f y :=
  (hf.const_inf cap).mul_le_apply_of_mul_le (fun _ _ hab => inf_le_inf_left cap (hmono hab))
    hr hr1 hxy

end Maths.Subhomogeneous.IsSubhomogeneous

namespace Maths.Subhomogeneous

open scoped ENNReal

/-- Clamping both outputs preserves a truncated comparison with factor at least one. -/
theorem min_le_mul_clamp {K D x y : ℝ≥0∞} (low high : ℝ≥0∞)
    (hk : 1 ≤ K) (h : min D x ≤ K * y) :
    min D (min high (max low x)) ≤ K * min high (max low y) := by
  rw [mul_min, mul_max]
  refine le_min ((min_le_right _ _).trans
    ((min_le_left _ _).trans (le_mul_of_one_le_left' hk))) ?_
  refine (min_le_min le_rfl (min_le_right _ _)).trans ?_
  rcases le_total low x with hle | hle
  · rw [max_eq_right hle]
    exact h.trans (le_max_right _ _)
  · rw [max_eq_left hle]
    exact (min_le_right _ _).trans ((le_mul_of_one_le_left' hk).trans (le_max_left _ _))

/-- Suppose a bound on the input to a map implies an upper bound on its threshold.
Clamping the map preserves the implication when the threshold bound is positive and
dominates the bound on the output at the test point. -/
theorem threshold_clamp_le {f : ℝ≥0∞ → ℝ≥0∞} {low high x y z : ℝ≥0∞}
    (hs : IsSubhomogeneous f) (hc : ContinuousAt f z) (hz : 0 < z) (hy : y ≤ z)
    (ht : f x ≤ y → threshold f ≤ z) (h : min high (max low (f x)) ≤ y) :
    threshold (fun t => min high (max low (f t))) ≤ z := by
  apply threshold_le hz
  rcases min_le_iff.mp h with hu | hl
  · exact (min_le_left _ _).trans (hu.trans hy)
  refine (min_le_right _ _).trans (max_le ((le_max_left _ _).trans (hl.trans hy)) ?_)
  exact (hs.apply_le_iff_threshold_le hc hz).mpr (ht ((le_max_right _ _).trans hl))

end Maths.Subhomogeneous

namespace Maths.ConcaveCrossing

/-- For a positive denominator coefficient `c` and inputs `t ≥ H > 0`, the linear-fractional
value is at least `a / c` times `1 - d / (c * H)`. -/
theorem mobius_lower_bound_of_pos_c {a b c d H t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 < d) (hH : 0 < H) (ht : H ≤ t) :
    (1 - d / (c * H)) * (a / c) ≤ (a * t + b) / (c * t + d) := by
  have hcH := mul_pos hc hH
  have hden : 0 < c * t + d := add_pos (mul_pos hc (hH.trans_le ht)) hd
  have hdiv : d / (c * t + d) ≤ d / (c * H) :=
    div_le_div_of_nonneg_left hd.le hcH
      ((mul_le_mul_of_nonneg_left ht hc.le).trans (le_add_of_nonneg_right hd.le))
  calc
    (1 - d / (c * H)) * (a / c) ≤ (1 - d / (c * t + d)) * (a / c) :=
      mul_le_mul_of_nonneg_right (sub_le_sub_left hdiv 1) (div_nonneg ha hc.le)
    _ = (a * t) / (c * t + d) := by
      field_simp [hc.ne', hden.ne']
      ring
    _ ≤ (a * t + b) / (c * t + d) :=
      div_le_div_of_nonneg_right (le_add_of_nonneg_right hb) hden.le

/-- For a constant positive denominator and inputs above `H`, the linear term at `H` is a
lower bound for the affine value. -/
theorem mobius_lower_bound_of_zero_c {a b c d H t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c = 0) (hd : 0 < d) (ht : H ≤ t) :
    (a / d) * H ≤ (a * t + b) / (c * t + d) := by
  rw [hc, zero_mul, zero_add, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_left ht ha).trans (le_add_of_nonneg_right hb)) hd.le

/-- A point below a positive fixed point `p` that is pre-fixed after scaling by `s ∈ (0, 1]`
is bounded below by the estimate from the chord joining `(0, h 0)` and `(p, p)`. -/
theorem lower_bound_of_scaled_le_of_chord {h : ℝ → ℝ} {s p t : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hp : 0 < p) (hzero : 0 < h 0) (htp : t ≤ p)
    (hchord : t + (1 - t / p) * h 0 ≤ h t) (hpre : s * h t ≤ t) :
    (1 - (1 - s) * p / (s * h 0)) * p ≤ t := by
  have hscaled := (mul_le_mul_of_nonneg_left hchord hs.le).trans hpre
  have hle : (1 - t / p) * (s * h 0) ≤ (1 - s) * t := by
    nlinarith only [hscaled]
  have hratio : 1 - t / p ≤ (1 - s) * p / (s * h 0) :=
    (le_div_iff₀ (mul_pos hs hzero)).2
      (hle.trans (mul_le_mul_of_nonneg_left htp (sub_nonneg.2 hs1)))
  exact (le_div_iff₀ hp).1 (by linarith only [hratio])

/-- At a positive pre-fixed point of the scaled Möbius map `t ↦ s * (a * t / (c * t + d))`,
the unscaled root `(a - d) / c` gives a lower bound after subtracting `(1 - s) * (a / c)`. -/
theorem mobius_root_shift_of_scaled_le {a c d s t : ℝ}
    (hc : 0 < c) (hd : 0 < d) (ht : 0 < t) (hpre : s * (a * t / (c * t + d)) ≤ t) :
    (a - d) / c - (1 - s) * (a / c) ≤ t := by
  have hden := add_pos (mul_pos hc ht) hd
  rw [← mul_div_assoc, div_le_iff₀ hden, ← mul_assoc, mul_comm t (c * t + d)] at hpre
  have hcoef := (mul_le_mul_iff_left₀ ht).1 hpre
  calc
    (a - d) / c - (1 - s) * (a / c) = (s * a - d) / c := by
      rw [← mul_div_assoc, ← sub_div]
      congr 1
      ring
    _ ≤ t := (div_le_iff₀ hc).2 (by linarith only [hcoef])

/-- An affine map with nonnegative drift and scaled gain above one strictly raises every
positive input after scaling. -/
theorem lt_scaled_affine_of_one_lt_gain {s g b t : ℝ}
    (hs : 0 ≤ s) (hb : 0 ≤ b) (ht : 0 < t) (hgain : 1 < s * g) :
    t < s * (g * t + b) := by
  have hmul := mul_lt_mul_of_pos_right hgain ht
  have hdrift := mul_nonneg hs hb
  nlinarith only [hmul, hdrift]

/-- For a unit-gain affine map, scaled pre-fixedness bounds the scaled drift by the product of
the scale loss and the input. -/
theorem unit_gain_drift_le_of_scaled_le {s b t : ℝ} (hpre : s * (t + b) ≤ t) :
    s * b ≤ (1 - s) * t := by
  nlinarith only [hpre]

/-- A pre-fixed point of the unit-gain affine map scaled by `s < 1` is at least the scaled
drift divided by `1 - s`. -/
theorem unit_gain_lower_bound_of_scaled_le {s b t : ℝ} (hs : s < 1)
    (hpre : s * (t + b) ≤ t) : s * b / (1 - s) ≤ t := by
  rw [div_le_iff₀ (sub_pos.2 hs), mul_comm t]
  exact unit_gain_drift_le_of_scaled_le hpre

end Maths.ConcaveCrossing
