/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Upper comparison for a Möbius cycle map

An approximate pre-fixed inequality at a positive input of a Möbius map implies an exact
pre-fixed inequality at a larger input. The required increase is controlled by a bound on
the original input and denominator constant, together with a gap in the coefficients.

## Main results

* `Maths.ConcaveCrossing.mobius_mul_le_of_div_le_mul`: an explicit comparison for a cycle map
  with either zero intercept or a numerator constant bounded below by one.
-/

@[expose] public section

namespace Maths.ConcaveCrossing

/-- An approximate pre-fixed point of a Möbius map becomes a pre-fixed point after multiplication
by `K`, when `K - 1` dominates the residual factor `R - 1` by the stated coefficient bound. -/
theorem mobius_mul_le_of_div_le_mul {a b c d t R K H Z : ℝ}
    (hb : 0 ≤ b) (hbsep : b = 0 ∨ 1 ≤ b) (hc : 0 ≤ c) (hd : 0 < d) (hdZ : d ≤ Z)
    (hgap : d < a → 1 ≤ a - d) (ht : 0 < t) (htH : t ≤ H) (hH : 1 ≤ H)
    (hR : 1 ≤ R) (hR' : R ≤ 2) (hK : 1 ≤ K) (hK' : K ≤ 2)
    (hsmall : (R - 1) * Z ≤ 1 / 2) (hboost : (R - 1) * (1 + 4 * H * Z) ≤ K - 1)
    (h : (a * t + b) / (c * t + d) ≤ R * t) :
    (a * (K * t) + b) / (c * (K * t) + d) ≤ K * t := by
  have hnorm (s r : ℝ) (hs : 0 < s) :
      (a * s + b) / (c * s + d) ≤ r * s ↔ a + b / s ≤ r * (c * s + d) := by
    have hden : 0 < c * s + d := add_pos_of_nonneg_of_pos (mul_nonneg hc hs.le) hd
    have hnum : a * s + b = (a + b / s) * s := by
      rw [add_mul, div_mul_cancel₀ _ hs.ne']
    have hmul : r * s * (c * s + d) = (r * (c * s + d)) * s := by ring
    rw [div_le_iff₀ hden, hnum, hmul, mul_le_mul_iff_left₀ hs]
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hKt : 0 < K * t := mul_pos hKpos ht
  have hres := (hnorm t R ht).mp h
  suffices hle : a + b / (K * t) ≤ c * (K * t) + d by
    simpa only [one_mul] using (hnorm (K * t) 1 hKt).mpr (by simpa only [one_mul] using hle)
  by_contra! hlt
  have hratio : b / t = K * (b / (K * t)) := by
    field_simp [ht.ne', hKpos.ne']
  have hstrict : (K - 1) * (c * t + b / (K * t)) < (R - 1) * (c * t + d) := by
    rw [hratio] at hres
    linarith only [hres, hlt]
  have hct : 0 ≤ c * t := mul_nonneg hc ht.le
  have hbdiv : 0 ≤ b / (K * t) := div_nonneg hb hKt.le
  have hsum : 0 ≤ c * t + b / (K * t) := add_nonneg hct hbdiv
  have hHpos : 0 ≤ H := zero_le_one.trans hH
  have hfactor : 1 ≤ (4 * H) * (c * t + b / (K * t)) := by
    rcases hbsep with rfl | hb1
    · have hda : d < a := by
        simpa only [zero_div, add_zero] using
          (le_add_of_nonneg_left (mul_nonneg hc hKt.le)).trans_lt hlt
      have hbudget : (R - 1) * d ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left hdZ (sub_nonneg.mpr hR)).trans hsmall
      have hRct : 1 / 2 ≤ R * (c * t) := by
        simp only [zero_div, add_zero] at hres
        linarith only [hgap hda, hres, hbudget]
      have htwo : 1 / 2 ≤ 2 * (c * t) := hRct.trans (mul_le_mul_of_nonneg_right hR' hct)
      have hfour : 1 ≤ 4 * (c * t) := by linarith
      calc
        1 ≤ 4 * (c * t) := hfour
        _ = 4 * 1 * (c * t) := by rw [mul_one]
        _ ≤ (4 * H) * (c * t + 0 / (K * t)) := by
          rw [zero_div, add_zero]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH (by norm_num)) hct
    · have hKtH : K * t ≤ 2 * H := (mul_le_mul_of_nonneg_right hK' ht.le).trans
        (mul_le_mul_of_nonneg_left htH (by norm_num))
      have hbmul : 1 ≤ (b / (K * t)) * (K * t) := by
        simpa only [div_mul_cancel₀ _ hKt.ne'] using hb1
      calc
        1 ≤ (b / (K * t)) * (K * t) := hbmul
        _ ≤ (b / (K * t)) * (2 * H) := mul_le_mul_of_nonneg_left hKtH hbdiv
        _ = (2 * H) * (b / (K * t)) := mul_comm _ _
        _ ≤ (4 * H) * (c * t + b / (K * t)) :=
          mul_le_mul (by linarith) (le_add_of_nonneg_left hct) hbdiv (by positivity)
  have hd' : d ≤ Z * ((4 * H) * (c * t + b / (K * t))) :=
    hdZ.trans (le_mul_of_one_le_right (hd.le.trans hdZ) hfactor)
  have hden : c * t + d ≤ (1 + 4 * H * Z) * (c * t + b / (K * t)) := by
    calc
      _ ≤ (c * t + b / (K * t)) + Z * ((4 * H) * (c * t + b / (K * t))) :=
        add_le_add (le_add_of_nonneg_right hbdiv) hd'
      _ = _ := by ring
  apply hstrict.not_ge
  calc
    _ ≤ (R - 1) * ((1 + 4 * H * Z) * (c * t + b / (K * t))) :=
      mul_le_mul_of_nonneg_left hden (sub_nonneg.mpr hR)
    _ = ((R - 1) * (1 + 4 * H * Z)) * (c * t + b / (K * t)) := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hboost hsum

end Maths.ConcaveCrossing
