/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.EquilibriumCount

/-!
# Upper comparison for a clipped min-max Bellman operator

A finite family satisfying a clipped Bellman upper inequality lies below a positive
pre-fixed point of the original operator when the net scaling is strictly below one.

## Main results

* `Maths.Transport.le_of_clipped_minMaxBellman`: the upper comparison with the original
  min-max Bellman operator.
-/

@[expose] public section

namespace Maths.Transport

open Subhomogeneous
open scoped ENNReal

variable {V E : Type*} {G : EdgeGraph V E} {T : Transport G fun _ : V => ℝ≥0∞}
variable [Finite V] [Finite E] {isMax : V → Prop} {lower upper x w : V → ℝ≥0∞}

/-- A finite family bounded by a scaled, clipped Bellman round is below any positive pre-fixed
point of the original operator that dominates the scaled lower clamp, when the net scale of
the round is strictly below one. -/
theorem le_of_clipped_minMaxBellman (hm : T.IsMonotone)
    (hs : ∀ e, IsSubhomogeneous (T.edgeMap e)) {lam alpha floor cap : ℝ≥0∞}
    (hxpos : ∀ i, 0 < x i) (hwfin : ∀ i, w i ≠ ∞)
    (hx : T.minMaxBellman isMax lower upper x ≤ x)
    (hfloor : ∀ i, lam * floor ≤ x i) (hscale : lam * alpha < 1)
    (hw : ∀ i, w i ≤ lam * min cap (max floor (alpha * T.minMaxBellman isMax lower upper w i))) :
    w ≤ x := by
  classical
  by_contra hle
  let D : Set V := {i | x i < w i}
  have hD : D.Nonempty := by
    by_contra hempty
    exact hle fun i => le_of_not_gt fun hi => hempty ⟨i, hi⟩
  obtain ⟨i, hi, hmax⟩ := D.toFinite.toFinset.exists_max_image (fun i => w i / x i)
    (by simpa using hD)
  have hi : x i < w i := (Set.Finite.mem_toFinset _).mp hi
  have hxi := ne_top_of_le_ne_top (hwfin i) hi.le
  let r := w i / x i
  have hr : 1 ≤ r := (ENNReal.le_div_iff_mul_le (.inl (hxpos i).ne') (.inl hxi)).2
    (by simpa using hi.le)
  have hrtop : r ≠ ∞ := ENNReal.div_ne_top (hwfin i) (hxpos i).ne'
  have hcompare : ∀ j, w j ≤ r * x j := by
    intro j
    rcases le_or_gt (w j) (x j) with hj | hj
    · exact hj.trans (le_mul_of_one_le_left' hr)
    have hxj := ne_top_of_le_ne_top (hwfin j) hj.le
    exact (ENNReal.div_le_iff (hxpos j).ne' hxj).mp
      (hmax j ((Set.Finite.mem_toFinset _).mpr hj))
  have hratio : r * x i = w i := ENNReal.div_mul_cancel (hxpos i).ne' hxi
  have hB : T.minMaxBellman isMax lower upper w i ≤ w i := by
    calc
      _ ≤ T.minMaxBellman isMax lower upper (fun j => r * x j) i :=
        hm.monotone_minMaxBellman isMax lower upper hcompare i
      _ ≤ r * T.minMaxBellman isMax lower upper x i :=
        minMaxBellman_mul_le hs isMax lower upper x hr hrtop i
      _ ≤ w i := hratio ▸ mul_le_mul_right (hx i) r
  have hb : lam * (alpha * T.minMaxBellman isMax lower upper w i) < w i := by
    calc
      _ ≤ lam * (alpha * w i) := mul_le_mul_right (mul_le_mul_right hB alpha) lam
      _ < w i := by
        simpa only [mul_assoc, one_mul] using
          ENNReal.mul_lt_mul_left ((hxpos i).trans hi).ne' (hwfin i) hscale
  have hw' := (hw i).trans (mul_le_mul_right (min_le_right _ _) lam)
  rw [mul_max] at hw'
  exact (max_lt_iff.mpr ⟨(hfloor i).trans_lt hi, hb⟩).not_ge hw'

end Maths.Transport
