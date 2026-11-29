/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Recursion.ConcaveCrossing
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Slope

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Losses of Möbius maps in logarithmic coordinates

Read in logarithmic coordinates, the linear-fractional map of a matrix `!![a, b; c, d]` with
`a, d > 0` and `b, c ≥ 0` is the *log-Möbius map*

  `f s = log ((a * exp s + b) / (c * exp s + d))`

(`Maths.LogMobius.logMobius`).  Its derivative is `1 - λ s`, where the *loss*

  `λ s = b / (a * exp s + b) + c * exp s / (c * exp s + d)`

(`Maths.LogMobius.loss`, `Maths.LogMobius.hasDerivAt_logMobius`) is a sum of two terms in
`[0, 1)`.  It is positive exactly when `b > 0` or `c > 0`
(`Maths.LogMobius.loss_pos_iff`), and at most `1`, so that `f` is nondecreasing, when the
determinant `a * d - b * c` is nonnegative (`Maths.LogMobius.loss_le_one`).  So for a
nonnegative Möbius map that is neither linear nor constant, `0 < λ ≤ 1`.

**Losses change slowly.**  Moving `s` by `r` changes `exp s` by at most the factor `exp |r|`, and
each summand of the loss changes by at most the same factor, so
`λ s' ≤ exp |s' - s| * λ s` (`Maths.LogMobius.loss_le_exp_mul`).

**Secant slopes.**  By the mean value theorem, the secant slope `B` of `f` between `s` and `s'`
is `1 - λ ξ` at a point `ξ` between them (`Maths.LogMobius.exists_slope_eq_one_sub_loss`).
Hence the deficit `1 - B` is within the factor `exp |s' - s|` of the loss at either endpoint
(`Maths.LogMobius.one_sub_slope_le`, `Maths.LogMobius.loss_le_exp_mul_one_sub_slope`), and
within the factor `e` when `|s' - s| ≤ 1`
(`Maths.LogMobius.exp_neg_one_mul_loss_le_one_sub_slope`,
`Maths.LogMobius.one_sub_slope_le_exp_one_mul_loss`).  The secant slope lies in `[0, 1]`, and
below `1` when the loss is positive (`Maths.LogMobius.slope_nonneg`,
`Maths.LogMobius.slope_lt_one`).

## Main definitions

* `Maths.LogMobius.logMobius`: the linear-fractional map of a matrix in logarithmic coordinates.
* `Maths.LogMobius.loss`: one minus its derivative.

## Main results

* `Maths.LogMobius.hasDerivAt_logMobius`: the derivative is `1 - loss`.
* `Maths.LogMobius.loss_nonneg`, `Maths.LogMobius.loss_pos_iff`, `Maths.LogMobius.loss_le_one`:
  the range of the loss.
* `Maths.LogMobius.loss_le_exp_mul`: the loss changes by at most the factor `exp |s' - s|`.
* `Maths.LogMobius.exists_slope_eq_one_sub_loss`, `Maths.LogMobius.one_sub_slope_le`,
  `Maths.LogMobius.loss_le_exp_mul_one_sub_slope`: **the secant deficit and the loss**.
* `Maths.LogMobius.exp_neg_one_mul_loss_le_one_sub_slope`,
  `Maths.LogMobius.one_sub_slope_le_exp_one_mul_loss`: the same within the factor `e` for
  displacements at most `1`.
* `Maths.LogMobius.slope_nonneg`, `Maths.LogMobius.slope_le_one`, `Maths.LogMobius.slope_lt_one`:
  the secant slope lies in `[0, 1]`, and below `1` for a positive loss.

## Tags

Möbius transformation, linear-fractional map, logarithmic coordinates, mean value theorem,
secant slope, contraction rate
-/

@[expose] public section

noncomputable section

open Set

namespace Maths.LogMobius

open ConcaveCrossing

/-- The log-Möbius map of a matrix: its linear-fractional map read in logarithmic coordinates,
`s ↦ log (mobius M (exp s))`. -/
def logMobius (M : Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ) : ℝ :=
  Real.log (mobius M (Real.exp s))

/-- The loss of the log-Möbius map of `!![a, b; c, d]` at `s`:
`b / (a * exp s + b) + c * exp s / (c * exp s + d)`, one minus its derivative. -/
def loss (M : Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ) : ℝ :=
  M 0 1 / (M 0 0 * Real.exp s + M 0 1) + M 1 0 * Real.exp s / (M 1 0 * Real.exp s + M 1 1)

variable {M : Matrix (Fin 2) (Fin 2) ℝ}

section Positive

variable (ha : 0 < M 0 0) (hb : 0 ≤ M 0 1) (hc : 0 ≤ M 1 0) (hd : 0 < M 1 1)
include ha hb hc hd

omit hc hd in
private theorem num_pos (s : ℝ) : 0 < M 0 0 * Real.exp s + M 0 1 := by
  have := Real.exp_pos s
  positivity

omit ha hb in
private theorem den_pos (s : ℝ) : 0 < M 1 0 * Real.exp s + M 1 1 := by
  have := Real.exp_pos s
  positivity

/-- **The derivative.**  For `a, d > 0` and `b, c ≥ 0`, the log-Möbius map has derivative
`1 - loss M s` at every `s`. -/
theorem hasDerivAt_logMobius (s : ℝ) : HasDerivAt (logMobius M) (1 - loss M s) s := by
  have hfun : logMobius M = fun s => Real.log (M 0 0 * Real.exp s + M 0 1) -
      Real.log (M 1 0 * Real.exp s + M 1 1) := funext fun s => by
    rw [logMobius, mobius, Real.log_div (num_pos ha hb s).ne' (den_pos hc hd s).ne']
  have h1 := (((Real.hasDerivAt_exp s).const_mul (M 0 0)).add_const (M 0 1)).log
    (num_pos ha hb s).ne'
  have h2 := (((Real.hasDerivAt_exp s).const_mul (M 1 0)).add_const (M 1 1)).log
    (den_pos hc hd s).ne'
  rw [hfun]
  convert h1.sub h2 using 1
  have := num_pos ha hb s
  have := den_pos hc hd s
  rw [loss]
  field_simp
  ring

/-- The loss is nonnegative. -/
theorem loss_nonneg (s : ℝ) : 0 ≤ loss M s := by
  have := num_pos ha hb s
  have := den_pos hc hd s
  have := Real.exp_pos s
  rw [loss]
  positivity

/-- **Positive loss.**  The loss is positive exactly when `b > 0` or `c > 0`, that is, when the
map is not linear. -/
theorem loss_pos_iff (s : ℝ) : 0 < loss M s ↔ 0 < M 0 1 ∨ 0 < M 1 0 := by
  have hn := num_pos ha hb s
  have hden := den_pos hc hd s
  have he := Real.exp_pos s
  have t1 : 0 ≤ M 0 1 / (M 0 0 * Real.exp s + M 0 1) := by positivity
  have t2 : 0 ≤ M 1 0 * Real.exp s / (M 1 0 * Real.exp s + M 1 1) := by positivity
  constructor
  · intro h
    by_contra! hbc
    have hb0 : M 0 1 = 0 := le_antisymm hbc.1 hb
    have hc0 : M 1 0 = 0 := le_antisymm hbc.2 hc
    simp [loss, hb0, hc0] at h
  · rintro (h | h)
    · have : 0 < M 0 1 / (M 0 0 * Real.exp s + M 0 1) := by positivity
      rw [loss]
      linarith
    · have : 0 < M 1 0 * Real.exp s / (M 1 0 * Real.exp s + M 1 1) := by positivity
      rw [loss]
      linarith

/-- **Loss at most one.**  If moreover the determinant is nonnegative, the loss is at most `1`:
the log-Möbius map is nondecreasing. -/
theorem loss_le_one (hdet : M 0 1 * M 1 0 ≤ M 0 0 * M 1 1) (s : ℝ) : loss M s ≤ 1 := by
  have hn := num_pos ha hb s
  have hden := den_pos hc hd s
  have he := Real.exp_pos s
  rw [loss, div_add_div _ _ hn.ne' hden.ne', div_le_one (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hdet he.le]

/-- **The loss changes slowly.**  Moving the argument from `s` to `s'` multiplies the loss by at
most `exp |s' - s|`. -/
theorem loss_le_exp_mul (s s' : ℝ) : loss M s' ≤ Real.exp |s' - s| * loss M s := by
  set K := Real.exp |s' - s|
  set E := Real.exp s
  set E' := Real.exp s'
  have hK : 1 ≤ K := Real.one_le_exp (abs_nonneg _)
  have hE := Real.exp_pos s
  have hE' := Real.exp_pos s'
  have hE'E : E' ≤ K * E := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [le_abs_self (s' - s)])
  have hEE' : E ≤ K * E' := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [neg_abs_le (s' - s)])
  have hn := num_pos ha hb s
  have hn' := num_pos ha hb s'
  have hden := den_pos hc hd s
  have hden' := den_pos hc hd s'
  have h1 : M 0 1 / (M 0 0 * E' + M 0 1) ≤ K * (M 0 1 / (M 0 0 * E + M 0 1)) := by
    rw [mul_div_assoc', div_le_div_iff₀ hn' hn]
    have : M 0 0 * E ≤ M 0 0 * (K * E') := mul_le_mul_of_nonneg_left hEE' ha.le
    have : M 0 1 ≤ K * M 0 1 := le_mul_of_one_le_left hb hK
    nlinarith
  have h2 : M 1 0 * E' / (M 1 0 * E' + M 1 1) ≤ K * (M 1 0 * E / (M 1 0 * E + M 1 1)) := by
    rw [mul_div_assoc', div_le_div_iff₀ hden' hden]
    have hX : M 1 0 * E' ≤ K * (M 1 0 * E) := by
      nlinarith [mul_le_mul_of_nonneg_left hE'E hc]
    have hXX : (M 1 0 * E') * (M 1 0 * E) ≤ K * ((M 1 0 * E') * (M 1 0 * E)) :=
      le_mul_of_one_le_left (by positivity) hK
    nlinarith [mul_le_mul_of_nonneg_right hX hd.le]
  rw [loss, loss, mul_add]
  linarith

/-- **Mean value form.**  Between two distinct points the secant slope of the log-Möbius map is
`1 - loss M ξ` at a point `ξ` with `|ξ - s| ≤ |s' - s|`. -/
theorem exists_slope_eq_one_sub_loss {s s' : ℝ} (hss' : s ≠ s') :
    ∃ ξ, |ξ - s| ≤ |s' - s| ∧ slope (logMobius M) s s' = 1 - loss M ξ := by
  have hderiv := hasDerivAt_logMobius ha hb hc hd
  have hcont : ∀ a b : ℝ, ContinuousOn (logMobius M) (Icc a b) := fun a b x _ =>
    (hderiv x).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne hss' with h | h
  · obtain ⟨ξ, ⟨h1, h2⟩, hξ⟩ := exists_hasDerivAt_eq_slope (logMobius M)
      (fun x => 1 - loss M x) h (hcont s s') fun x _ => hderiv x
    refine ⟨ξ, ?_, by rw [slope_def_field, hξ]⟩
    rw [abs_of_pos (by linarith : 0 < ξ - s), abs_of_pos (by linarith : 0 < s' - s)]
    linarith
  · obtain ⟨ξ, ⟨h1, h2⟩, hξ⟩ := exists_hasDerivAt_eq_slope (logMobius M)
      (fun x => 1 - loss M x) h (hcont s' s) fun x _ => hderiv x
    refine ⟨ξ, ?_, by rw [slope_comm, slope_def_field, hξ]⟩
    rw [abs_of_neg (by linarith : ξ - s < 0), abs_of_neg (by linarith : s' - s < 0)]
    linarith

/-- **Secant deficit from above.**  Between two distinct points, one minus the secant slope of
the log-Möbius map is at most `exp |s' - s|` times the loss at `s`. -/
theorem one_sub_slope_le {s s' : ℝ} (hss' : s ≠ s') :
    1 - slope (logMobius M) s s' ≤ Real.exp |s' - s| * loss M s := by
  obtain ⟨ξ, hξ, heq⟩ := exists_slope_eq_one_sub_loss ha hb hc hd hss'
  rw [heq, sub_sub_cancel]
  calc loss M ξ ≤ Real.exp |ξ - s| * loss M s := loss_le_exp_mul ha hb hc hd s ξ
    _ ≤ Real.exp |s' - s| * loss M s :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hξ) (loss_nonneg ha hb hc hd s)

/-- **Secant deficit from below.**  Between two distinct points, the loss at `s` is at most
`exp |s' - s|` times one minus the secant slope of the log-Möbius map. -/
theorem loss_le_exp_mul_one_sub_slope {s s' : ℝ} (hss' : s ≠ s') :
    loss M s ≤ Real.exp |s' - s| * (1 - slope (logMobius M) s s') := by
  obtain ⟨ξ, hξ, heq⟩ := exists_slope_eq_one_sub_loss ha hb hc hd hss'
  rw [heq, sub_sub_cancel]
  calc loss M s ≤ Real.exp |s - ξ| * loss M ξ := loss_le_exp_mul ha hb hc hd ξ s
    _ ≤ Real.exp |s' - s| * loss M ξ := by
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (loss_nonneg ha hb hc hd ξ)
      rwa [abs_sub_comm]

/-- **Within the factor `e`, from below.**  For `0 < |s' - s| ≤ 1`, one minus the secant slope
is at least `e⁻¹` times the loss at `s`. -/
theorem exp_neg_one_mul_loss_le_one_sub_slope {s s' : ℝ} (hss' : s ≠ s') (h1 : |s' - s| ≤ 1) :
    Real.exp (-1) * loss M s ≤ 1 - slope (logMobius M) s s' := by
  have h := loss_le_exp_mul_one_sub_slope ha hb hc hd hss'
  have hpos : 0 ≤ 1 - slope (logMobius M) s s' := by
    obtain ⟨ξ, -, heq⟩ := exists_slope_eq_one_sub_loss ha hb hc hd hss'
    rw [heq, sub_sub_cancel]
    exact loss_nonneg ha hb hc hd ξ
  have h' : loss M s ≤ Real.exp 1 * (1 - slope (logMobius M) s s') :=
    h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h1) hpos)
  calc Real.exp (-1) * loss M s ≤ Real.exp (-1) * (Real.exp 1 * (1 - slope (logMobius M) s s')) :=
        mul_le_mul_of_nonneg_left h' (Real.exp_pos _).le
    _ = 1 - slope (logMobius M) s s' := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- **Within the factor `e`, from above.**  For `0 < |s' - s| ≤ 1`, one minus the secant slope
is at most `e` times the loss at `s`. -/
theorem one_sub_slope_le_exp_one_mul_loss {s s' : ℝ} (hss' : s ≠ s') (h1 : |s' - s| ≤ 1) :
    1 - slope (logMobius M) s s' ≤ Real.exp 1 * loss M s :=
  (one_sub_slope_le ha hb hc hd hss').trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h1) (loss_nonneg ha hb hc hd s))

/-- **Secant slopes are at most one.** -/
theorem slope_le_one {s s' : ℝ} (hss' : s ≠ s') : slope (logMobius M) s s' ≤ 1 := by
  obtain ⟨ξ, -, heq⟩ := exists_slope_eq_one_sub_loss ha hb hc hd hss'
  rw [heq]
  linarith [loss_nonneg ha hb hc hd ξ]

/-- **Secant slopes are below one for a positive loss**, that is, when `b > 0` or `c > 0`. -/
theorem slope_lt_one (hbc : 0 < M 0 1 ∨ 0 < M 1 0) {s s' : ℝ} (hss' : s ≠ s') :
    slope (logMobius M) s s' < 1 := by
  obtain ⟨ξ, -, heq⟩ := exists_slope_eq_one_sub_loss ha hb hc hd hss'
  rw [heq]
  linarith [(loss_pos_iff ha hb hc hd ξ).2 hbc]

/-- **Secant slopes are nonnegative** for a nonnegative determinant. -/
theorem slope_nonneg (hdet : M 0 1 * M 1 0 ≤ M 0 0 * M 1 1) {s s' : ℝ} (hss' : s ≠ s') :
    0 ≤ slope (logMobius M) s s' := by
  obtain ⟨ξ, -, heq⟩ := exists_slope_eq_one_sub_loss ha hb hc hd hss'
  rw [heq]
  linarith [loss_le_one ha hb hc hd hdet ξ]

end Positive

end Maths.LogMobius
