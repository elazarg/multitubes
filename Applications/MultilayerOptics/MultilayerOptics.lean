/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Recursion.ConcaveCrossing
public import Maths.Multitubes.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Diffuse reflectance along a stack of sheets

At one wavelength a passive symmetric sheet acts on the reflectance of its backing by the
scalar incoherent adding law. In finite reflectance odds, a sheet with reflectance below one
acts by a nonnegative Möbius map. Along a walk of permitted sheet additions the composite
of the odds maps gives the physical reflectance after changing coordinates.

## Main definitions

* `MultilayerOptics.Sheet` gives the passive reflection and transmission coefficients.
* `MultilayerOptics.Sheet.addTo` gives the reflectance after a sheet is added to a backing.
* `MultilayerOptics.Sheet.oddsMatrix` represents the sheet in reflectance odds.

## Main results

* `MultilayerOptics.Sheet.isNonnegMobius` gives the coefficient and determinant conditions.
* `MultilayerOptics.Sheet.addTo_fromOdds` relates the optical adding law to the Möbius map.
* `MultilayerOptics.walkMap_fromOdds` carries this equality along every permitted stack.
-/

@[expose] public section

noncomputable section

namespace MultilayerOptics

open Maths Maths.ConcaveCrossing

/-- Coefficients of a passive symmetric sheet at a fixed wavelength. -/
structure Sheet where
  /-- Reflectance from either side. -/
  r : ℝ
  /-- Transmittance from either side. -/
  t : ℝ
  /-- Reflectance is nonnegative. -/
  r_nonneg : 0 ≤ r
  /-- Transmittance is nonnegative. -/
  t_nonneg : 0 ≤ t
  /-- Passivity bounds the outgoing flux. -/
  passive : r + t ≤ 1

/-- Convert finite nonnegative odds to reflectance. -/
def fromOdds (z : ℝ) : ℝ := z / (z + 1)

/-- Reflectance of a sheet on a backing of reflectance `R`. -/
def Sheet.addTo (s : Sheet) (R : ℝ) : ℝ := s.r + s.t ^ 2 * R / (1 - s.r * R)

/-- A perfectly reflecting sheet has reflectance one on every backing. -/
theorem Sheet.addTo_of_perfect (s : Sheet) (hr : s.r = 1) (R : ℝ) : s.addTo R = 1 := by
  have ht : s.t = 0 := by linarith [s.passive, s.t_nonneg]
  simp [Sheet.addTo, hr, ht]

/-- Matrix of the sheet map in reflectance odds. -/
def Sheet.oddsMatrix (s : Sheet) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![s.r * (1 - s.r) + s.t ^ 2, s.r; (1 - s.r) ^ 2 - s.t ^ 2, 1 - s.r]

/-- The determinant in odds coordinates equals the square of transmittance. -/
theorem Sheet.det_oddsMatrix (s : Sheet) : s.oddsMatrix.det = s.t ^ 2 := by
  simp [Sheet.oddsMatrix, Matrix.det_fin_two]
  ring

/-- A passive sheet of reflectance below one gives a nonnegative Möbius map. -/
theorem Sheet.isNonnegMobius (s : Sheet) (hr : s.r < 1) : IsNonnegMobius s.oddsMatrix := by
  have h : s.t ≤ 1 - s.r := by linarith [s.passive]
  refine ⟨?_, s.r_nonneg, ?_, sub_pos.mpr hr, ?_⟩
  · exact add_nonneg (mul_nonneg s.r_nonneg (sub_nonneg.mpr hr.le)) (sq_nonneg _)
  · exact sub_nonneg.mpr (pow_le_pow_left₀ s.t_nonneg h 2)
  · rw [s.det_oddsMatrix]
    exact sq_nonneg _

/-- The adding law on a finite-odds backing agrees with the Möbius map in odds. -/
theorem Sheet.addTo_fromOdds (s : Sheet) (hr : s.r < 1) {z : ℝ} (hz : 0 ≤ z) :
    s.addTo (fromOdds z) = fromOdds (mobius s.oddsMatrix z) := by
  have hz1 : z + 1 ≠ 0 := by positivity
  have hd := ((s.isNonnegMobius hr).denom_pos hz).ne'
  rw [Sheet.addTo, fromOdds, ← mul_div_assoc, ← mul_div_assoc, one_sub_div hz1,
    div_div_div_cancel_right₀ hz1]
  have hpos : 0 < z + 1 - s.r * z := by nlinarith [mul_nonneg (sub_pos.mpr hr).le hz]
  rw [add_div' _ _ _ hpos.ne', fromOdds, mobius, div_add_one hd, div_div_div_cancel_right₀ hd]
  dsimp only [Sheet.oddsMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  congr 1 <;> ring

variable {V E : Type*} {G : EdgeGraph V E}

/-- Each edge adds its sheet to the current backing. -/
def stackTransport (G : EdgeGraph V E) (sheets : E → Sheet) : Transport G (fun _ => ℝ) where
  edgeMap e := (sheets e).addTo

/-- Each edge acts on odds by the sheet's Möbius map. -/
def oddsTransport (G : EdgeGraph V E) (sheets : E → Sheet) : Transport G (fun _ => ℝ) where
  edgeMap e := mobius (sheets e).oddsMatrix

/-- Along a walk, finite odds stay nonnegative and give the reflectance of the physical stack. -/
theorem walkMap_fromOdds (sheets : E → Sheet) (hr : ∀ e, (sheets e).r < 1)
    {u v : V} (w : G.Walk u v) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ (oddsTransport G sheets).walkMap w z ∧
      (stackTransport G sheets).walkMap w (fromOdds z) =
        fromOdds ((oddsTransport G sheets).walkMap w z) := by
  induction w with
  | nil => exact ⟨hz, rfl⟩
  | concat e w ih =>
    obtain ⟨hn, heq⟩ := ih
    simp only [Transport.walkMap_concat]
    exact ⟨((sheets e).isNonnegMobius (hr e)).mapsTo hn,
      congrArg (sheets e).addTo heq |>.trans ((sheets e).addTo_fromOdds (hr e) hn)⟩

end MultilayerOptics
