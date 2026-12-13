/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.ClampedMobius
import Maths.Recursion.ClippedComparison

/-!
# Tail comparison for Möbius walk maps

The extension to `[0, ∞]` of the Möbius map of a walk label is the walk map of the extended
edge maps. For an integer walk label with entries bounded in magnitude by `Z`, the walk map
at `H > 0`, multiplied by `1 ≤ K ≤ 2`, bounds its value at infinity truncated at `D ≥ 0`
when `2 * Z ≤ (K - 1) * H` and `Z * D ≤ H`.

## Main results

* `Maths.Transport.ennrealExtension_ofMobius_walkMap_ofReal` and
  `Maths.Transport.ennrealExtension_ofMobius_walkMap_eq_mobiusExt`: the walk-label formula at
  finite inputs and on all of `[0, ∞]`.
* `Maths.Transport.min_top_walkMap_le_mul_ofMobius`: the truncated estimate at infinity.
-/

@[expose] public section

namespace Maths.Transport

open ConcaveCrossing
open scoped ENNReal

variable {V E : Type*} {G : EdgeGraph V E} {M : E → Matrix (Fin 2) (Fin 2) ℝ}
  {start finish : V}

/-- At a finite nonnegative input, a Möbius walk map is the Möbius map of the walk label. -/
theorem ennrealExtension_ofMobius_walkMap_ofReal (hM : ∀ e, IsNonnegMobius (M e))
    (walk : G.Walk start finish) {x : ℝ} (hx : 0 ≤ x) :
    (ofMobius G M).ennrealExtension.walkMap walk (ENNReal.ofReal x) =
      ENNReal.ofReal (mobius (walkLabel M walk) x) := by
  rw [(isConcaveOnFinite_ennrealExtension (R := ofMobius G M)
    (fun e => (hM e).isConcaveMonotoneSelfMap)).walkMap_ofReal walk hx,
    walkMap_ofMobius hM walk hx]

/-- A Möbius walk map is the extension of the Möbius map of the walk label. -/
theorem ennrealExtension_ofMobius_walkMap_eq_mobiusExt (hM : ∀ e, IsNonnegMobius (M e))
    (walk : G.Walk start finish) :
    (ofMobius G M).ennrealExtension.walkMap walk = mobiusExt (walkLabel M walk) := by
  have hdense : Dense (Set.Ioo (0 : ℝ≥0∞) ⊤) := by
    rw [dense_iff_closure_eq, closure_Ioo ENNReal.zero_ne_top, ← ENNReal.bot_eq_zero,
      Set.Icc_bot_top]
  refine Continuous.ext_on hdense
    (continuous_walkMap (T := (ofMobius G M).ennrealExtension)
      (fun e => continuous_ennrealExtension_ofMobius_edgeMap (hM e)) walk)
    (continuous_mobiusExt (isNonnegMobius_walkLabel hM walk)) fun x hx => ?_
  rw [← ENNReal.ofReal_toReal (ne_top_of_lt hx.2),
    ennrealExtension_ofMobius_walkMap_ofReal hM walk ENNReal.toReal_nonneg,
    mobiusExt_ofReal (isNonnegMobius_walkLabel hM walk) ENNReal.toReal_nonneg]

/-- If the integer entries of a Möbius walk label are bounded by `Z`, then the walk value
at infinity truncated at `D` is at most `K` times the walk value at `H` under the stated
bounds on `D`, `H` and `K`. -/
theorem min_top_walkMap_le_mul_ofMobius (hM : ∀ e, IsNonnegMobius (M e))
    (walk : G.Walk start finish) {Z H K D : ℝ}
    (hInt : ∀ i j, ∃ z : ℤ, walkLabel M walk i j = z ∧ |(z : ℝ)| ≤ Z)
    (hH : 0 < H) (hD : 0 ≤ D) (hK : 1 ≤ K) (hK' : K ≤ 2)
    (hZH : 2 * Z ≤ (K - 1) * H) (hZD : Z * D ≤ H) :
    min (ENNReal.ofReal D) ((ofMobius G M).ennrealExtension.walkMap walk ⊤) ≤
      ENNReal.ofReal K * (ofMobius G M).ennrealExtension.walkMap walk (ENNReal.ofReal H) := by
  let W := walkLabel M walk
  have hW : IsNonnegMobius W := isNonnegMobius_walkLabel hM walk
  have hkle : 0 ≤ K := zero_le_one.trans hK
  have hken : 1 ≤ ENNReal.ofReal K := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hK
  have hbound (i j : Fin 2) : W i j ≤ Z := by
    obtain ⟨z, hz, hsz⟩ := hInt i j
    change W i j = (z : ℝ) at hz
    rw [hz]
    exact (le_abs_self _).trans hsz
  have hone (i j : Fin 2) (hpos : 0 < W i j) : 1 ≤ W i j := by
    obtain ⟨z, hz, -⟩ := hInt i j
    change W i j = (z : ℝ) at hz
    rw [hz] at hpos ⊢
    have hz' : 0 < z := by exact_mod_cast hpos
    exact_mod_cast (show (1 : ℤ) ≤ z by omega)
  rw [ennrealExtension_ofMobius_walkMap_eq_mobiusExt hM walk, mobiusExt_ofReal hW hH.le]
  rcases hW.nonneg_10.eq_or_lt with hc | hc
  · have hc := hc.symm
    rcases hW.nonneg_00.eq_or_lt with ha | ha
    · have ha := ha.symm
      rw [mobiusExt_top hW]
      simp only [hc, ha, ite_true, mobius, zero_mul, zero_add]
      exact (min_le_right _ _).trans (le_mul_of_one_le_left' hken)
    · have hDle : D ≤ (W 0 0 / W 1 1) * H := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hW.pos_11, mul_comm D]
        exact ((mul_le_mul_of_nonneg_right (hbound 1 1) hD).trans hZD).trans
          (le_mul_of_one_le_left hH.le (hone 0 0 ha))
      have hreal : D ≤ mobius W H := hDle.trans
        (mobius_lower_bound_of_zero_c hW.nonneg_00 hW.nonneg_01 hc hW.pos_11 le_rfl)
      exact (min_le_left _ _).trans ((ENNReal.ofReal_le_ofReal hreal).trans
        (le_mul_of_one_le_left' hken))
  · have hHc : H ≤ W 1 0 * H := le_mul_of_one_le_left hH.le (hone 1 0 hc)
    have heps : W 1 1 / (W 1 0 * H) ≤ (K - 1) / 2 := by
      apply (div_le_iff₀ (mul_pos hc hH)).2
      calc
        W 1 1 ≤ Z := hbound 1 1
        _ ≤ (K - 1) * H / 2 := by linarith only [hZH]
        _ = ((K - 1) / 2) * H := by ring
        _ ≤ ((K - 1) / 2) * (W 1 0 * H) :=
          mul_le_mul_of_nonneg_left hHc (div_nonneg (sub_nonneg.2 hK) zero_le_two)
    have hscale : 1 ≤ K * (1 - W 1 1 / (W 1 0 * H)) := calc
      1 ≤ K * (1 - (K - 1) / 2) := by
        nlinarith only [mul_nonneg (sub_nonneg.2 hK) (sub_nonneg.2 hK')]
      _ ≤ K * (1 - W 1 1 / (W 1 0 * H)) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left heps 1) hkle
    have hreal : W 0 0 / W 1 0 ≤ K * mobius W H := calc
      W 0 0 / W 1 0 ≤ (K * (1 - W 1 1 / (W 1 0 * H))) * (W 0 0 / W 1 0) :=
        le_mul_of_one_le_left (div_nonneg hW.nonneg_00 hc.le) hscale
      _ = K * ((1 - W 1 1 / (W 1 0 * H)) * (W 0 0 / W 1 0)) := mul_assoc _ _ _
      _ ≤ K * mobius W H := mul_le_mul_of_nonneg_left
        (mobius_lower_bound_of_pos_c hW.nonneg_00 hW.nonneg_01 hc hW.pos_11 hH le_rfl) hkle
    rw [mobiusExt_top hW, ite_eq_right hc.ne', ← ENNReal.ofReal_mul hkle]
    exact (min_le_right _ _).trans (ENNReal.ofReal_le_ofReal hreal)

end Maths.Transport
