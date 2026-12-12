/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.MinMaxMobiusHeight
public import Maths.Networks.ClippedRecovery
public import Maths.Recursion.QuadRootSeparation
import Maths.Recursion.ClippedComparison
import Maths.Networks.ClampedWalk

/-!
# Exact strategy recovery for clamped Möbius networks

Integer data give a uniform height bound on the least fixed point and on every strategy
value. A strict increase in a coordinate therefore survives truncation and multiplication
of the smaller value by a factor sufficiently close to one.

## Main results

* `Maths.MobiusField.IsQuadRoot.mul_lt_min`: explicit multiplicative separation after
  truncation, allowing the larger value to be infinite.
* `Maths.Transport.mul_lt_min_lfp_strategy_clampedMobius`: a uniform gap between the
  min-max value and any strictly larger strategy value.
* `Maths.Transport.lfp_strategy_eq_of_clampedMobius_residual`: exact recovery under the
  short-walk and cycle estimates for the underlying maps without any edge clamps.
-/

@[expose] public section

namespace Maths

open scoped ENNReal

/-- A strict increase between values of height `B` survives truncation at `4 B` and
multiplication of the smaller value by a factor below `1 + 1 / (64 B⁵)`. -/
theorem MobiusField.IsQuadRoot.mul_lt_min {x y C D : ℝ≥0∞} {B : ℕ}
    (hx : MobiusField.IsQuadRoot B x.toReal) (hy : MobiusField.IsQuadRoot B y.toReal)
    (hC : C < ENNReal.ofReal (1 + 1 / (64 * (B : ℝ) ^ 5)))
    (hD : ENNReal.ofReal (4 * (B : ℝ)) ≤ D) (hxy : x < y) :
    C * x < min D y := by
  have hB : (1 : ℝ) ≤ B := by exact_mod_cast hx.one_le_height
  have hb := zero_lt_one.trans_le hB
  have hxt := ne_top_of_lt hxy
  have hCt := ne_top_of_lt hC
  have ht := ENNReal.mul_ne_top hCt hxt
  have hcr := ENNReal.toReal_lt_of_lt_ofReal hC
  apply lt_min
  · refine lt_of_lt_of_le ?_ hD
    apply (ENNReal.toReal_lt_toReal ht ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have h1 : 1 ≤ 64 * (B : ℝ) ^ 5 := one_le_mul_of_one_le_of_one_le
      (by norm_num) (one_le_pow₀ hB)
    have hc2 : C.toReal < 2 := by linarith [one_div_le_one_div_of_le zero_lt_one h1]
    calc
      _ ≤ C.toReal * (2 * B) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans hx.abs_le) ENNReal.toReal_nonneg
      _ < 2 * (2 * B : ℝ) := mul_lt_mul_of_pos_right hc2 (by positivity)
      _ = _ := by ring
  · rcases eq_or_ne y ∞ with rfl | hyt
    · exact lt_top_iff_ne_top.mpr ht
    rcases eq_or_ne x 0 with rfl | hx0
    · simpa using hxy
    have hp := ENNReal.toReal_pos hx0 hxt
    have hlt := (ENNReal.toReal_lt_toReal hxt hyt).mpr hxy
    apply (ENNReal.toReal_lt_toReal ht hyt).mp
    rw [ENNReal.toReal_mul]
    exact (lt_div_iff₀ hp).mp (hcr.trans_le (hx.ratio_separation hy hp hlt))

namespace Transport

open ConcaveCrossing MobiusField Subhomogeneous

variable {V E : Type*} {G : EdgeGraph V E} [Fintype V] [Finite E]
  {M : E → Matrix (Fin 2) (Fin 2) ℝ} {low high : E → ℝ≥0∞} {A B : ℕ}
  {isMax : V → Prop} {lower upper : V → ℝ≥0∞} {D C : ℝ≥0∞}

/-- Separation for every strategy of a clamped Möbius network with bounded integer data.
The bound depends only on the original input, independently of the strategy. -/
theorem mul_lt_min_lfp_strategy_clampedMobius
    (hM : ∀ e, IsNonnegMobius (M e))
    (hint : ∀ e i j, ∃ z : ℤ, M e i j = z ∧ |z| ≤ A) (ha : 1 ≤ A) (hab : A ≤ B)
    (hlo : ∀ e, IsQuadRoot B (low e).toReal) (hhi : ∀ e, IsQuadRoot B (high e).toReal)
    (hl : ∀ i, IsQuadRoot B (lower i).toReal) (hu : ∀ i, IsQuadRoot B (upper i).toReal)
    (s : MinStrategy G) (i : V) :
    let N := ((6 * A ^ 2) ^ (2 * Fintype.card V) * B : ℕ)
    let T := clampedMobius G M low high
    let x := OrderHom.lfp (minMaxBellmanOrderHom (T := T)
      isMonotone_clampedMobius isMax lower upper)
    let y := OrderHom.lfp (T.strategyBellmanOrderHom isMonotone_clampedMobius isMax lower upper s)
    C < ENNReal.ofReal (1 + 1 / (64 * (N : ℝ) ^ 5)) →
    ENNReal.ofReal (4 * (N : ℝ)) ≤ D → x i < y i → C * x i < min D (y i) := by
  exact (isQuadRoot_toReal_lfp_minMaxBellmanOrderHom_clampedMobius
    hM hint ha hab hlo hhi isMax lower upper hl hu i).mul_lt_min
    (isQuadRoot_toReal_lfp_strategyBellmanOrderHom_clampedMobius
      hM hint ha hab hlo hhi isMax lower upper hl hu s i)

/-- Recover the least fixed point by a single strategy of the minimizer. The two scalar
estimates need only be checked on the unclamped walk maps. A uniform height bound supplies
the gap for all strategies and all vertices, including infinite coordinates. -/
theorem lfp_strategy_eq_of_clampedMobius_residual
    (hM : ∀ e, IsNonnegMobius (M e))
    (hint : ∀ e i j, ∃ z : ℤ, M e i j = z ∧ |z| ≤ A) (ha : 1 ≤ A) (hab : A ≤ B)
    (hlo : ∀ e, IsQuadRoot B (low e).toReal) (hhi : ∀ e, IsQuadRoot B (high e).toReal)
    (hl : ∀ i, IsQuadRoot B (lower i).toReal) (hu : ∀ i, IsQuadRoot B (upper i).toReal)
    (isMax : V → Prop) (s : MinStrategy G) {w : V → ℝ≥0∞}
    {r K H lam a b m cap : ℝ≥0∞} (hr : 1 ≤ r) (hrt : r ≠ ∞)
    (hk : r ^ Nat.card V ≤ K) (hkt : K ≠ ∞) (ha0 : a ≠ 0) (hat : a ≠ ∞)
    (hwpos : ∀ i, 0 < w i) (hwfin : ∀ i, w i ≠ ∞) (hscale : lam * a < 1)
    (hcap : lam * H ≤ cap) (hlam : lam ≠ 0) (hlt : lam ≠ ∞) (hb : b * lam ≤ a * r)
    (htail : ∀ u v (p : G.Walk u v), p.length ≤ 2 * Nat.card V →
      min D ((ofMobius G M).ennrealExtension.walkMap p ∞) ≤
        K * (ofMobius G M).ennrealExtension.walkMap p H)
    (hcycle : ∀ i (c : G.Walk i i), c.IsSimpleCycle → w i < H →
      (ofMobius G M).ennrealExtension.holonomy c (w i) ≤ r ^ c.length * w i →
      threshold ((ofMobius G M).ennrealExtension.holonomy c) ≤ K * w i) :
    let N := ((6 * A ^ 2) ^ (2 * Fintype.card V) * B : ℕ)
    let T := clampedMobius G M low high
    let x := OrderHom.lfp (minMaxBellmanOrderHom (T := T)
      isMonotone_clampedMobius isMax lower upper)
    let U := T.minMaxBellman isMax lower upper w
    K * r ^ (2 * Nat.card V) < ENNReal.ofReal (1 + 1 / (64 * (N : ℝ) ^ 5)) →
    ENNReal.ofReal (4 * (N : ℝ)) ≤ D →
    (∀ i, 0 < x i) → (∀ i, lam * m ≤ x i) →
    (∀ i, w i ≤ lam * min cap (max m (a * U i))) →
    (∀ i, min cap (max m (a * U i)) ≤ lam * w i) →
    (∀ i, T.strategyBellman isMax lower upper s w i ≤ b * U i) →
    OrderHom.lfp (T.strategyBellmanOrderHom isMonotone_clampedMobius isMax lower upper s) = x := by
  intro N T x U herr hD hx hfloor hup hdown hchoice
  rcases isEmpty_or_nonempty V with hempty | hv
  · exact Subsingleton.elim _ _
  have hrk : r ≤ K := (show r ≤ r ^ Nat.card V by
    simpa using pow_le_pow_right₀ hr (show 1 ≤ Nat.card V from Nat.card_pos)).trans hk
  refine lfp_strategy_eq_of_clipped_residual (D := D) isMonotone_clampedMobius
    (continuous_clampedMobius_edgeMap hM) (isSubhomogeneous_clampedMobius_edgeMap hM)
    hr hrt hrk hkt ha0 hat rfl hx hwfin hfloor hscale hcap hlam hlt hb hup hdown hchoice
    ?_ ?_ ?_
  · intro u v p hp
    rw [clampedMobius_walkMap_eq_inf_sup p ∞, clampedMobius_walkMap_eq_inf_sup p H]
    exact min_le_mul_clamp _ _ (hr.trans hrk) (htail u v p hp)
  · intro i c hsimple hi hpre
    have heq : T.holonomy c = fun z => min (T.walkMap c ∞)
        (max (T.walkMap c 0) ((ofMobius G M).ennrealExtension.holonomy c z)) :=
      funext (clampedMobius_walkMap_eq_inf_sup c)
    change T.holonomy c (w i) ≤ _ at hpre
    change threshold (T.holonomy c) ≤ _
    rw [heq] at hpre ⊢
    have hlen := hsimple.length_le_card.trans_eq Nat.card_eq_fintype_card.symm
    refine threshold_clamp_le ?_ ?_
      ((hwpos i).trans_le (le_mul_of_one_le_left' (hr.trans hrk)))
      (mul_le_mul_left ((pow_le_pow_right₀ hr hlen).trans hk) _) (hcycle i c hsimple hi) hpre
    · exact isSubhomogeneous_walkMap (isMonotone_ennrealExtension _) (fun e =>
        isSubhomogeneous_of_isNonnegMobius (hM e) fun _ h =>
          ennrealExtension_ofMobius_edgeMap_ofReal (hM e) h) c
    · exact (continuous_walkMap (T := (ofMobius G M).ennrealExtension)
        (fun e => continuous_ennrealExtension_ofMobius_edgeMap (hM e)) c).continuousAt
  · intro i hi
    rw [← mul_assoc]
    exact mul_lt_min_lfp_strategy_clampedMobius (isMax := isMax)
      hM hint ha hab hlo hhi hl hu s i herr hD hi

end Transport

end Maths
