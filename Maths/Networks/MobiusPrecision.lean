/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.MobiusRecovery
import Maths.Networks.MobiusTailComparison
import Maths.Recursion.MobiusCycleComparison
import Maths.Recursion.RecoveryBudget

/-!
# A sufficient precision for exact recovery of clamped Möbius networks

On the positive support, discount the Bellman image by `1 - η` and clamp to
`[η, 1 / η]`. The height bound `N` for strategy values controls the permitted size of
`η`. Both the residual and the choice of a minimizing strategy at the proposed point
can have multiplicative error `1 + η / 4`. No cycle restrictions are needed.

## Main results

* `Maths.Transport.threshold_le_mul_ofMobius`: comparison for a cycle with bounded
  integer coefficients.
* `Maths.Transport.lfp_strategy_eq_of_clampedMobius_precision`: exact recovery from
  a clipped residual with a precision determined by the input.
-/

@[expose] public section

namespace Maths.Transport

open ConcaveCrossing MobiusField Subhomogeneous
open scoped ENNReal

variable {V E : Type*} {G : EdgeGraph V E} {M : E → Matrix (Fin 2) (Fin 2) ℝ}

/-- For a cycle with integral walk label, a clipped pre-fixed inequality below `H`
bounds the threshold of the original cycle. -/
theorem threshold_le_mul_ofMobius (hM : ∀ e, IsNonnegMobius (M e))
    {i : V} (c : G.Walk i i) {Z H R K : ℝ}
    (hint : ∀ i j, ∃ z : ℤ, walkLabel M c i j = z ∧ |(z : ℝ)| ≤ Z)
    (hH : 1 ≤ H) (hR : 1 ≤ R) (hR' : R ≤ 2) (hK : 1 ≤ K) (hK' : K ≤ 2)
    (hsmall : (R - 1) * Z ≤ 1 / 2) (hboost : (R - 1) * (1 + 4 * H * Z) ≤ K - 1)
    {w : ℝ≥0∞} (hw : 0 < w) (hbound : w < ENNReal.ofReal H)
    (hpre : (ofMobius G M).ennrealExtension.holonomy c w ≤ ENNReal.ofReal R * w) :
    threshold ((ofMobius G M).ennrealExtension.holonomy c) ≤ ENNReal.ofReal K * w := by
  let W := walkLabel M c
  have hW : IsNonnegMobius W := isNonnegMobius_walkLabel hM c
  have hdiff (i j k l : Fin 2) (hlt : W i j < W k l) : 1 ≤ W k l - W i j := by
    obtain ⟨a, ha, -⟩ := hint i j
    obtain ⟨b, hb, -⟩ := hint k l
    unfold W at hlt ⊢
    rw [ha, hb] at hlt ⊢
    have hab : a < b := by exact_mod_cast hlt
    exact_mod_cast (show (1 : ℤ) ≤ b - a by omega)
  have hb : W 0 1 = 0 ∨ 1 ≤ W 0 1 := by
    obtain ⟨b, heq, -⟩ := hint 0 1
    rcases hW.nonneg_01.eq_or_lt with he | he
    · exact Or.inl he.symm
    right
    unfold W at he ⊢
    rw [heq] at he ⊢
    have : (0 : ℤ) < b := by exact_mod_cast he
    exact_mod_cast (show (1 : ℤ) ≤ b by omega)
  obtain ⟨d, hd, hdZ⟩ := hint 1 1
  have hdz : W 1 1 ≤ Z := by
    unfold W
    rw [hd]
    exact (le_abs_self _).trans hdZ
  have ht := ENNReal.toReal_pos hw.ne' (ne_top_of_lt hbound)
  have hk := zero_lt_one.trans_le hK
  have hrt := mul_nonneg (zero_le_one.trans hR) ht.le
  have hkt := mul_pos hk ht
  have hrepr := ENNReal.ofReal_toReal (ne_top_of_lt hbound)
  rw [← hrepr, holonomy, ennrealExtension_ofMobius_walkMap_ofReal hM c ht.le,
    ← ENNReal.ofReal_mul (zero_le_one.trans hR), ENNReal.ofReal_le_ofReal_iff hrt] at hpre
  have hreal := mobius_mul_le_of_div_le_mul hW.nonneg_01 hb hW.nonneg_10 hW.pos_11 hdz
    (hdiff 1 1 0 0) ht (ENNReal.toReal_lt_of_lt_ofReal hbound).le hH hR hR' hK hK'
    hsmall hboost hpre
  rw [← hrepr, ← ENNReal.ofReal_mul hk.le]
  apply threshold_le (ENNReal.ofReal_pos.mpr hkt)
  rw [holonomy, ennrealExtension_ofMobius_walkMap_ofReal hM c hkt.le]
  exact ENNReal.ofReal_le_ofReal hreal

variable [Fintype V] {A B : ℕ}

private theorem entries_le_height
    (hint : ∀ e i j, ∃ z : ℤ, M e i j = z ∧ |z| ≤ A) (ha : 1 ≤ A) (hab : A ≤ B)
    {u v : V} (p : G.Walk u v) (hlen : p.length ≤ 2 * Nat.card V) (i j : Fin 2) :
    ∃ z : ℤ, walkLabel M p i j = z ∧
      |(z : ℝ)| ≤ (((6 * A ^ 2) ^ (2 * Fintype.card V) * B : ℕ) : ℝ) := by
  obtain ⟨z, hz, hsz⟩ := exists_int_walkLabel hint p i j
  refine ⟨z, hz, ?_⟩
  rw [Nat.card_eq_fintype_card] at hlen
  have h : (2 * A) ^ p.length ≤ (6 * A ^ 2) ^ (2 * Fintype.card V) * B := by
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ (ha.trans hab))
    exact (pow_le_pow_left₀ (by omega) (by nlinarith) _).trans
      (pow_le_pow_right₀ (by nlinarith) hlen)
  have h' : |z| ≤ (((2 * A) ^ p.length : ℕ) : ℤ) := by push_cast; exact hsz
  exact_mod_cast h'.trans (Int.ofNat_le.mpr h)

variable [Finite E] {low high : E → ℝ≥0∞} {lower upper : V → ℝ≥0∞}

/-- **Exact recovery with explicit precision.** For a clamped Möbius network on its positive
support, let `N = (6 A²)^(2n) B` be the height bound from the integer edge matrices and data.
Choose `0 < η ≤ 1 / (128 (n+1) (1024 N⁵)⁴)`. A positive finite point of residual factor
`1 + η/4` for the discounted and clipped operator suffices. Any strategy of the minimizer
within the same factor at the original scores has the original least fixed point. -/
theorem lfp_strategy_eq_of_clampedMobius_precision
    (hM : ∀ e, IsNonnegMobius (M e))
    (hint : ∀ e i j, ∃ z : ℤ, M e i j = z ∧ |z| ≤ A) (ha : 1 ≤ A) (hab : A ≤ B)
    (hlo : ∀ e, IsQuadRoot B (low e).toReal) (hhi : ∀ e, IsQuadRoot B (high e).toReal)
    (hl : ∀ i, IsQuadRoot B (lower i).toReal) (hu : ∀ i, IsQuadRoot B (upper i).toReal)
    (isMax : V → Prop) (s : MinStrategy G) {w : V → ℝ≥0∞}
    (hwpos : ∀ i, 0 < w i) (hwfin : ∀ i, w i ≠ ∞) {η : ℝ} (hη : 0 < η) :
    let n := Fintype.card V
    let N := ((6 * A ^ 2) ^ (2 * n) * B : ℕ)
    let T := clampedMobius G M low high
    let x := OrderHom.lfp (minMaxBellmanOrderHom (T := T)
      isMonotone_clampedMobius isMax lower upper)
    let lam := ENNReal.ofReal (1 + η / 4)
    let U := T.minMaxBellman isMax lower upper w
    let F := fun i => min (ENNReal.ofReal (1 / η))
      (max (ENNReal.ofReal η) (ENNReal.ofReal (1 - η) * U i))
    η ≤ 1 / (128 * (n + 1 : ℝ) * (1024 * (N : ℝ) ^ 5) ^ 4) →
    (∀ i, 0 < x i) → (∀ i, w i ≤ lam * F i) → (∀ i, F i ≤ lam * w i) →
    (∀ i, T.strategyBellman isMax lower upper s w i ≤ lam * U i) →
    OrderHom.lfp (T.strategyBellmanOrderHom isMonotone_clampedMobius isMax lower upper s) = x := by
  intro n N T x lam U F hbudget hx hup hdown hchoice
  have hn : Nat.card V = n := Nat.card_eq_fintype_card
  have hN : 1 ≤ (N : ℝ) := by
    have hB := ha.trans hab
    have : 0 < N := by unfold N; positivity
    exact_mod_cast (show 1 ≤ N from this)
  let P := 1024 * (N : ℝ) ^ 5
  let H := P ^ 2
  let K := 1 + 1 / P
  let r := 1 + 4 * η
  let R := r ^ (2 * n)
  obtain ⟨he8, hH, hk, hk2, hRK, hcap, hfloor, htail, hD, hsmall, hboost, herr⟩ :=
    RecoveryPowers.budget n hN hη hbudget
  obtain ⟨hscale, hb, hla, -, ha0⟩ := RecoveryPowers.recoveryParameters hη he8
  have hl0 := zero_lt_one.trans_le hla
  have hr : 1 ≤ r := by unfold r; linarith
  have hr0 := zero_le_one.trans hr
  have hk0 : 0 ≤ K := zero_le_one.trans hk
  have hR : 1 ≤ R := one_le_pow₀ hr
  have hpow (k : ℕ) (h : k ≤ 2 * Nat.card V) :
      ENNReal.ofReal r ^ k ≤ ENNReal.ofReal R := by
    rw [← ENNReal.ofReal_pow hr0]
    rw [hn] at h
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hr h)
  have hfactor : ENNReal.ofReal r ^ Nat.card V ≤ ENNReal.ofReal K :=
    (hpow _ (by omega)).trans (ENNReal.ofReal_le_ofReal hRK)
  have hlam : lam ≠ 0 := (ENNReal.ofReal_pos.mpr hl0).ne'
  refine lfp_strategy_eq_of_clampedMobius_residual (w := w) (D := ENNReal.ofReal (4 * N))
    (H := ENNReal.ofReal H) (a := ENNReal.ofReal (1 - η)) (lam := lam) (b := lam)
    (cap := ENNReal.ofReal (1 / η)) (m := ENNReal.ofReal η)
    hM hint ha hab hlo hhi hl hu isMax s (ENNReal.one_le_ofReal.mpr hr) ENNReal.ofReal_ne_top
    hfactor ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr ha0).ne' ENNReal.ofReal_ne_top
    hwpos hwfin ?_ ?_ hlam ENNReal.ofReal_ne_top ?_ ?_ ?_ ?_ le_rfl hx ?_ hup hdown hchoice
  · unfold lam
    rw [← ENNReal.ofReal_mul hl0.le, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hscale
  · unfold lam
    rw [← ENNReal.ofReal_mul hl0.le]
    exact ENNReal.ofReal_le_ofReal hcap
  · unfold lam
    rw [← ENNReal.ofReal_mul hl0.le, ← ENNReal.ofReal_mul ha0.le]
    exact ENNReal.ofReal_le_ofReal hb
  · intro u v p hp
    exact min_top_walkMap_le_mul_ofMobius hM p (entries_le_height hint ha hab p hp)
      (zero_lt_one.trans_le hH) (by positivity) hk hk2 htail hD
  · intro i c hsimple hi hpre
    have hc : c.length ≤ 2 * Nat.card V := by
      have hlen := hsimple.length_le_card.trans_eq Nat.card_eq_fintype_card.symm
      omega
    exact threshold_le_mul_ofMobius hM c (entries_le_height hint ha hab c hc)
      hH hR (hRK.trans hk2) hk hk2 hsmall hboost (hwpos i) hi
      (hpre.trans (mul_le_mul_left (hpow c.length hc) _))
  · rw [hn, ← ENNReal.ofReal_pow hr0, ← ENNReal.ofReal_mul hk0]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr herr
  · intro i
    change lam * ENNReal.ofReal η ≤ x i
    rcases eq_or_ne (x i) ∞ with ht | ht
    · rw [ht]
      exact le_top
    have hroot : IsQuadRoot N (x i).toReal :=
      isQuadRoot_toReal_lfp_minMaxBellmanOrderHom_clampedMobius
        hM hint ha hab hlo hhi isMax lower upper hl hu i
    have hpos := ENNReal.toReal_pos (hx i).ne' ht
    have hmin := hroot.one_div_le_abs hpos.ne'
    rw [abs_of_pos hpos] at hmin
    unfold lam
    rw [← ENNReal.ofReal_mul hl0.le]
    exact (ENNReal.ofReal_le_ofReal (hfloor.trans hmin)).trans_eq (ENNReal.ofReal_toReal ht)

end Maths.Transport
