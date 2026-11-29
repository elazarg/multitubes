/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.StrategyIteration.HowardGatedSteps
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.CharP.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.Bound

/-!
# The gated two-ring instance: comparisons inside a ring

This file collects the comparisons of appraisals that the bias steps of the run on the gated
two-ring instance (`Maths.HowardGated.runStrategy`) are made of.

**Appraisals.**  For a constant mean `μ` the appraisal of each kind of move is the weight of the
move minus `μ` plus the bias of its target (`Maths.HowardGated.constAppraisal_reset` and its
companions).

**A lap gains one suffix vertex.**  On a ring whose lanes follow `Maths.HowardGated.laneBias` with
opposite suffix length `s`, a bias step keeps the selected lanes, lengthens every opposite suffix
by exactly one, and keeps every other reset, as long as the exits are worse
(`Maths.HowardGated.biasChoice_lane_of_laneBias`): advancing beats resetting by
`24 + r^p - (4 - j)μ > 0` once the successor advances all the way, and loses by `μ ≥ 0` while it
resets, a tie at `μ = 0` in which the reset is kept.  A head keeps the selected root of the next
block, which beats the resetting opposite root by `24 + r - 4μ > 0`
(`Maths.HowardGated.biasChoice_head_of_laneBias`).

**A ring builds a lap.**  On a ring all of whose vertices exit, write `Z_k^p` for the bias of root
`p` of block `k`, so that its lane vertex `(p, j)` has bias `Z_k^p + j`, and suppose the head of
block `k` has bias `Z_k + 24 - μ` for `Z_k = Z_k^(b_k)`, the opposite root lies more than `7` below,
`Z` grows by more than `24` from each block to the next and falls back at the wrap.  Then a bias
step builds the open lap of `b` with opposite suffix length one
(`Maths.HowardGated.biasChoice_build`).

**The lap of ring `B`.**  Its selected roots satisfy `X_(k+1) = X_k + 6μ - r_k`
(`Maths.HowardGated.lapRoot_succ`), the selected last-advance rewards are `0` in the first group
and `-16` at each zero bit in the middle group, so that
`∑_(i ≤ m < d+i) r_m = -16 z_i` for the number `z_i` of zero bits below `i`
(`Maths.HowardGated.sum_selReward_b_Ico`), and `X_(d+i) - X_i = 6dμ + 16 z_i`
(`Maths.HowardGated.lapRoot_middle_sub`).  The private gates of the word `b` then pick the better
of their two moves (`Maths.HowardGated.gateLane_sign`, `Maths.HowardGated.gateHead_sign`), and
the lane vertices of ring `A`, which exit through them, prefer the lanes of the word `b + 1`
(`Maths.HowardGated.buildRoot_carry`, `Maths.HowardGated.buildRoot_lt`): bit `i` of `l + 1` is bit
`i` of `l` flipped exactly when no bit of `l` below `i` is zero
(`Maths.HowardGated.testBit_succ_eq`).

## Main definitions

* `Maths.HowardGated.buildRoot`, `Maths.HowardGated.buildTop`: the root values of ring `A` while it
  builds a lap from ring `B`.

## Main results

* `Maths.HowardGated.biasChoice_lane_of_laneBias`, `Maths.HowardGated.biasChoice_head_of_laneBias`,
  `Maths.HowardGated.biasChoice_build`: the comparisons inside a ring.
* `Maths.HowardGated.biasChoiceTie_lane_of_laneBias`,
  `Maths.HowardGated.biasChoiceTie_head_of_laneBias`, `Maths.HowardGated.biasChoiceTie_build`: the
  same with their ties, reset ties at the mean `0` and none otherwise.
* `Maths.HowardGated.testBit_succ_eq`: the carry rule.
* `Maths.HowardGated.sum_selReward_b_Ico`, `Maths.HowardGated.lapRoot_middle_sub`: the difference
  of the selected roots of `B` across one group.
* `Maths.HowardGated.gateLane_sign`, `Maths.HowardGated.gateHead_sign`: the private gates of a word
  pick their better move, strictly at a positive mean (`Maths.HowardGated.gateLane_sign_lt`).
* `Maths.HowardGated.buildRoot_carry`, `Maths.HowardGated.buildRoot_lt`,
  `Maths.HowardGated.gateHeadBias_ofWord`, `Maths.HowardGated.buildTop_mono`: the root values of
  ring `A` while it builds a lap.

## Tags

Howard's algorithm, policy iteration, bias step, binary counter, carry
-/

@[expose] public section

noncomputable section

namespace Maths.HowardGated

open Finset Function EdgeGraph EdgeGraph.PositionalStrategy HowardIteration

variable {d : ℕ}

/-! ### Appraisals of the moves -/

section Appraisals

variable {μ : ℝ} {bias : Vertex d → ℝ}

/-- The appraisal of a reset. -/
theorem constAppraisal_reset (r : Side) (k : Fin (r.size d)) (p : Bool) (j : Fin 5) :
    constAppraisal d μ bias (.reset r k p j) = -24 - μ + bias (.head r k) := rfl

/-- The appraisal of an advance. -/
theorem constAppraisal_advance (r : Side) (k : Fin (r.size d)) (p : Bool) (j : Fin 5) :
    constAppraisal d μ bias (.advance r k p j) =
      if h : (j : ℕ) + 1 < 5 then -μ + bias (.lane r k p ⟨j + 1, h⟩)
      else lastReward d r k p - μ + bias (.head r k) := by
  rw [constAppraisal_eq]
  simp only [weight, Move.target, advanceTarget]
  split_ifs <;> ring

/-- The appraisal of the exit of a lane vertex of ring `A`. -/
theorem constAppraisal_exit_a (k : Fin (Side.a.size d)) (p : Bool) (j : Fin 5) :
    constAppraisal d μ bias (.exit .a k p j) = -μ + bias (.laneGate k p j) := by
  rw [constAppraisal_eq]
  simp only [weight, Move.target]
  ring

/-- The appraisal of the exit of a lane vertex of ring `B`. -/
theorem constAppraisal_exit_b (k : Fin (Side.b.size d)) (p : Bool) (j : Fin 5) :
    constAppraisal d μ bias (.exit .b k p j) =
      exitOffset d k + j - μ + bias (.lane .a (bitOf k) p 0) := rfl

/-- The appraisal of an entry. -/
theorem constAppraisal_enter (r : Side) (k : Fin (r.size d)) (q : Bool) :
    constAppraisal d μ bias (.enter r k q) = -μ + bias (.lane r (cyclicSucc k) q 0) := by
  rw [constAppraisal_eq]
  simp only [weight, Move.target]
  ring

/-- The appraisal of the exit of a head of ring `A`. -/
theorem constAppraisal_headExit_a (k : Fin (Side.a.size d)) :
    constAppraisal d μ bias (.headExit .a k) = -μ + bias (.headGate k) := by
  rw [constAppraisal_eq]
  simp only [weight, Move.target]
  ring

/-- The appraisal of the exit of a head of ring `B`. -/
theorem constAppraisal_headExit_b (k : Fin (Side.b.size d)) :
    constAppraisal d μ bias (.headExit .b k) =
      exitOffset d k + 24 - μ + bias (.head .a (cyclicPred (bitOf k))) := rfl

/-- The appraisal of the first move of the private gate of a lane vertex. -/
theorem constAppraisal_laneGateMove_false (i : Fin d) (p : Bool) (j : Fin 5) :
    constAppraisal d μ bias (.laneGateMove i p j false) =
      exitOffset d i + j - μ + bias (.lane .b (middleBlock i) p 0) := by
  rw [constAppraisal_eq]
  simp [weight, Move.target]

/-- The appraisal of the second move of the private gate of a lane vertex. -/
theorem constAppraisal_laneGateMove_true (i : Fin d) (p : Bool) (j : Fin 5) :
    constAppraisal d μ bias (.laneGateMove i p j true) =
      exitOffset d i + j + 8 - μ + bias (.lane .b (firstBlock i) (!p) 0) := by
  rw [constAppraisal_eq]
  simp [weight, Move.target]

/-- The appraisal of the first move of the private gate of a head. -/
theorem constAppraisal_headGateMove_false (i : Fin d) :
    constAppraisal d μ bias (.headGateMove i false) =
      exitOffset d i + 24 - μ + bias (.head .b (cyclicPred (middleBlock i))) := by
  rw [constAppraisal_eq]
  simp [weight, Move.target]

/-- The appraisal of the second move of the private gate of a head. -/
theorem constAppraisal_headGateMove_true (i : Fin d) :
    constAppraisal d μ bias (.headGateMove i true) =
      exitOffset d i + 32 - μ + bias (.head .b (cyclicPred (firstBlock i))) := by
  rw [constAppraisal_eq]
  simp [weight, Move.target]

end Appraisals

/-! ### Comparisons inside a ring -/

section Ring

variable {σ σ' : Shape d} {μ : ℝ} {bias : Vertex d → ℝ}

/-- **A lane vertex of a lap in a bias step, with its ties.**  Under the hypotheses of
`Maths.HowardGated.biasChoice_lane_of_laneBias`, the bias step condition holds with ties only at
the mean `0`, and these are reset ties: an advance into a resetting vertex loses `μ` against the
reset. -/
theorem biasChoiceTie_lane_of_laneBias {r : Side} {b : ℕ → Bool} {s : ℕ} {c c' : Bool}
    {X H : ℕ → ℝ} (hσ : σ.ring r = .lap b s c) (hσ' : σ'.ring r = .lap b (s + 1) c')
    {k : Fin (r.size d)} {p : Bool} (j : Fin 5)
    (hlane : ∀ j' : Fin 5, bias (.lane r k p j') = laneBias d μ X H r b s k p j')
    (hhead : bias (.head r k) = H k) (hX : X k = H k + selReward d r b k - 5 * μ)
    (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) (hr : -16 ≤ lastReward d r k p)
    (hr' : -16 ≤ selReward d r b k)
    (hexit : constAppraisal d μ bias (.exit r k p j) <
      if p = b (bitPos d r k) then X k + j * μ else H k - 24 - μ) :
    BiasChoiceTie (fun e => μ = 0 ∧ ResetTie σ.strategy e) μ bias σ σ' (.lane r k p j) := by
  have hj := j.isLt
  have hj4 : (j : ℝ) ≤ 4 := by exact_mod_cast (show (j : ℕ) ≤ 4 by omega)
  have hjμ : (j : ℝ) * μ ≤ 4 * μ := mul_le_mul_of_nonneg_right hj4 hμ
  have hjμ0 : 0 ≤ (j : ℝ) * μ := mul_nonneg (Nat.cast_nonneg _) hμ
  have hres : constAppraisal d μ bias (.reset r k p j) = -24 - μ + H k := by
    rw [constAppraisal_reset, hhead]
  by_cases hp : p = b (bitPos d r k)
  · have hadv : constAppraisal d μ bias (.advance r k p j) = X k + j * μ := by
      rw [constAppraisal_advance]
      split_ifs with h4
      · rw [hlane, laneBias, ite_eq_left hp]
        push_cast
        ring
      · rw [hhead, hX, show (j : ℕ) = 4 by omega, selReward, ← hp]
        push_cast
        ring
    rw [ite_eq_left hp] at hexit
    refine biasChoiceTie_lane (m := .advance r k p j) ?_ (fun _ => ?_) (fun h => absurd rfl h)
      (fun _ => ?_)
    · rw [Shape.move_lane_of_lap hσ', ite_eq_left (Or.inl hp)]
    · rw [hres, hadv, hX]
      linarith
    · rw [hadv]
      exact hexit
  · rw [ite_eq_right hp] at hexit
    by_cases hs : 5 ≤ (j : ℕ) + (s + 1)
    · have hadv : constAppraisal d μ bias (.advance r k p j) =
          H k + lastReward d r k p - (5 - j) * μ := by
        rw [constAppraisal_advance]
        split_ifs with h4
        · rw [hlane, laneBias, ite_eq_right hp]
          rw [ite_eq_left (by change 5 ≤ (j : ℕ) + 1 + s; omega)]
          push_cast
          ring
        · rw [hhead, show (j : ℕ) = 4 by omega]
          push_cast
          ring
      refine biasChoiceTie_lane (m := .advance r k p j) ?_ (fun _ => ?_) (fun h => absurd rfl h)
        (fun _ => ?_)
      · rw [Shape.move_lane_of_lap hσ', ite_eq_left (Or.inr hs)]
      · rw [hres, hadv]
        linarith
      · rw [hadv]
        linarith
    · have hadv : constAppraisal d μ bias (.advance r k p j) = H k - 24 - 2 * μ := by
        rw [constAppraisal_advance, dite_eq_left (by omega), hlane, laneBias, ite_eq_right hp]
        rw [ite_eq_right (by change ¬5 ≤ (j : ℕ) + 1 + s; omega)]
        ring
      have hj4 : (j : ℕ) + 1 < 5 := by omega
      refine biasChoiceTie_lane_keep (m := .reset r k p j) ?_ ?_ (fun h => absurd rfl h)
        (fun _ => ?_) (fun _ => Or.inl ?_)
      · rw [Shape.move_lane_of_lap hσ', ite_eq_right (not_or.2 ⟨hp, hs⟩)]
      · rw [Shape.move_lane_of_lap hσ, ite_eq_right (not_or.2 ⟨hp, by omega⟩)]
      · rcases hμ.lt_or_eq with hpos | hzero
        · left
          rw [hres, hadv]
          linarith
        · right
          refine ⟨by rw [hres, hadv, ← hzero]; ring, hzero.symm, r, k, p, j, ⟨(j : ℕ) + 1, hj4⟩,
            rfl, ?_, ?_, ?_⟩
          · change advanceTarget r k p j = _
            rw [advanceTarget, dite_eq_left hj4]
          · rw [Shape.strategy_apply, Shape.move_lane_of_lap hσ,
              ite_eq_right (not_or.2 ⟨hp, by omega⟩)]
          · rw [Shape.strategy_apply, Shape.move_lane_of_lap hσ,
              ite_eq_right (not_or.2 ⟨hp, by simp only; omega⟩)]
      · rw [hres]
        linarith

/-- **A lane vertex of a lap in a bias step.**  If the lanes of ring `r` follow `laneBias` with
opposite suffix length `s` under `σ` and opposite suffix length `s + 1` under `σ'`, the bias step
condition holds at the lane vertex `(p, j)` of block `k`, provided its exit is worse than its
advance on the selected lane and worse than its reset on the opposite lane. -/
theorem biasChoice_lane_of_laneBias {r : Side} {b : ℕ → Bool} {s : ℕ} {c c' : Bool}
    {X H : ℕ → ℝ} (hσ : σ.ring r = .lap b s c) (hσ' : σ'.ring r = .lap b (s + 1) c')
    {k : Fin (r.size d)} {p : Bool} (j : Fin 5)
    (hlane : ∀ j' : Fin 5, bias (.lane r k p j') = laneBias d μ X H r b s k p j')
    (hhead : bias (.head r k) = H k) (hX : X k = H k + selReward d r b k - 5 * μ)
    (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) (hr : -16 ≤ lastReward d r k p)
    (hr' : -16 ≤ selReward d r b k)
    (hexit : constAppraisal d μ bias (.exit r k p j) <
      if p = b (bitPos d r k) then X k + j * μ else H k - 24 - μ) :
    BiasChoice μ bias σ σ' (.lane r k p j) :=
  (biasChoiceTie_lane_of_laneBias hσ hσ' j hlane hhead hX hμ hμ1 hr hr' hexit).biasChoice

/-- **A head of a lap in a bias step, strictly.**  Under the hypotheses of
`Maths.HowardGated.biasChoice_head_of_laneBias` the new move beats the other moves strictly, so
the bias step condition holds with ties in any set. -/
theorem biasChoiceTie_head_of_laneBias {T : Move d → Prop} {r : Side} {b : ℕ → Bool}
    {s s' : ℕ} {c' : Bool}
    {X H : ℕ → ℝ} (hσ' : σ'.ring r = .lap b s' c') {k : Fin (r.size d)}
    (hc : c' = true ∨ (k : ℕ) + 1 < r.size d)
    (hlane : ∀ q : Bool,
      bias (.lane r (cyclicSucc k) q 0) = laneBias d μ X H r b s (cyclicSucc k) q 0)
    (hX : X (cyclicSucc k) = H (cyclicSucc k) + selReward d r b (cyclicSucc k) - 5 * μ)
    (hs : s < 5) (hμ1 : μ ≤ 1) (hr : -16 ≤ selReward d r b (cyclicSucc k))
    (hexit : constAppraisal d μ bias (.headExit r k) < X (cyclicSucc k) - μ) :
    BiasChoiceTie T μ bias σ σ' (.head r k) := by
  have hsel : constAppraisal d μ bias (.enter r k (b (bitPos d r (cyclicSucc k)))) =
      X (cyclicSucc k) - μ := by
    rw [constAppraisal_enter, hlane, laneBias, ite_eq_left rfl]
    push_cast
    ring
  have hopp : constAppraisal d μ bias (.enter r k (!b (bitPos d r (cyclicSucc k)))) =
      H (cyclicSucc k) - 24 - 2 * μ := by
    rw [constAppraisal_enter, hlane, laneBias, ite_eq_right (by simp), ite_eq_right (by omega)]
    ring
  refine biasChoiceTie_head_enter (q := b (bitPos d r (cyclicSucc k))) ?_ ?_ ?_
  · rw [Shape.move_head_of_lap hσ', ite_eq_left hc]
  · rw [hsel, hopp, hX]
    linarith
  · rw [hsel]
    exact hexit

/-- **A head of a lap in a bias step.**  If the head of block `k` enters the selected root of the
next block under `σ'`, where the lanes follow `laneBias` with opposite suffix length `s < 5`, and
its exit is worse, the bias step condition holds there. -/
theorem biasChoice_head_of_laneBias {r : Side} {b : ℕ → Bool} {s s' : ℕ} {c' : Bool}
    {X H : ℕ → ℝ} (hσ' : σ'.ring r = .lap b s' c') {k : Fin (r.size d)}
    (hc : c' = true ∨ (k : ℕ) + 1 < r.size d)
    (hlane : ∀ q : Bool,
      bias (.lane r (cyclicSucc k) q 0) = laneBias d μ X H r b s (cyclicSucc k) q 0)
    (hX : X (cyclicSucc k) = H (cyclicSucc k) + selReward d r b (cyclicSucc k) - 5 * μ)
    (hs : s < 5) (hμ1 : μ ≤ 1) (hr : -16 ≤ selReward d r b (cyclicSucc k))
    (hexit : constAppraisal d μ bias (.headExit r k) < X (cyclicSucc k) - μ) :
    BiasChoice μ bias σ σ' (.head r k) :=
  (biasChoiceTie_head_of_laneBias (σ := σ) (T := fun _ => True) hσ' hc hlane hX hs hμ1 hr
    hexit).biasChoice

/-- **A ring builds a lap, strictly.**  Under the hypotheses of `Maths.HowardGated.biasChoice_build`
every new move beats the other moves strictly, so the bias step condition holds with ties in any
set. -/
theorem biasChoiceTie_build {T : Move d → Prop} {r : Side} {b : ℕ → Bool}
    (h : IsMeanBias (weight d) σ.strategy (fun _ => μ) bias)
    (hσ : σ.ring r = .exits) (hσ' : σ'.ring r = .lap b 1 false)
    (Zp : Fin (r.size d) → Bool → ℝ) (Z : Fin (r.size d) → ℝ)
    (hlane : ∀ k p (j : Fin 5), bias (.lane r k p j) = Zp k p + j)
    (hhead : ∀ k, bias (.head r k) = Z k + 24 - μ)
    (hsel : ∀ k, Zp k (b (bitPos d r k)) = Z k)
    (hopp : ∀ (k : Fin (r.size d)) (p : Bool), p ≠ b (bitPos d r k) → Zp k p < Z k - 7)
    (hgrow : ∀ k : Fin (r.size d), (k : ℕ) + 1 < r.size d → Z k + 24 < Z (cyclicSucc k))
    (hwrap : ∀ k : Fin (r.size d), (k : ℕ) + 1 = r.size d → Z (cyclicSucc k) < Z k + 24)
    (hμ : 0 ≤ μ) (hμ1 : μ < 1) (hr : ∀ (k : Fin (r.size d)) p, -16 ≤ lastReward d r k p) :
    (∀ k p j, BiasChoiceTie T μ bias σ σ' (.lane r k p j)) ∧
      ∀ k, BiasChoiceTie T μ bias σ σ' (.head r k) := by
  have hexit : ∀ k p j, constAppraisal d μ bias (.exit r k p j) = Zp k p + j := by
    intro k p j
    have := h.appraisal_self (.lane r k p j)
    rw [Shape.strategy_apply, Shape.move_lane_of_exits hσ] at this
    rw [← hlane]
    exact this
  have hhexit : ∀ k, constAppraisal d μ bias (.headExit r k) = Z k + 24 - μ := by
    intro k
    have := h.appraisal_self (.head r k)
    rw [Shape.strategy_apply, Shape.move_head_of_exits hσ] at this
    rw [← hhead]
    exact this
  have hle : ∀ k p, Zp k p ≤ Z k := by
    intro k p
    by_cases hp : p = b (bitPos d r k)
    · rw [hp, hsel]
    · linarith [hopp k p hp]
  refine ⟨fun k p j => ?_, fun k => ?_⟩
  · have hj := j.isLt
    have hj4 : (j : ℝ) ≤ 4 := by exact_mod_cast (show (j : ℕ) ≤ 4 by omega)
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have hrk := hr k p
    have hres : constAppraisal d μ bias (.reset r k p j) = Z k - 2 * μ := by
      rw [constAppraisal_reset, hhead]
      ring
    have hadv4 : ¬(j : ℕ) + 1 < 5 → constAppraisal d μ bias (.advance r k p j) =
        lastReward d r k p + Z k + 24 - 2 * μ := by
      intro h4
      rw [constAppraisal_advance, dite_eq_right h4, hhead]
      ring
    have hadv : (j : ℕ) + 1 < 5 → constAppraisal d μ bias (.advance r k p j) =
        Zp k p + j + 1 - μ := by
      intro h4
      rw [constAppraisal_advance, dite_eq_left h4, hlane]
      push_cast
      ring
    by_cases hp : p = b (bitPos d r k)
    · have hz : Zp k p = Z k := by rw [hp, hsel]
      refine biasChoiceTie_lane (m := .advance r k p j) ?_ (fun _ => ?_) (fun h => absurd rfl h)
        (fun _ => ?_)
      · rw [Shape.move_lane_of_lap hσ', ite_eq_left (Or.inl hp)]
      · rw [hres]
        by_cases h4 : (j : ℕ) + 1 < 5
        · rw [hadv h4, hz]
          linarith
        · rw [hadv4 h4]
          linarith
      · rw [hexit, hz]
        by_cases h4 : (j : ℕ) + 1 < 5
        · rw [hadv h4, hz]
          linarith
        · rw [hadv4 h4]
          linarith
    · have hz := hopp k p hp
      by_cases h4 : (j : ℕ) + 1 < 5
      · refine biasChoiceTie_lane (m := .reset r k p j) ?_ (fun h => absurd rfl h) (fun _ => ?_)
          (fun _ => ?_)
        · rw [Shape.move_lane_of_lap hσ', ite_eq_right (not_or.2 ⟨hp, by omega⟩)]
        · rw [hres, hadv h4]
          have : (j : ℝ) ≤ 3 := by exact_mod_cast (show (j : ℕ) ≤ 3 by omega)
          linarith
        · rw [hres, hexit]
          have : (j : ℝ) ≤ 3 := by exact_mod_cast (show (j : ℕ) ≤ 3 by omega)
          linarith
      · refine biasChoiceTie_lane (m := .advance r k p j) ?_ (fun _ => ?_) (fun h => absurd rfl h)
          (fun _ => ?_)
        · rw [Shape.move_lane_of_lap hσ', ite_eq_left (Or.inr (by omega))]
        · rw [hres, hadv4 h4]
          linarith
        · rw [hexit, hadv4 h4]
          linarith
  · have hk := k.isLt
    have hent : ∀ q, constAppraisal d μ bias (.enter r k q) = Zp (cyclicSucc k) q - μ := by
      intro q
      rw [constAppraisal_enter, hlane]
      simp only [Fin.val_zero, CharP.cast_eq_zero]
      ring
    by_cases hlt : (k : ℕ) + 1 < r.size d
    · refine biasChoiceTie_head_enter (q := b (bitPos d r (cyclicSucc k))) ?_ ?_ ?_
      · rw [Shape.move_head_of_lap hσ', ite_eq_left (Or.inr hlt)]
      · rw [hent, hent, hsel]
        linarith [hopp (cyclicSucc k) (!b (bitPos d r (cyclicSucc k))) (by simp)]
      · rw [hhexit, hent, hsel]
        linarith [hgrow k hlt]
    · have hlast : (k : ℕ) + 1 = r.size d := by omega
      refine biasChoiceTie_head_exit ?_ ?_ ?_
      · rw [Shape.move_head_of_lap hσ', ite_eq_right (by simp [hlt])]
      · rw [hent, hhexit]
        linarith [hle (cyclicSucc k) false, hwrap k hlast]
      · rw [hent, hhexit]
        linarith [hle (cyclicSucc k) true, hwrap k hlast]

/-- **A ring builds a lap.**  If every lane vertex and head of ring `r` exits under `σ`, its lane
vertex `(p, j)` of block `k` has bias `Z_k^p + j` and its head bias `Z_k + 24 - μ`, where
`Z_k = Z_k^(b_k)` and the opposite root lies more than `7` below, and `Z` grows by more than `24`
from each block to the next but not at the wrap, then the bias step condition towards the open lap
of `b` with opposite suffix length one holds at every lane vertex and head of `r`. -/
theorem biasChoice_build {r : Side} {b : ℕ → Bool}
    (h : IsMeanBias (weight d) σ.strategy (fun _ => μ) bias)
    (hσ : σ.ring r = .exits) (hσ' : σ'.ring r = .lap b 1 false)
    (Zp : Fin (r.size d) → Bool → ℝ) (Z : Fin (r.size d) → ℝ)
    (hlane : ∀ k p (j : Fin 5), bias (.lane r k p j) = Zp k p + j)
    (hhead : ∀ k, bias (.head r k) = Z k + 24 - μ)
    (hsel : ∀ k, Zp k (b (bitPos d r k)) = Z k)
    (hopp : ∀ (k : Fin (r.size d)) (p : Bool), p ≠ b (bitPos d r k) → Zp k p < Z k - 7)
    (hgrow : ∀ k : Fin (r.size d), (k : ℕ) + 1 < r.size d → Z k + 24 < Z (cyclicSucc k))
    (hwrap : ∀ k : Fin (r.size d), (k : ℕ) + 1 = r.size d → Z (cyclicSucc k) < Z k + 24)
    (hμ : 0 ≤ μ) (hμ1 : μ < 1) (hr : ∀ (k : Fin (r.size d)) p, -16 ≤ lastReward d r k p) :
    (∀ k p j, BiasChoice μ bias σ σ' (.lane r k p j)) ∧
      ∀ k, BiasChoice μ bias σ σ' (.head r k) :=
  have h' := biasChoiceTie_build (T := fun _ => True) h hσ hσ' Zp Z hlane hhead hsel hopp hgrow
    hwrap hμ hμ1 hr
  ⟨fun k p j => (h'.1 k p j).biasChoice, fun k => (h'.2 k).biasChoice⟩

end Ring

/-! ### Selected roots and rewards -/

section Lap

variable {r : Side} {b : ℕ → Bool}

/-- Consecutive selected roots of a closed lap: `X_(k+1) = X_k + 6μ - r_k`. -/
theorem lapRoot_succ (k : ℕ) :
    lapRoot d r b (k + 1) = lapRoot d r b k + 6 * lapMean d r b - selReward d r b k := by
  unfold lapRoot
  rw [sum_range_succ]
  push_cast
  ring

/-- The difference of two selected roots of a closed lap. -/
theorem lapRoot_sub_lapRoot {k k' : ℕ} (h : k ≤ k') :
    lapRoot d r b k' - lapRoot d r b k =
      6 * ((k' : ℝ) - k) * lapMean d r b - ∑ m ∈ Ico k k', selReward d r b m := by
  unfold lapRoot
  rw [← sum_range_add_sum_Ico _ h]
  ring

/-- The difference of two selected roots of an open lap. -/
theorem openRoot_sub_openRoot {μ h : ℝ} {k k' : ℕ} (hk : k ≤ k') (hk' : k' ≤ r.size d) :
    openRoot d r b μ h k - openRoot d r b μ h k' = ∑ m ∈ Ico k k', (selReward d r b m - 6 * μ) := by
  unfold openRoot
  rw [← sum_Ico_consecutive _ hk hk']
  ring

/-- The selected rewards of a lap sum to `6N` times its mean. -/
theorem sum_selReward (hN : r.size d ≠ 0) :
    ∑ m ∈ range (r.size d), selReward d r b m = 6 * r.size d * lapMean d r b := by
  have hN' : (6 * (r.size d : ℝ)) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast hN)
  unfold lapMean
  rw [mul_div_cancel₀ _ hN']

/-- The perturbation is nonnegative. -/
theorem perturbation_nonneg : 0 ≤ perturbation d := by
  unfold perturbation
  positivity

/-- The perturbation is at most one. -/
theorem perturbation_le_one : perturbation d ≤ 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [perturbation]
  · unfold perturbation
    have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have h2 : (4 : ℝ) ≤ 2 ^ (d + 1) := by
      have : (2 : ℕ) ^ 2 ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
    rw [div_le_one (by positivity)]
    nlinarith

/-- The weight of a bit is nonnegative. -/
theorem bitWeight_nonneg (i : ℕ) : 0 ≤ bitWeight d i := by
  unfold bitWeight
  positivity

/-- The weight of a bit below `d` is at most one. -/
theorem bitWeight_le_one {i : ℕ} (hi : i < d) : bitWeight d i ≤ 1 := by
  unfold bitWeight
  rw [div_le_one (by positivity)]
  exact pow_le_pow_right₀ (by norm_num) hi.le

/-- The last-advance rewards lie between `-16` and `17`. -/
theorem lastReward_bounds {k : ℕ} (hk : k < r.size d) (p : Bool) :
    -16 ≤ lastReward d r k p ∧ lastReward d r k p ≤ 17 := by
  cases r with
  | a =>
    simp only [Side.size_a] at hk
    have h1 := bitWeight_le_one hk
    have h0 := bitWeight_nonneg (d := d) k
    simp only [lastReward]
    split_ifs <;> constructor <;> linarith
  | b =>
    simp only [Side.size_b] at hk
    have hε0 := perturbation_nonneg (d := d)
    have hε1 := perturbation_le_one (d := d)
    have h1 := bitWeight_le_one (d := d) (show k - 2 * d < d by omega)
    have h0 := bitWeight_nonneg (d := d) (k - 2 * d)
    simp only [lastReward]
    split_ifs <;> constructor <;> linarith

/-- The last-advance rewards of ring `A` are nonnegative. -/
theorem lastReward_a_nonneg (k : ℕ) (p : Bool) : 0 ≤ lastReward d .a k p := by
  simp only [lastReward]
  split_ifs
  · exact bitWeight_nonneg k
  · exact le_rfl

/-- Block `k < d` of ring `B` carries bit `k`. -/
theorem bitPos_b_of_lt {k : ℕ} (hk : k < d) : bitPos d .b k = k := by
  simp [bitPos, hk]

/-- Block `d + i` of ring `B` carries bit `i`. -/
theorem bitPos_b_middle {i : ℕ} (hi : i < d) : bitPos d .b (d + i) = i := by
  simp only [bitPos]
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  omega

/-- The selected rewards of the first group of `B` vanish. -/
theorem selReward_b_of_lt {k : ℕ} (hk : k < d) : selReward d .b b k = 0 := by
  simp [selReward, lastReward, hk]

/-- The selected reward of block `d + i` of `B` is `-16` at a zero bit and `0` at a one bit. -/
theorem selReward_b_middle {i : ℕ} (hi : i < d) :
    selReward d .b b (d + i) = if b i then 0 else -16 := by
  have e1 : ¬d + i < d := by omega
  have e2 : d + i < 2 * d := by omega
  rw [selReward, bitPos_b_middle hi]
  simp only [lastReward, e1, e2, ite_true, ite_false]

/-- The selected rewards of the first two groups of `B` are not positive. -/
theorem selReward_b_nonpos {k : ℕ} (hk : k < 2 * d) : selReward d .b b k ≤ 0 := by
  by_cases h : k < d
  · rw [selReward_b_of_lt h]
  · obtain ⟨i, rfl⟩ : ∃ i, k = d + i := ⟨k - d, by omega⟩
    rw [selReward_b_middle (by omega)]
    split_ifs <;> norm_num

/-- The selected roots of `B` do not decrease over its first two groups. -/
theorem lapRoot_b_mono (hμ : 0 ≤ lapMean d .b b) {k k' : ℕ} (h : k ≤ k') (h' : k' ≤ 2 * d) :
    lapRoot d .b b k ≤ lapRoot d .b b k' := by
  have hsub := lapRoot_sub_lapRoot (d := d) (r := .b) (b := b) h
  have hsum : ∑ m ∈ Ico k k', selReward d .b b m ≤ 0 :=
    sum_nonpos fun m hm => selReward_b_nonpos (by simp only [mem_Ico] at hm; omega)
  have hkk : (0 : ℝ) ≤ (k' : ℝ) - k := by
    have : (k : ℝ) ≤ k' := by exact_mod_cast h
    linarith
  have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hkk) hμ
  linarith

/-- One more bit counts one more zero exactly when it is zero. -/
theorem zerosBelow_succ (b : ℕ → Bool) (i : ℕ) :
    zerosBelow b (i + 1) = zerosBelow b i + if b i then 0 else 1 := by
  simp only [zerosBelow, card_filter, sum_range_succ]
  cases b i
  · simp only [↓reduceIte, Bool.false_eq_true]
  · simp only [↓reduceIte, Bool.true_eq_false, add_zero]

/-- **The middle group of `B`**: the selected rewards of blocks `i, …, d + i - 1` sum to `-16`
times the number of zero bits below `i`. -/
theorem sum_selReward_b_Ico {i : ℕ} (hi : i ≤ d) :
    ∑ m ∈ Ico i (d + i), selReward d .b b m = -16 * zerosBelow b i := by
  induction i with
  | zero =>
    have : zerosBelow b 0 = 0 := by simp [zerosBelow]
    rw [this, add_zero, Nat.cast_zero, mul_zero]
    exact sum_eq_zero fun m hm => selReward_b_of_lt (by simp only [mem_Ico] at hm; omega)
  | succ i ih =>
    have hd : 1 ≤ d := by omega
    have h1 := sum_Ico_succ_top (show i + 1 ≤ d + i by omega) (selReward d .b b)
    have h2 := sum_eq_sum_Ico_succ_bot (show i < d + i by omega) (selReward d .b b)
    rw [show d + (i + 1) = d + i + 1 by ring, h1]
    have e : ∑ m ∈ Ico (i + 1) (d + i), selReward d .b b m =
        ∑ m ∈ Ico i (d + i), selReward d .b b m - selReward d .b b i := by
      rw [h2]
      ring
    rw [e, ih (by omega), selReward_b_of_lt (by omega), selReward_b_middle (by omega),
      zerosBelow_succ]
    cases b i <;> simp only [↓reduceIte, Bool.false_eq_true] <;> push_cast <;> ring

/-- **The difference across one group of `B`**: `X_(d+i) - X_i = 6dμ + 16 z_i` for the selected
roots of the closed lap. -/
theorem lapRoot_middle_sub {i : ℕ} (hi : i ≤ d) :
    lapRoot d .b b (d + i) - lapRoot d .b b i =
      6 * d * lapMean d .b b + 16 * zerosBelow b i := by
  rw [lapRoot_sub_lapRoot (by omega), sum_selReward_b_Ico hi]
  push_cast
  ring

/-- The difference across one group of an open lap on `B`: `X'_(d+i) - X'_i = 6dμ + 16 z_i`. -/
theorem openRoot_middle_sub {μ h : ℝ} {i : ℕ} (hi : i ≤ d) :
    openRoot d .b b μ h (d + i) - openRoot d .b b μ h i = 6 * d * μ + 16 * zerosBelow b i := by
  have := openRoot_sub_openRoot (d := d) (r := .b) (b := b) (μ := μ) (h := h)
    (show i ≤ d + i by omega) (by simp only [Side.size_b]; omega)
  rw [sum_sub_distrib, sum_selReward_b_Ico hi, sum_const, Nat.card_Ico, nsmul_eq_mul] at this
  rw [show d + i - i = d by omega] at this
  linarith

end Lap

/-! ### The carry rule -/

/-- The zeros below `i + 1` of the bits of `l`: bit `0` and the zeros below `i` of `⌊l / 2⌋`. -/
theorem zerosBelow_testBit_succ (l i : ℕ) :
    zerosBelow l.testBit (i + 1) =
      (if l.testBit 0 then 0 else 1) + zerosBelow (l / 2).testBit i := by
  simp only [zerosBelow, card_filter]
  rw [sum_range_succ']
  simp only [Nat.testBit_succ]
  cases l.testBit 0
  · simp only [↓reduceIte, Bool.false_eq_true]
    omega
  · simp only [↓reduceIte, Bool.true_eq_false]
    omega

/-- **The carry rule**: bit `i` of `l + 1` is bit `i` of `l`, flipped exactly when no bit of `l`
below `i` is zero. -/
theorem testBit_succ_eq (l i : ℕ) :
    (l + 1).testBit i = if zerosBelow l.testBit i = 0 then !l.testBit i else l.testBit i := by
  induction i generalizing l with
  | zero =>
    simp only [zerosBelow, range_zero, filter_empty, card_empty, ite_true, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one l with h | h <;> simp [h, Nat.add_mod]
  | succ i ih =>
    rw [Nat.testBit_succ, Nat.testBit_succ, zerosBelow_testBit_succ]
    rcases Nat.mod_two_eq_zero_or_one l with h | h
    · have h0 : l.testBit 0 = false := by simp [Nat.testBit_zero, h]
      rw [show (l + 1) / 2 = l / 2 by omega, h0]
      simp
    · have h0 : l.testBit 0 = true := by simp [Nat.testBit_zero, h]
      rw [show (l + 1) / 2 = l / 2 + 1 by omega, h0, ih]
      simp

/-! ### The private gates of a word -/

/-- **The lane gates of a word pick their better move.**  For lane biases of ring `B` following
`laneBias` with roots resetting on the opposite lanes, and `X_(d+i) - X_i = u + 16 z_i`, the first
move of the private gate of `(p, j)` of `A_i` leads to the bias `laneBias … (d + i) p 0` and the
second, `8` dearer, to `laneBias … i (!p) 0`: the second is strictly better when the gate of the
word `b` takes it, and the first is at least as good otherwise. -/
theorem gateLane_sign {b : ℕ → Bool} {s : ℕ} {μ u : ℝ} {X H : ℕ → ℝ} (i : Fin d) (p : Bool)
    (hX : ∀ k, X k = H k + selReward d .b b k - 5 * μ) (hs : s < 5)
    (hdiff : X (d + i) - X i = u + 16 * zerosBelow b i)
    (hu : 0 ≤ u) (hμ : 0 ≤ μ) (hsmall : u + 4 * μ < 16) :
    ((GateShape.ofWord b : GateShape d).lane i p = true →
      laneBias d μ X H .b b s (d + i) p 0 < 8 + laneBias d μ X H .b b s i (!p) 0) ∧
    ((GateShape.ofWord b : GateShape d).lane i p = false →
      8 + laneBias d μ X H .b b s i (!p) 0 ≤ laneBias d μ X H .b b s (d + i) p 0) := by
  have hi := i.isLt
  have hX1 := hX (d + i)
  have hX2 := hX i
  rw [selReward_b_middle hi] at hX1
  rw [selReward_b_of_lt hi] at hX2
  have hz := zerosBelow_succ b i
  simp only [GateShape.ofWord, laneBias, bitPos_b_middle hi, bitPos_b_of_lt hi,
    decide_eq_true_eq, decide_eq_false_iff_not]
  have hz0 : (0 : ℝ) ≤ zerosBelow b i := Nat.cast_nonneg _
  by_cases hp : p = b i
  · have hnp : (!p) ≠ b i := by rw [hp]; simp
    rw [ite_eq_left hp, ite_eq_right hnp, ite_eq_right (by omega)]
    refine ⟨fun h => absurd h.1 (not_not.2 hp), fun _ => ?_⟩
    push_cast
    linarith
  · have hnp : (!p) = b i := by
      cases p <;> cases hbi : b i <;> simp_all
    rw [ite_eq_right hp, ite_eq_left hnp, ite_eq_right (by omega)]
    push_cast
    cases hbi : b i
    · rw [hbi] at hX1 hz
      simp only [Bool.false_eq_true, ite_false] at hX1 hz
      constructor
      · rintro ⟨-, h1⟩
        have : zerosBelow b i = 0 := by omega
        rw [this] at hdiff
        push_cast at hdiff
        linarith
      · intro h1
        have : 1 ≤ zerosBelow b i := by
          by_contra h2
          exact h1 ⟨by rw [← hbi]; exact hp, by omega⟩
        have : (1 : ℝ) ≤ zerosBelow b i := by exact_mod_cast this
        linarith
    · rw [hbi] at hX1 hz
      simp only [ite_true, add_zero] at hX1 hz
      constructor
      · rintro ⟨-, h1⟩
        have : (zerosBelow b i : ℝ) ≤ 1 := by exact_mod_cast (show zerosBelow b i ≤ 1 by omega)
        linarith
      · intro h1
        have : 2 ≤ zerosBelow b i := by
          by_contra h2
          exact h1 ⟨by rw [← hbi]; exact hp, by omega⟩
        have : (2 : ℝ) ≤ zerosBelow b i := by exact_mod_cast this
        linarith

/-- **The lane gates of a word pick their better move strictly at a positive mean.**  Under the
hypotheses of `Maths.HowardGated.gateLane_sign` and `0 < μ`, the first move is strictly better
when the gate of the word `b` takes it: the margin is at least `u + 4μ`. -/
theorem gateLane_sign_lt {b : ℕ → Bool} {s : ℕ} {μ u : ℝ} {X H : ℕ → ℝ} (i : Fin d) (p : Bool)
    (hX : ∀ k, X k = H k + selReward d .b b k - 5 * μ) (hs : s < 5)
    (hdiff : X (d + i) - X i = u + 16 * zerosBelow b i)
    (hu : 0 ≤ u) (hμ : 0 < μ) (hsmall : u + 4 * μ < 16) :
    (GateShape.ofWord b : GateShape d).lane i p = false →
      8 + laneBias d μ X H .b b s i (!p) 0 < laneBias d μ X H .b b s (d + i) p 0 := by
  have hi := i.isLt
  have hX1 := hX (d + i)
  have hX2 := hX i
  rw [selReward_b_middle hi] at hX1
  rw [selReward_b_of_lt hi] at hX2
  have hz := zerosBelow_succ b i
  simp only [GateShape.ofWord, laneBias, bitPos_b_middle hi, bitPos_b_of_lt hi,
    decide_eq_false_iff_not]
  have hz0 : (0 : ℝ) ≤ zerosBelow b i := Nat.cast_nonneg _
  by_cases hp : p = b i
  · have hnp : (!p) ≠ b i := by rw [hp]; simp
    rw [ite_eq_left hp, ite_eq_right hnp, ite_eq_right (by omega)]
    intro _
    push_cast
    linarith
  · have hnp : (!p) = b i := by
      cases p <;> cases hbi : b i <;> simp_all
    rw [ite_eq_right hp, ite_eq_left hnp, ite_eq_right (by omega)]
    push_cast
    cases hbi : b i
    · rw [hbi] at hX1 hz
      simp only [Bool.false_eq_true, ite_false] at hX1 hz
      intro h1
      have : 1 ≤ zerosBelow b i := by
        by_contra h2
        exact h1 ⟨by rw [← hbi]; exact hp, by omega⟩
      have : (1 : ℝ) ≤ zerosBelow b i := by exact_mod_cast this
      linarith
    · rw [hbi] at hX1 hz
      simp only [ite_true, add_zero] at hX1 hz
      intro h1
      have : 2 ≤ zerosBelow b i := by
        by_contra h2
        exact h1 ⟨by rw [← hbi]; exact hp, by omega⟩
      have : (2 : ℝ) ≤ zerosBelow b i := by exact_mod_cast this
      linarith

/-- **The head gates of a word pick their better move**: with `X_(d+i) - X_i = u + 16 z_i` and
`0 ≤ u < 8`, the head of `B_(d+i-1)`, of bias `X_(d+i) - μ`, beats the head of `B_(i-1)`, of bias
`X_i - μ` but `8` dearer, exactly when some bit below `i` is zero. -/
theorem gateHead_sign {b : ℕ → Bool} {u : ℝ} {X : ℕ → ℝ} (i : Fin d)
    (hdiff : X (d + i) - X i = u + 16 * zerosBelow b i) (hu : 0 ≤ u) (hu8 : u < 8) :
    ((GateShape.ofWord b : GateShape d).head i = true → X (d + i) < X i + 8) ∧
    ((GateShape.ofWord b : GateShape d).head i = false → X i + 8 < X (d + i)) := by
  simp only [GateShape.ofWord, decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · intro h
    rw [h] at hdiff
    push_cast at hdiff
    linarith
  · intro h
    have : (1 : ℝ) ≤ zerosBelow b i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
    linarith

/-! ### Ring `A` building a lap from ring `B` -/

variable (d) in
/-- The bias, up to `K_i + j - 2μ`, of the lane vertices `(p, j)` of block `A_i` while ring `B`
holds the closed lap of `b` with opposite suffix length `s` and the private gates follow `b`. -/
def buildRoot (b : ℕ → Bool) (s : ℕ) (i : Fin d) (p : Bool) : ℝ :=
  if (GateShape.ofWord b : GateShape d).lane i p then 8 + lapLane d .b b s i (!p) 0
  else lapLane d .b b s (d + i) p 0

variable (d) in
/-- The largest root value of block `A_i`, up to `K_i - 2μ`: `8 + X_i` when no bit of `b` below
`i` is zero and `X_(d+i)` otherwise, for the selected roots `X` of the closed lap of `b` on
`B`. -/
def buildTop (b : ℕ → Bool) (i : ℕ) : ℝ :=
  if zerosBelow b i = 0 then 8 + lapRoot d .b b i else lapRoot d .b b (d + i)

section Build

variable {b b' : ℕ → Bool} {s : ℕ}

/-- The largest root value is `max (X_(d+i)) (X_i + 8)`. -/
theorem buildTop_eq_max (hμ : 0 ≤ lapMean d .b b) (hu : 6 * d * lapMean d .b b < 8) {i : ℕ}
    (hi : i ≤ d) : buildTop d b i = max (lapRoot d .b b (d + i)) (lapRoot d .b b i + 8) := by
  have hdiff := lapRoot_middle_sub (b := b) hi
  have hd0 : (0 : ℝ) ≤ 6 * d * lapMean d .b b := by positivity
  unfold buildTop
  split_ifs with hz
  · rw [hz] at hdiff
    push_cast at hdiff
    rw [max_eq_right (by linarith)]
    ring
  · have : (1 : ℝ) ≤ zerosBelow b i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hz
    rw [max_eq_left (by linarith)]

/-- The largest root values do not decrease from block to block. -/
theorem buildTop_mono (hμ : 0 ≤ lapMean d .b b) (hu : 6 * d * lapMean d .b b < 8) {i i' : ℕ}
    (h : i ≤ i') (h' : i' < d) : buildTop d b i ≤ buildTop d b i' := by
  rw [buildTop_eq_max hμ hu (by omega), buildTop_eq_max hμ hu (by omega)]
  exact max_le_max (lapRoot_b_mono hμ (by omega) (by omega))
    (by linarith [lapRoot_b_mono (b := b) hμ h (by omega)])

private theorem buildRoot_carry_fin (i : Fin d)
    (hb' : b' i = if zerosBelow b i = 0 then !b i else b i) :
    buildRoot d b s i (b' i) = buildTop d b i := by
  have hi := i.isLt
  unfold buildRoot buildTop
  split_ifs at hb' with hz
  · rw [hb', ite_eq_left (by simp [GateShape.ofWord, zerosBelow_succ, hz]; cases b i <;> simp)]
    simp only [Bool.not_not, ite_eq_left hz]
    rw [lapLane, laneBias, bitPos_b_of_lt hi, ite_eq_left rfl]
    simp
  · rw [hb', ite_eq_right (by simp [GateShape.ofWord]), ite_eq_right hz]
    rw [lapLane, laneBias, bitPos_b_middle hi, ite_eq_left rfl]
    simp

private theorem buildRoot_lt_fin (i : Fin d) (hμ : 0 ≤ lapMean d .b b)
    (hu : 6 * d * lapMean d .b b < 1) (hs : s < 5)
    (hb' : b' i = if zerosBelow b i = 0 then !b i else b i) :
    buildRoot d b s i (!b' i) < buildTop d b i - 7 := by
  have hi := i.isLt
  have hdiff := lapRoot_middle_sub (b := b) (show (i : ℕ) ≤ d by omega)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hμ4 : 4 * lapMean d .b b < 1 := by nlinarith
  have hr : -16 ≤ selReward d .b b (d + i) := (lastReward_bounds (d := d) (r := .b)
    (show d + (i : ℕ) < Side.b.size d by simp only [Side.size_b]; omega) _).1
  have hu0 : 0 ≤ 6 * (d : ℝ) * lapMean d .b b := by positivity
  unfold buildRoot buildTop
  split_ifs at hb' with hz
  · rw [hb', Bool.not_not, ite_eq_right (by simp [GateShape.ofWord]), ite_eq_left hz]
    rw [lapLane, laneBias, bitPos_b_middle hi, ite_eq_left rfl]
    rw [hz] at hdiff
    push_cast at hdiff ⊢
    linarith
  · rw [hb', ite_eq_right hz]
    have hz1 : (1 : ℝ) ≤ zerosBelow b i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hz
    split_ifs with hg
    · rw [lapLane, laneBias, bitPos_b_of_lt hi, Bool.not_not, ite_eq_left rfl]
      push_cast
      linarith
    · rw [lapLane, laneBias, bitPos_b_middle hi, ite_eq_right (by simp), ite_eq_right (by omega),
        lapHead]
      linarith

private theorem gateHeadBias_ofWord_fin (i : Fin d) :
    gateHeadBias d b (.ofWord b) i =
      exitOffset d i + 24 - 2 * lapMean d .b b + buildTop d b i := by
  have e1 := lapHead_cyclicPred (d := d) (r := .b) (b := b) rfl (firstBlock i)
  have e2 := lapHead_cyclicPred (d := d) (r := .b) (b := b) rfl (middleBlock i)
  simp only [val_firstBlock, val_middleBlock] at e1 e2
  simp only [gateHeadBias, GateShape.ofWord, decide_eq_true_eq, buildTop]
  split_ifs
  · rw [e1]
    ring
  · rw [e2]
    ring

private theorem gateLaneBias_ofWord_fin (i : Fin d) (p : Bool) (j : ℕ) :
    -lapMean d .b b + gateLaneBias d b s (.ofWord b) i p j =
      exitOffset d i - 2 * lapMean d .b b + buildRoot d b s i p + j := by
  unfold gateLaneBias buildRoot
  split_ifs <;> simp only [val_firstBlock, val_middleBlock] <;> ring

/-- **The preferred root of `A_i` is that of bit `i` of the next word**, of value
`buildTop`, when `b'` is `b` with the carry rule applied. -/
theorem buildRoot_carry (i : Fin (Side.a.size d))
    (hb' : b' i = if zerosBelow b i = 0 then !b i else b i) :
    buildRoot d b s i (b' i) = buildTop d b i :=
  buildRoot_carry_fin (d := d) i hb'

/-- **The opposite root of `A_i` lies more than `7` below the preferred one.** -/
theorem buildRoot_lt (i : Fin (Side.a.size d)) (hμ : 0 ≤ lapMean d .b b)
    (hu : 6 * d * lapMean d .b b < 1) (hs : s < 5)
    (hb' : b' i = if zerosBelow b i = 0 then !b i else b i) :
    buildRoot d b s i (!b' i) < buildTop d b i - 7 :=
  buildRoot_lt_fin (d := d) i hμ hu hs hb'

/-- **The head gate of `A_i` under the gates of `b`**: its bias is `K_i + 24 - 2μ` plus the
largest root value. -/
theorem gateHeadBias_ofWord (i : Fin (Side.a.size d)) :
    gateHeadBias d b (.ofWord b) i =
      exitOffset d i + 24 - 2 * lapMean d .b b + buildTop d b i :=
  gateHeadBias_ofWord_fin (d := d) i

/-- The lane vertices of ring `A`, exiting into the private gates of `b`, have bias
`K_i + j - 2μ` plus their root value. -/
theorem gateLaneBias_ofWord (i : Fin (Side.a.size d)) (p : Bool) (j : ℕ) :
    -lapMean d .b b + gateLaneBias d b s (.ofWord b) i p j =
      exitOffset d i - 2 * lapMean d .b b + buildRoot d b s i p + j :=
  gateLaneBias_ofWord_fin (d := d) i p j

end Build

end Maths.HowardGated
