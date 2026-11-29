/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.StrategyIteration.HowardGatedOpen
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Bound

/-!
# The gated two-ring instance: the second step of a passage

After `3n + 1` steps of the run on the gated two-ring instance (`Maths.HowardGated.runStrategy`),
`n < 2^(d+1) - 1`, the old ring keeps the closed lap of `word n` and the other ring holds the
open lap of `word (n + 1)` with opposite suffix length one.  This file proves that the next step
is forced: it is the bias step to the strategy after `3n + 2` steps, which closes the new lap
(`Maths.HowardGated.isStep_runStrategy_three_mul_add_one`).

**The ring being built.**  As in the first step, the exit of the head of block `k` of the new
ring has appraisal `Z_k + 24 - μ`, and the exits of its lane vertices have appraisals
`Z_k^p + j`.  The last head keeps the bias `Z_(N-1) + 24 - μ` of its exit, and going back along
the open lap every other head beats its exit by at least `40` (`Maths.HowardGated.openHead_ge`,
`Maths.HowardGated.openHead_gt`), because `Z` grows by more than `62` from block to block while
the selected rewards are at least `-16`.  So every exit of the new ring stays worse than the
current move, the opposite suffixes grow to two, and the heads but the last keep their moves.  The
last head closes the lap: by `Maths.HowardGated.openRoot_zero` the closing move beats its exit by
`6N (μ_(n+1) - μ_n) > 0`.

**The private gates.**  While ring `B` is built they move from `GateShape.opening` to the gates
of the word, which pick their better moves on the open lap (`Maths.HowardGated.gateLane_sign`,
`Maths.HowardGated.gateHead_sign` with `X'_(d+i) - X'_i = 6dμ + 16 z_i`,
`Maths.HowardGated.openRoot_middle_sub`), except at the head of `A_0`, whose second move wins by
`8 - 6dμ - 18d (μ_(n+1) - μ_n) > 0`.  An equality of a lane gate, which occurs at `n = 0`, is
resolved by keeping the first move, the one of the word.  While ring `A` is built the gates keep
their moves.

**Ring `A` for any suffix lengths.**  While ring `A` is built, the argument works for any
opposite suffix lengths `s_A, s_B < 5` and either sign of `μ_A - μ_B ≠ 0`, where `μ_A` is the
mean of the new lap on `A` and `μ_B` that of the closed lap on `B`: the last head of `A` closes the
lap when `μ_B < μ_A` and keeps its exit when `μ_A < μ_B`, the closing move then losing
`6d (μ_B - μ_A) > 0` (`Maths.HowardGated.biasChoice_growA_ring`,
`Maths.HowardGated.biasChoice_growA`).  The second step of a passage is the case `s_A = 1`,
`s_B = 3`, `μ_B < μ_A`.  While ring `B` is built, the argument likewise works for any opposite
suffix length `s < 5` of ring `A` (`Maths.HowardGated.biasChoice_close_toB_of_lt_five`).

## Main results

* `Maths.HowardGated.openHead_ge`, `Maths.HowardGated.openHead_gt`: the head biases along an open
  lap.
* `Maths.HowardGated.biasChoice_growA_ring`, `Maths.HowardGated.biasChoice_growA`: the bias step
  condition while ring `A` is built, whether its lap closes or stays open.
* `Maths.HowardGated.biasChoice_close_toB`, `Maths.HowardGated.biasChoice_close_toA`: the bias step
  condition at every vertex.
* `Maths.HowardGated.biasChoice_close_toB_of_lt_five`: the same while ring `B` is built, for every
  opposite suffix length `s < 5` of ring `A`.
* `Maths.HowardGated.biasChoiceTie_close_toB_of_lt_five`,
  `Maths.HowardGated.biasChoiceTie_growA_ring`, `Maths.HowardGated.biasChoiceTie_growA`: the same
  with their ties, which occur only at the mean `0`: the gate ties are the equalities of the lane
  gates at `n = 0`.
* `Maths.HowardGated.isStep_runStrategy_three_mul_add_one`: **the second step of every passage is
  forced**.

## Tags

Howard's algorithm, policy iteration, forced run, bias step, binary counter
-/

@[expose] public section

noncomputable section

namespace Maths.HowardGated

open Finset Function EdgeGraph EdgeGraph.PositionalStrategy HowardIteration

variable {d : ℕ}

/-! ### Biases along an open lap -/

section OpenLap

variable {r : Side} {b : ℕ → Bool} {μ h : ℝ}

/-- Every last-advance reward is at least `-16`. -/
theorem lastReward_ge (r : Side) (k : ℕ) (p : Bool) : -16 ≤ lastReward d r k p := by
  have hε := perturbation_nonneg (d := d)
  have hf := bitWeight_nonneg (d := d) k
  have hf' := bitWeight_nonneg (d := d) (k - 2 * d)
  cases r <;> simp only [lastReward] <;> split_ifs <;> linarith

/-- The selected roots of an open lap are at most `h + μ + 17N`. -/
theorem openRoot_le (hμ : 0 ≤ μ) (k : ℕ) : openRoot d r b μ h k ≤ h + μ + 17 * r.size d := by
  unfold openRoot
  have hsum : ∑ m ∈ Ico k (r.size d), (selReward d r b m - 6 * μ) ≤
      ∑ m ∈ Ico k (r.size d), (17 : ℝ) := sum_le_sum fun m hm => by
    have := (lastReward_bounds (d := d) (r := r) (k := m) (by simp only [mem_Ico] at hm; omega)
      (b (bitPos d r m))).2
    unfold selReward
    linarith
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
  have h2 : ((r.size d - k : ℕ) : ℝ) ≤ r.size d := by exact_mod_cast Nat.sub_le _ _
  linarith

/-- A root of an open lap whose opposite roots reset lies at most at the selected root. -/
theorem openLane_zero_le {s k : ℕ} {p : Bool} (hs : s < 5) (hμ : μ ≤ 2) :
    openLane d r b s μ h k p 0 ≤ openRoot d r b μ h k := by
  have := lastReward_ge (d := d) r k (b (bitPos d r k))
  unfold openLane laneBias openHead selReward
  split_ifs with h1 h2
  · simp
  · omega
  · linarith

/-- A head of an open lap lies at most `21` above the selected root of its block. -/
theorem openHead_le {k : ℕ} (hμ : μ ≤ 1) : openHead d r b μ h k ≤ openRoot d r b μ h k + 21 := by
  have := lastReward_ge (d := d) r k (b (bitPos d r k))
  unfold openHead selReward
  linarith

/-- Consecutive heads of an open lap: `H'_k = H'_(k+1) + r_(k+1) - 6μ`. -/
theorem openHead_succ {k : ℕ} (hk : k + 1 < r.size d) :
    openHead d r b μ h k = openHead d r b μ h (k + 1) + selReward d r b (k + 1) - 6 * μ := by
  rw [openHead_of_lt (s := 0) hk, openLane, laneBias, ite_eq_left rfl, openRoot_eq]
  push_cast
  ring

/-- The head before block `k ≥ 1` of an open lap: `H'_(k-1) = X'_k - μ`. -/
theorem openHead_pred {k : ℕ} (hk : 1 ≤ k) (hk' : k < r.size d) :
    openHead d r b μ h (k - 1) = openRoot d r b μ h k - μ := by
  have := openHead_of_lt (d := d) (r := r) (b := b) (μ := μ) (h := h) (s := 0) (k := k - 1)
    (by omega)
  rw [this, Nat.sub_add_cancel hk, openLane, laneBias, ite_eq_left rfl]
  push_cast
  ring

/-- **The heads of an open lap stay above the exits.**  If the last head has bias
`Z_(N-1) + 24 - μ` and `Z_(k+1) - Z_k + r_(k+1) - 6μ ≥ 0` below the last block, every head has
bias at least `Z_k + 24 - μ`. -/
theorem openHead_ge (Z : ℕ → ℝ) (hlast : h = Z (r.size d - 1) + 24 - μ)
    (hstep : ∀ k, k + 1 < r.size d → 0 ≤ Z (k + 1) - Z k + selReward d r b (k + 1) - 6 * μ) :
    ∀ k, k < r.size d → Z k + 24 - μ ≤ openHead d r b μ h k := by
  intro k hk
  obtain ⟨t, ht⟩ : ∃ t, k + t + 1 = r.size d := ⟨r.size d - 1 - k, by omega⟩
  induction t generalizing k with
  | zero =>
    rw [openHead_last (by omega), hlast, show r.size d - 1 = k by omega]
  | succ t ih =>
    have hk1 : k + 1 < r.size d := by omega
    have h1 := ih (k + 1) hk1 (by omega)
    have h2 := hstep k hk1
    rw [openHead_succ hk1]
    linarith

/-- **The heads of an open lap but the last beat the exits by `c`**, when
`Z_(k+1) - Z_k + r_(k+1) - 6μ ≥ c ≥ 0` below the last block. -/
theorem openHead_gt {c : ℝ} (Z : ℕ → ℝ) (hlast : h = Z (r.size d - 1) + 24 - μ)
    (hstep : ∀ k, k + 1 < r.size d → c ≤ Z (k + 1) - Z k + selReward d r b (k + 1) - 6 * μ)
    (hc : 0 ≤ c) : ∀ k, k + 1 < r.size d → Z k + 24 - μ + c ≤ openHead d r b μ h k := by
  intro k hk
  have h1 := openHead_ge Z hlast (fun k hk => le_trans hc (hstep k hk)) (k + 1) hk
  have h2 := hstep k hk
  rw [openHead_succ hk]
  linarith

end OpenLap

/-- The block before `B_(d+i)`. -/
theorem val_cyclicPred_middleBlock (i : Fin d) : (cyclicPred (middleBlock i) : ℕ) = d + i - 1 := by
  have := i.isLt
  rw [val_cyclicPred, ite_eq_right (by simp only [val_middleBlock]; omega), val_middleBlock]

/-- The block before `B_i`. -/
theorem val_cyclicPred_firstBlock (i : Fin d) :
    (cyclicPred (firstBlock i) : ℕ) = if (i : ℕ) = 0 then 3 * d - 1 else i - 1 := by
  rw [val_cyclicPred, val_firstBlock]
  rfl

/-- The root of `A` that the lane vertex `(p, j)` of `B_k` exits to. -/
theorem lapLane_bitOf {b : ℕ → Bool} {s : ℕ} (k : Fin (Side.b.size d)) (p : Bool) :
    lapLane d .a b s ((bitOf k : Fin (Side.a.size d)) : ℕ) p 0 =
      lapLane d .a b s (bitPos d .b k) p 0 := rfl

/-- The head of `A` that the head of `B_k` exits to. -/
theorem lapHead_bitOf {b : ℕ → Bool} (k : Fin (Side.b.size d)) :
    lapHead d .a b ((cyclicPred (bitOf k) : Fin (Side.a.size d)) : ℕ) =
      lapRoot d .a b (bitPos d .b k) - lapMean d .a b :=
  lapHead_cyclicPred (r := .a) (n := d) rfl (bitOf k)

/-! ### Closing the lap of ring `B` -/

section ToB

variable {b : ℕ → Bool} {s : ℕ}

/-- The last head of `B`, while it builds the open lap, has bias at most `-64d - 39`. -/
theorem lastHeadB_le (hd : d ≠ 0) (hu : 6 * d * lapMean d .a b < 1) :
    lastHeadB d b ≤ -(64 * (d : ℝ)) - 39 := by
  have hX := (lapRoot_a_bounds (b := b) hd (k := d - 1) (by omega)).2
  have hμ0 := lapMean_a_nonneg (d := d) (b := b)
  have hdd : ((3 * d - 1 : ℕ) : ℝ) = 3 * d - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  unfold lastHeadB exitOffset
  rw [hdd]
  linarith

/-- While ring `B` holds the open lap, the private gates of the lane vertices of `A` have bias
below `-200d`. -/
theorem openBiasB_laneGate_lt (hd : d ≠ 0) (hu : 6 * d * lapMean d .a b < 1) (i : Fin d)
    (p : Bool) (j : Fin 5) :
    openBiasB d b s b 1 .opening (lastHeadB d b) (.laneGate i p j) < -(200 * (d : ℝ)) := by
  have hi' : (i : ℝ) + 1 ≤ d := by exact_mod_cast i.isLt
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd
  have hj : (j : ℝ) ≤ 4 := by exact_mod_cast (show (j : ℕ) ≤ 4 by omega)
  have hμ0 := lapMean_a_nonneg (d := d) (b := b)
  have hμ1 : lapMean d .a b ≤ 1 := by nlinarith
  have hh := lastHeadB_le (b := b) hd hu
  have h1 := openLane_zero_le (d := d) (r := .b) (b := b) (s := 1) (μ := lapMean d .a b)
    (h := lastHeadB d b) (k := d + i) (p := p) (by norm_num) (by linarith)
  have h2 := openRoot_le (d := d) (r := .b) (b := b) (h := lastHeadB d b) hμ0 (d + i)
  simp only [Side.size_b] at h2
  push_cast at h2
  simp only [openBiasB, GateShape.opening, Bool.false_eq_true, ↓reduceIte, exitOffset]
  linarith

/-- While ring `B` holds the open lap, the private gates of the heads of `A` have bias below
`-100d`. -/
theorem openBiasB_headGate_lt (hd : d ≠ 0) (hu : 6 * d * lapMean d .a b < 1) (i : Fin d) :
    openBiasB d b s b 1 .opening (lastHeadB d b) (.headGate i) < -(100 * (d : ℝ)) := by
  have hi' : (i : ℝ) + 1 ≤ d := by exact_mod_cast i.isLt
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd
  have hμ0 := lapMean_a_nonneg (d := d) (b := b)
  have hμ1 : lapMean d .a b ≤ 1 := by nlinarith
  have hh := lastHeadB_le (b := b) hd hu
  have hH : ∀ m : ℕ, openHead d .b b (lapMean d .a b) (lastHeadB d b) m ≤
      lastHeadB d b + 1 + 51 * d + 21 := fun m => by
    have h1 := openHead_le (d := d) (r := .b) (b := b) (h := lastHeadB d b) (k := m) hμ1
    have h2 := openRoot_le (d := d) (r := .b) (b := b) (h := lastHeadB d b) hμ0 m
    simp only [Side.size_b] at h2
    push_cast at h2
    linarith
  have h1 := hH (cyclicPred (firstBlock i))
  have h2 := hH (cyclicPred (middleBlock i))
  have hfirst : exitOffset d i + 32 - lapMean d .a b +
      openHead d .b b (lapMean d .a b) (lastHeadB d b) (cyclicPred (firstBlock i)) <
        -(100 * (d : ℝ)) := by
    simp only [exitOffset]
    linarith
  have hmiddle : exitOffset d i + 24 - lapMean d .a b +
      openHead d .b b (lapMean d .a b) (lastHeadB d b) (cyclicPred (middleBlock i)) <
        -(100 * (d : ℝ)) := by
    simp only [exitOffset]
    linarith
  simp only [openBiasB]
  split_ifs
  · exact hfirst
  · exact hmiddle

/-- **The second step while ring `B` is built, with its ties**: under the hypotheses of
`Maths.HowardGated.biasChoice_close_toB_of_lt_five` the bias step condition holds with ties only at
the mean `0`, reset ties and gate ties. -/
theorem biasChoiceTie_close_toB_of_lt_five (hd : d ≠ 0) (hs : s < 5)
    (hu : 6 * d * lapMean d .a b < 1) (hlt : lapMean d .a b < lapMean d .b b)
    (hu' : 6 * d * lapMean d .b b < 1) (v : Vertex d) :
    BiasChoiceTie (IsTie (lapMean d .a b) (pairShape b s true b 1 false .opening).strategy)
      (lapMean d .a b) (openBiasB d b s b 1 .opening (lastHeadB d b))
      (pairShape b s true b 1 false .opening)
      (pairShape b (s + 1) true b 2 true (.ofWord b)) v := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd
  have hμ0 := lapMean_a_nonneg (d := d) (b := b)
  have hμ1 : lapMean d .a b < 1 / 6 := by nlinarith
  have hu0 : 0 ≤ 6 * (d : ℝ) * lapMean d .a b := mul_nonneg (by positivity) hμ0
  set μ := lapMean d .a b with hμdef
  set h := lastHeadB d b with hhdef
  have hA : (pairShape b s true b 1 false (.opening : GateShape d)).ring .a = .lap b s true := rfl
  have hA' : (pairShape b (s + 1) true b 2 true (.ofWord b : GateShape d)).ring .a =
      .lap b (s + 1) true := rfl
  have hB : (pairShape b s true b 1 false (.opening : GateShape d)).ring .b = .lap b 1 false :=
    rfl
  have hB' : (pairShape b (s + 1) true b 2 true (.ofWord b : GateShape d)).ring .b =
      .lap b (1 + 1) true := rfl
  have hX : ∀ k : ℕ, k ≤ d → -1 < lapRoot d .a b k ∧ lapRoot d .a b k < 1 := fun k hk => by
    have := lapRoot_a_bounds (b := b) hd hk
    constructor <;> linarith [this.1, this.2]
  have hH : ∀ k : ℕ, k < d → -2 < lapHead d .a b k ∧ lapHead d .a b k < 2 := fun k hk => by
    have := lapHead_a_bounds (b := b) hd hk
    constructor <;> linarith [this.1, this.2]
  have hrB : ∀ (k : ℕ) (q : Bool), -16 ≤ lastReward d .b k q := fun k q => lastReward_ge .b k q
  -- the exit values of `B`, block by block
  set Z : ℕ → ℝ := fun k => exitOffset d k - μ + lapRoot d .a b (bitPos d .b k) with hZ
  have hbit : ∀ k, k < 3 * d → bitPos d .b k < d := fun k hk => bitPos_b_lt hk
  have hlast : h = Z (Side.b.size d - 1) + 24 - μ := by
    have hb : bitPos d .b (3 * d - 1) = d - 1 := by
      simp only [bitPos]
      split_ifs <;> omega
    simp only [hZ, hhdef, lastHeadB, Side.size_b, hb]
    ring
  have hstep : ∀ k, k + 1 < Side.b.size d →
      40 ≤ Z (k + 1) - Z k + selReward d .b b (k + 1) - 6 * μ := by
    intro k hk
    simp only [Side.size_b] at hk
    have h1 := hX (bitPos d .b k) (hbit k (by omega)).le
    have h2 := hX (bitPos d .b (k + 1)) (hbit (k + 1) hk).le
    have h3 := hrB (k + 1) (b (bitPos d .b (k + 1)))
    simp only [hZ, exitOffset, selReward]
    push_cast
    linarith
  have hDge := openHead_ge (d := d) (r := .b) (b := b) (μ := μ) Z hlast
    (fun k hk => le_trans (by norm_num) (hstep k hk))
  have hDgt := openHead_gt (d := d) (r := .b) (b := b) (μ := μ) Z hlast hstep (by norm_num)
  have hlaneGate := openBiasB_laneGate_lt (s := s) (b := b) hd hu
  have hheadGate := openBiasB_headGate_lt (s := s) (b := b) hd hu
  cases v with
  | lane r k p j =>
    cases r with
    | a =>
      have hk : (k : ℕ) < d := k.isLt
      refine (biasChoiceTie_lane_of_laneBias (X := lapRoot d .a b) (H := lapHead d .a b) hA hA' j
        (fun _ => rfl) rfl lapRoot_eq hμ0 (by linarith)
        (le_trans (by norm_num) (lastReward_a_nonneg _ _))
        (le_trans (by norm_num) (selReward_a_nonneg _)) ?_).mono
        fun e he => Or.inl ⟨he.1, Or.inl he.2⟩
      rw [constAppraisal_exit_a]
      have h1 := hlaneGate k p j
      have h2 := hX k hk.le
      have h3 := hH k hk
      have hjμ : 0 ≤ (j : ℝ) * μ := mul_nonneg (Nat.cast_nonneg _) hμ0
      split_ifs <;> linarith
    | b =>
      have hk : (k : ℕ) < 3 * d := k.isLt
      have hD := hDge k hk
      have hj : (j : ℝ) ≤ 4 := by exact_mod_cast (show (j : ℕ) ≤ 4 by omega)
      have hjμ : 0 ≤ (j : ℝ) * μ := mul_nonneg (Nat.cast_nonneg _) hμ0
      refine (biasChoiceTie_lane_of_laneBias (X := openRoot d .b b μ h)
        (H := openHead d .b b μ h) hB hB' j (fun _ => rfl) rfl openRoot_eq hμ0 (by linarith)
        (hrB _ _) (hrB _ _) ?_).mono
        fun e he => Or.inl ⟨he.1, Or.inl he.2⟩
      rw [constAppraisal_exit_b]
      simp only [openBiasB, Fin.val_zero]
      rw [lapLane_bitOf]
      have hr' := hrB k (b (bitPos d .b k))
      have hXk := hX (bitPos d .b k) (hbit k hk).le
      have hrA := selReward_a_nonneg (d := d) (b := b) (bitPos d .b k)
      rw [openRoot_eq]
      simp only [hZ] at hD
      split_ifs with hp
      · rw [lapLane, laneBias, bitPos_a, ite_eq_left hp]
        unfold selReward at *
        push_cast
        linarith
      · rw [lapLane, laneBias, bitPos_a, ite_eq_right hp, ite_eq_right (by omega), lapHead]
        unfold selReward at *
        linarith
  | head r k =>
    cases r with
    | a =>
      have hsk : ((cyclicSucc k : Fin (Side.a.size d)) : ℕ) < d := (cyclicSucc k).isLt
      refine biasChoiceTie_head_of_laneBias (X := lapRoot d .a b) (H := lapHead d .a b) (s := s)
        hA' (Or.inl rfl) (fun _ => rfl) lapRoot_eq (by omega) (by linarith)
        (le_trans (by norm_num) (selReward_a_nonneg _)) ?_
      rw [constAppraisal_headExit_a]
      have h1 := hheadGate k
      have h2 := hX _ hsk.le
      linarith
    | b =>
      have hk : (k : ℕ) < 3 * d := k.isLt
      have hexit : constAppraisal d μ (openBiasB d b s b 1 .opening h) (.headExit .b k) =
          Z k + 24 - μ := by
        rw [constAppraisal_headExit_b]
        simp only [openBiasB]
        rw [lapHead_bitOf]
        simp only [hZ]
        ring
      by_cases hlt' : (k : ℕ) + 1 < 3 * d
      · have hsucc : (cyclicSucc k : ℕ) = k + 1 := by
          rw [val_cyclicSucc, ite_eq_left (by simpa using hlt')]
        refine biasChoiceTie_head_of_laneBias (X := openRoot d .b b μ h)
          (H := openHead d .b b μ h) (s := 1) hB' (Or.inl rfl) (fun _ => rfl) openRoot_eq
          (by norm_num) (by linarith) (hrB _ _) ?_
        rw [hexit, hsucc]
        have h1 := hDgt k (by simpa using hlt')
        have h2 := openHead_of_lt (d := d) (r := .b) (b := b) (μ := μ) (h := h) (s := 1)
          (k := k) (by simpa using hlt')
        rw [openLane, laneBias, ite_eq_left rfl] at h2
        push_cast at h2
        linarith
      · have hk1 : (k : ℕ) + 1 = 3 * d := by omega
        have hsucc : (cyclicSucc k : ℕ) = 0 := by
          rw [val_cyclicSucc, ite_eq_right (by simpa using hlt')]
        have hclose := openRoot_zero (d := d) (r := .b) (b := b) (μ := μ) (h := h)
          (by simp only [Side.size_b]; omega)
        simp only [Side.size_b] at hclose
        have hlastk : openHead d .b b μ h k = h := openHead_last (by simpa using hk1)
        have hD := hDge k hk
        have hD0 : Z k + 24 - μ = h := by
          rw [hlast]
          simp only [Side.size_b, show 3 * d - 1 = (k : ℕ) by omega]
        have hsel0 : constAppraisal d μ (openBiasB d b s b 1 .opening h)
            (.enter .b k (b (bitPos d .b (cyclicSucc k)))) = openRoot d .b b μ h 0 - μ := by
          rw [constAppraisal_enter]
          simp only [openBiasB]
          rw [← hμdef, openLane, laneBias, ite_eq_left rfl, hsucc]
          simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero]
          ring
        have hopp0 : constAppraisal d μ (openBiasB d b s b 1 .opening h)
            (.enter .b k (!b (bitPos d .b (cyclicSucc k)))) =
              openRoot d .b b μ h 0 - 24 + 3 * μ := by
          rw [constAppraisal_enter]
          simp only [openBiasB]
          rw [← hμdef, openLane, laneBias, ite_eq_right (by simp), ite_eq_right (by omega),
            openHead, hsucc, selReward_b_of_lt (by omega)]
          ring
        refine biasChoiceTie_head_enter (q := b (bitPos d .b (cyclicSucc k))) ?_ ?_ ?_
        · rw [Shape.move_head_of_lap hB', ite_eq_left (Or.inl rfl)]
        · rw [hsel0, hopp0]
          linarith
        · rw [hexit, hD0, hsel0, hclose]
          have : 0 < 6 * (3 * (d : ℝ)) * (lapMean d .b b - μ) := by
            have : 0 < lapMean d .b b - μ := by linarith
            positivity
          push_cast
          linarith
  | laneGate i p j =>
    have hi := i.isLt
    have hsign := gateLane_sign (s := 1) (X := openRoot d .b b μ h) (H := openHead d .b b μ h)
      i p (fun _ => openRoot_eq) (by norm_num) (openRoot_middle_sub (by omega)) hu0 hμ0
      (by linarith)
    have hσ : (pairShape b s true b 1 false (.opening : GateShape d)).move (.laneGate i p j) =
        .laneGateMove i p j false := rfl
    cases hc : (GateShape.ofWord b : GateShape d).lane i p
    · have h' : (pairShape b (s + 1) true b 2 true (.ofWord b : GateShape d)).move
          (.laneGate i p j) = .laneGateMove i p j false := by
        simp [Shape.move, pairShape, hc]
      refine biasChoiceTie_laneGate_keep h' hσ ?_
      simp only [Bool.not_false]
      rw [constAppraisal_laneGateMove_true, constAppraisal_laneGateMove_false]
      have := hsign.2 hc
      simp only [openBiasB, openLane, val_firstBlock, val_middleBlock, Fin.val_zero]
      refine lt_or_eq_and_of_le_of_pos hμ0 (by linarith) (fun hpos => ?_) (fun h0 =>
        Or.inl ⟨h0, Or.inr ⟨i, p, j, rfl, hσ⟩⟩)
      have := gateLane_sign_lt (s := 1) (X := openRoot d .b b μ h) (H := openHead d .b b μ h)
        i p (fun _ => openRoot_eq) (by norm_num) (openRoot_middle_sub (by omega)) hu0 hpos
        (by linarith) hc
      linarith
    · have h' : (pairShape b (s + 1) true b 2 true (.ofWord b : GateShape d)).move
          (.laneGate i p j) = .laneGateMove i p j true := by
        simp [Shape.move, pairShape, hc]
      refine biasChoiceTie_laneGate h' ?_
      simp only [Bool.not_true]
      rw [constAppraisal_laneGateMove_true, constAppraisal_laneGateMove_false]
      have := hsign.1 hc
      simp only [openBiasB, openLane, val_firstBlock, val_middleBlock, Fin.val_zero]
      linarith
  | headGate i =>
    have hi := i.isLt
    have hsign := gateHead_sign (X := openRoot d .b b μ h) i (openRoot_middle_sub (by omega))
      hu0 (by linarith)
    have hmid : openHead d .b b μ h (cyclicPred (middleBlock i)) =
        openRoot d .b b μ h (d + i) - μ := by
      rw [val_cyclicPred_middleBlock]
      exact openHead_pred (by omega) (by simp only [Side.size_b]; omega)
    by_cases hi0 : (i : ℕ) = 0
    · have hfirst : openHead d .b b μ h (cyclicPred (firstBlock i)) = h := by
        rw [val_cyclicPred_firstBlock, ite_eq_left hi0]
        exact openHead_last (by simp only [Side.size_b]; omega)
      have hc : (GateShape.ofWord b : GateShape d).head i = true := by
        simp [GateShape.ofWord, hi0, zerosBelow]
      have h' : (pairShape b (s + 1) true b 2 true (.ofWord b : GateShape d)).move
          (.headGate i) = .headGateMove i true := by
        simp [Shape.move, pairShape, hc]
      have hdiff := openRoot_middle_sub (d := d) (b := b) (μ := μ) (h := h)
        (show (i : ℕ) ≤ d by omega)
      have hclose := openRoot_zero (d := d) (r := .b) (b := b) (μ := μ) (h := h)
        (by simp only [Side.size_b]; omega)
      simp only [Side.size_b] at hclose
      rw [hi0] at hdiff
      simp only [zerosBelow, range_zero, filter_empty, card_empty, CharP.cast_eq_zero,
        mul_zero, add_zero] at hdiff
      refine biasChoiceTie_headGate h' ?_
      simp only [Bool.not_true]
      rw [constAppraisal_headGateMove_true, constAppraisal_headGateMove_false]
      simp only [openBiasB]
      rw [hmid, hfirst, hi0, add_zero]
      push_cast at hclose ⊢
      linarith
    · have hfirst : openHead d .b b μ h (cyclicPred (firstBlock i)) =
          openRoot d .b b μ h i - μ := by
        rw [val_cyclicPred_firstBlock, ite_eq_right hi0]
        exact openHead_pred (by omega) (by simp only [Side.size_b]; omega)
      cases hc : (GateShape.ofWord b : GateShape d).head i
      · have h' : (pairShape b (s + 1) true b 2 true (.ofWord b : GateShape d)).move
            (.headGate i) = .headGateMove i false := by
          simp [Shape.move, pairShape, hc]
        refine biasChoiceTie_headGate h' ?_
        simp only [Bool.not_false]
        rw [constAppraisal_headGateMove_true, constAppraisal_headGateMove_false]
        simp only [openBiasB]
        rw [hmid, hfirst]
        linarith [hsign.2 hc]
      · have h' : (pairShape b (s + 1) true b 2 true (.ofWord b : GateShape d)).move
            (.headGate i) = .headGateMove i true := by
          simp [Shape.move, pairShape, hc]
        refine biasChoiceTie_headGate h' ?_
        simp only [Bool.not_true]
        rw [constAppraisal_headGateMove_true, constAppraisal_headGateMove_false]
        simp only [openBiasB]
        rw [hmid, hfirst]
        linarith [hsign.1 hc]

/-- **The second step while ring `B` is built, for any opposite suffix length `s < 5`**: the
bias step condition from `pairShape b s true b 1 false GateShape.opening` to
`pairShape b (s + 1) true b 2 true (GateShape.ofWord b)` holds at every vertex, when the mean of
the lap of `b` on `B` exceeds that on `A`. -/
theorem biasChoice_close_toB_of_lt_five (hd : d ≠ 0) (hs : s < 5)
    (hu : 6 * d * lapMean d .a b < 1) (hlt : lapMean d .a b < lapMean d .b b)
    (hu' : 6 * d * lapMean d .b b < 1) (v : Vertex d) :
    BiasChoice (lapMean d .a b) (openBiasB d b s b 1 .opening (lastHeadB d b))
      (pairShape b s true b 1 false .opening)
      (pairShape b (s + 1) true b 2 true (.ofWord b)) v :=
  (biasChoiceTie_close_toB_of_lt_five hd hs hu hlt hu' v).biasChoice

/-- **The second step while ring `B` is built**: the bias step condition from
`pairShape b s true b 1 false GateShape.opening` to
`pairShape b (s + 1) true b 2 true (GateShape.ofWord b)` holds at every vertex, when the mean of
the lap of `b` on `B` exceeds that on `A`. -/
theorem biasChoice_close_toB (hd : d ≠ 0) (hs : s ≤ 3) (hu : 6 * d * lapMean d .a b < 1)
    (hlt : lapMean d .a b < lapMean d .b b) (hu' : 6 * d * lapMean d .b b < 1) (v : Vertex d) :
    BiasChoice (lapMean d .a b) (openBiasB d b s b 1 .opening (lastHeadB d b))
      (pairShape b s true b 1 false .opening)
      (pairShape b (s + 1) true b 2 true (.ofWord b)) v :=
  biasChoice_close_toB_of_lt_five hd (by omega) hu hlt hu' v

/-- While ring `B` is built, the second step changes the last head of `B`. -/
theorem exists_move_ne_close_toB (hd : d ≠ 0) :
    ∃ v, (pairShape b (s + 1) true b 2 true (.ofWord b : GateShape d)).move v ≠
      (pairShape b s true b 1 false (.opening : GateShape d)).move v := by
  refine ⟨.head .b ⟨3 * d - 1, by simp only [Side.size_b]; omega⟩, ?_⟩
  rw [Shape.move_head_of_lap rfl, Shape.move_head_of_lap rfl, ite_eq_left (Or.inl rfl),
    ite_eq_right (by simp only [Bool.false_eq_true, false_or, Side.size_b, not_lt]; omega)]
  simp

end ToB

/-! ### Closing the lap of ring `A` -/

section ToA

variable {b b' : ℕ → Bool}

/-- The last head of `A`, while it builds the open lap, has bias at most `-141d - 29`. -/
theorem lastHeadA_le (hd : d ≠ 0) (hμ : 0 ≤ lapMean d .b b) (hu : 6 * d * lapMean d .b b < 1) :
    lastHeadA d b ≤ -(141 * (d : ℝ)) - 29 := by
  have h1 := (lapRoot_b_bounds hμ hu (k := d - 1) (by omega)).2
  have h2 := (lapRoot_b_bounds hμ hu (k := 2 * d - 1) (by omega)).2
  have hdd : ((d - 1 : ℕ) : ℝ) = d - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  unfold lastHeadA exitOffset
  rw [hdd]
  split_ifs <;> linarith

/-- The last head of `A`, while it builds the open lap, has the bias of its exit,
`K_(d-1) - 2μ + buildTop (d - 1) + 24 - μ`. -/
theorem lastHeadA_eq_buildTop :
    lastHeadA d b = exitOffset d (d - 1) - 2 * lapMean d .b b + buildTop d b (d - 1) + 24 -
      lapMean d .b b := by
  unfold lastHeadA buildTop
  rw [show d + (d - 1) = 2 * d - 1 by omega]
  split_ifs <;> ring

/-- **Ring `A` while its open lap grows, with its ties.**  Under the hypotheses of
`Maths.HowardGated.biasChoice_growA_ring` the bias step condition holds at every vertex of `A` with
ties only at the mean `0`, which are reset ties. -/
theorem biasChoiceTie_growA_ring (hd : d ≠ 0) {sA sB : ℕ} (hsA : sA < 5) {c : Bool} {σ' : Shape d}
    (hσ' : σ'.ring .a = .lap b' (sA + 1) c)
    (hb' : ∀ i, b' i = if zerosBelow b i = 0 then !b i else b i)
    (hopp : ∀ i : Fin (Side.a.size d), buildRoot d b sB i (!b' i) < buildTop d b i - 7)
    (hμ0 : 0 ≤ lapMean d .b b) (hu : 6 * d * lapMean d .b b < 1)
    (hc : c = true ∧ lapMean d .b b < lapMean d .a b' ∨
      c = false ∧ lapMean d .a b' < lapMean d .b b) :
    (∀ k p j, BiasChoiceTie (fun e => lapMean d .b b = 0 ∧
        ResetTie (pairShape b' sA false b sB true (.ofWord b)).strategy e)
      (lapMean d .b b) (openBiasA d b' sA b sB (.ofWord b) (lastHeadA d b))
      (pairShape b' sA false b sB true (.ofWord b)) σ' (.lane .a k p j)) ∧
    ∀ k, BiasChoiceTie (fun e => lapMean d .b b = 0 ∧
        ResetTie (pairShape b' sA false b sB true (.ofWord b)).strategy e)
      (lapMean d .b b) (openBiasA d b' sA b sB (.ofWord b) (lastHeadA d b))
      (pairShape b' sA false b sB true (.ofWord b)) σ' (.head .a k) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd
  have hμ1 : lapMean d .b b < 1 / 6 := by nlinarith
  have hA : (pairShape b' sA false b sB true (.ofWord b : GateShape d)).ring .a =
      .lap b' sA false := rfl
  set Z : ℕ → ℝ := fun i => exitOffset d i - 2 * lapMean d .b b + buildTop d b i with hZ
  have hlast : lastHeadA d b = Z (Side.a.size d - 1) + 24 - lapMean d .b b := by
    rw [lastHeadA_eq_buildTop]
    simp only [hZ, Side.size_a]
  have hstep : ∀ k, k + 1 < Side.a.size d →
      60 ≤ Z (k + 1) - Z k + selReward d .a b' (k + 1) - 6 * lapMean d .b b := by
    intro k hk
    simp only [Side.size_a] at hk
    have h1 := buildTop_mono (b := b) hμ0 (by linarith) (show k ≤ k + 1 by omega) hk
    have h2 := selReward_a_nonneg (d := d) (b := b') (k + 1)
    simp only [hZ, exitOffset]
    push_cast
    linarith
  have hDge := openHead_ge (d := d) (r := .a) (b := b') (μ := lapMean d .b b) Z hlast
    (fun k hk => le_trans (by norm_num) (hstep k hk))
  have hDgt := openHead_gt (d := d) (r := .a) (b := b') (μ := lapMean d .b b) Z hlast hstep
    (by norm_num)
  have hexitA : ∀ k : Fin (Side.a.size d), constAppraisal d (lapMean d .b b)
      (openBiasA d b' sA b sB (.ofWord b) (lastHeadA d b)) (.headExit .a k) =
        Z k + 24 - lapMean d .b b := fun k => by
    rw [constAppraisal_headExit_a]
    simp only [openBiasA]
    rw [gateHeadBias_ofWord]
    simp only [hZ]
    ring
  refine ⟨fun k p j => ?_, fun k => ?_⟩
  · have hk : (k : ℕ) < d := k.isLt
    have hD := hDge k hk
    have hj : (j : ℝ) ≤ 4 := by exact_mod_cast (show (j : ℕ) ≤ 4 by omega)
    have hjμ : 0 ≤ (j : ℝ) * lapMean d .b b := mul_nonneg (Nat.cast_nonneg _) hμ0
    have hrk := selReward_a_nonneg (d := d) (b := b') k
    refine biasChoiceTie_lane_of_laneBias
      (X := openRoot d .a b' (lapMean d .b b) (lastHeadA d b))
      (H := openHead d .a b' (lapMean d .b b) (lastHeadA d b)) hA hσ' j (fun _ => rfl) rfl
      openRoot_eq hμ0 (by linarith) (le_trans (by norm_num) (lastReward_a_nonneg _ _))
      (le_trans (by norm_num) (selReward_a_nonneg _)) ?_
    rw [constAppraisal_exit_a]
    simp only [openBiasA]
    rw [gateLaneBias_ofWord, openRoot_eq]
    simp only [hZ] at hD
    split_ifs with hp
    · rw [hp, bitPos_a, buildRoot_carry (s := sB) k (hb' k)]
      linarith
    · have hp' : p = !b' k := by
        simp only [bitPos_a] at hp
        revert hp
        cases b' k <;> cases p <;> simp
      have := hopp k
      rw [← hp'] at this
      linarith
  · have hk : (k : ℕ) < d := k.isLt
    by_cases hlt' : (k : ℕ) + 1 < d
    · have hsucc : (cyclicSucc k : ℕ) = k + 1 := by
        rw [val_cyclicSucc, ite_eq_left (by simpa using hlt')]
      refine biasChoiceTie_head_of_laneBias
        (X := openRoot d .a b' (lapMean d .b b) (lastHeadA d b))
        (H := openHead d .a b' (lapMean d .b b) (lastHeadA d b)) (s := sA) hσ'
        (Or.inr (by simpa using hlt')) (fun _ => rfl) openRoot_eq hsA (by linarith)
        (le_trans (by norm_num) (selReward_a_nonneg _)) ?_
      rw [hexitA, hsucc]
      have h1 := hDgt k (by simpa using hlt')
      have h2 := openHead_of_lt (d := d) (r := .a) (b := b') (μ := lapMean d .b b)
        (h := lastHeadA d b) (s := sA) (k := k) (by simpa using hlt')
      rw [openLane, laneBias, ite_eq_left rfl] at h2
      push_cast at h2
      linarith
    · have hsucc : (cyclicSucc k : ℕ) = 0 := by
        rw [val_cyclicSucc, ite_eq_right (by simpa using hlt')]
      have hclose := openRoot_zero (d := d) (r := .a) (b := b') (μ := lapMean d .b b)
        (h := lastHeadA d b) (by simp only [Side.size_a]; omega)
      simp only [Side.size_a] at hclose
      have hD0 : Z k + 24 - lapMean d .b b = lastHeadA d b := by
        rw [hlast]
        simp only [Side.size_a, show d - 1 = (k : ℕ) by omega]
      have hsel0 : constAppraisal d (lapMean d .b b)
          (openBiasA d b' sA b sB (.ofWord b) (lastHeadA d b))
          (.enter .a k (b' (bitPos d .a (cyclicSucc k)))) =
            openRoot d .a b' (lapMean d .b b) (lastHeadA d b) 0 - lapMean d .b b := by
        rw [constAppraisal_enter]
        simp only [openBiasA]
        rw [openLane, laneBias, ite_eq_left rfl, hsucc]
        simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero]
        ring
      have hopp0 : constAppraisal d (lapMean d .b b)
          (openBiasA d b' sA b sB (.ofWord b) (lastHeadA d b))
          (.enter .a k (!b' (bitPos d .a (cyclicSucc k)))) =
            openRoot d .a b' (lapMean d .b b) (lastHeadA d b) 0 - selReward d .a b' 0 - 24 +
              3 * lapMean d .b b := by
        rw [constAppraisal_enter]
        simp only [openBiasA]
        rw [openLane, laneBias, ite_eq_right (by simp), ite_eq_right (by omega), openHead,
          hsucc]
        ring
      have hr0 := selReward_a_nonneg (d := d) (b := b') 0
      have h6d : (0 : ℝ) < 6 * d := by positivity
      rcases hc with ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩
      · -- the last head closes the lap
        have hpos : 0 < 6 * (d : ℝ) * (lapMean d .a b' - lapMean d .b b) :=
          mul_pos h6d (by linarith)
        refine biasChoiceTie_head_enter (q := b' (bitPos d .a (cyclicSucc k))) ?_ ?_ ?_
        · rw [Shape.move_head_of_lap hσ', ite_eq_left (Or.inl rfl)]
        · rw [hsel0, hopp0]
          linarith
        · rw [hexitA, hD0, hsel0, hclose]
          linarith
      · -- the last head keeps its exit
        have hneg : 6 * (d : ℝ) * (lapMean d .a b' - lapMean d .b b) < 0 :=
          mul_neg_of_pos_of_neg h6d (by linarith)
        have hall : ∀ q, constAppraisal d (lapMean d .b b)
            (openBiasA d b' sA b sB (.ofWord b) (lastHeadA d b)) (.enter .a k q) <
              constAppraisal d (lapMean d .b b)
                (openBiasA d b' sA b sB (.ofWord b) (lastHeadA d b)) (.headExit .a k) := by
          intro q
          rw [hexitA, hD0]
          by_cases hq : q = b' (bitPos d .a (cyclicSucc k))
          · rw [hq, hsel0, hclose]
            linarith
          · have hq' : q = !b' (bitPos d .a (cyclicSucc k)) := by
              revert hq
              cases q <;> cases b' (bitPos d .a (cyclicSucc k)) <;> simp
            rw [hq', hopp0, hclose]
            linarith
        refine biasChoiceTie_head_exit ?_ (hall false) (hall true)
        rw [Shape.move_head_of_lap hσ',
          ite_eq_right (by simp only [Bool.false_eq_true, false_or, Side.size_a, not_lt]; omega)]

/-- **Ring `A` while its open lap grows.**  Let `b'` be `b` with the carry rule applied, let the
opposite roots of `A` lie more than `7` below the preferred ones, and let the mean `μ_A` of the lap
of `b'` on `A` differ from the mean `μ_B` of the lap of `b` on `B`, with `c = true` if
`μ_B < μ_A` and `c = false` if `μ_A < μ_B`.  Then the bias step condition from
`pairShape b' sA false b sB true (GateShape.ofWord b)` towards any shape holding on `A` the lap of
`b'` with opposite suffix length `sA + 1`, closed if `c = true` and open if `c = false`, holds at
every vertex of `A`: the lanes grow, the heads but the last keep the selected roots, and the last
head closes the lap if `c = true` and keeps its exit if `c = false`. -/
theorem biasChoice_growA_ring (hd : d ≠ 0) {sA sB : ℕ} (hsA : sA < 5) {c : Bool} {σ' : Shape d}
    (hσ' : σ'.ring .a = .lap b' (sA + 1) c)
    (hb' : ∀ i, b' i = if zerosBelow b i = 0 then !b i else b i)
    (hopp : ∀ i : Fin (Side.a.size d), buildRoot d b sB i (!b' i) < buildTop d b i - 7)
    (hμ0 : 0 ≤ lapMean d .b b) (hu : 6 * d * lapMean d .b b < 1)
    (hc : c = true ∧ lapMean d .b b < lapMean d .a b' ∨
      c = false ∧ lapMean d .a b' < lapMean d .b b) :
    (∀ k p j, BiasChoice (lapMean d .b b) (openBiasA d b' sA b sB (.ofWord b) (lastHeadA d b))
      (pairShape b' sA false b sB true (.ofWord b)) σ' (.lane .a k p j)) ∧
    ∀ k, BiasChoice (lapMean d .b b) (openBiasA d b' sA b sB (.ofWord b) (lastHeadA d b))
      (pairShape b' sA false b sB true (.ofWord b)) σ' (.head .a k) :=
  have h := biasChoiceTie_growA_ring hd hsA hσ' hb' hopp hμ0 hu hc
  ⟨fun k p j => (h.1 k p j).biasChoice, fun k => (h.2 k).biasChoice⟩

/-- **A step while ring `A` is built, with its ties**: under the hypotheses of
`Maths.HowardGated.biasChoice_growA` the bias step condition holds with ties only at the mean `0`,
reset ties and gate ties. -/
theorem biasChoiceTie_growA (hd : d ≠ 0) {sA sB : ℕ} (hsA : sA < 5) (hsB : sB < 5) {c : Bool}
    (hb' : ∀ i, b' i = if zerosBelow b i = 0 then !b i else b i)
    (hμ0 : 0 ≤ lapMean d .b b) (hu : 6 * d * lapMean d .b b < 1)
    (hc : c = true ∧ lapMean d .b b < lapMean d .a b' ∨
      c = false ∧ lapMean d .a b' < lapMean d .b b) (v : Vertex d) :
    BiasChoiceTie (IsTie (lapMean d .b b) (pairShape b' sA false b sB true (.ofWord b)).strategy)
      (lapMean d .b b) (openBiasA d b' sA b sB (.ofWord b) (lastHeadA d b))
      (pairShape b' sA false b sB true (.ofWord b))
      (pairShape b' (sA + 1) c b (sB + 1) true (.ofWord b)) v := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd
  have hμ1 : lapMean d .b b < 1 / 6 := by nlinarith
  have hu0 : 0 ≤ 6 * (d : ℝ) * lapMean d .b b := mul_nonneg (by positivity) hμ0
  have hB : (pairShape b' sA false b sB true (.ofWord b : GateShape d)).ring .b =
      .lap b sB true := rfl
  have hB' : (pairShape b' (sA + 1) c b (sB + 1) true (.ofWord b : GateShape d)).ring .b =
      .lap b (sB + 1) true := rfl
  have hX : ∀ k : ℕ, k ≤ 3 * d →
      -(51 * (d : ℝ)) ≤ lapRoot d .b b k ∧ lapRoot d .b b k ≤ 51 * d + 3 :=
    fun k hk => lapRoot_b_bounds hμ0 hu hk
  have hH : ∀ k : ℕ, k < 3 * d →
      -(51 * (d : ℝ)) - 17 ≤ lapHead d .b b k ∧ lapHead d .b b k ≤ 51 * d + 20 :=
    fun k hk => lapHead_b_bounds hμ0 hu hk
  have hrB : ∀ (k : ℕ) (q : Bool), -16 ≤ lastReward d .b k q := fun k q => lastReward_ge .b k q
  have hh := lastHeadA_le (b := b) hd hμ0 hu
  have hXA : ∀ m : ℕ, openRoot d .a b' (lapMean d .b b) (lastHeadA d b) m ≤
      lastHeadA d b + 1 + 17 * d := fun m => by
    have := openRoot_le (d := d) (r := .a) (b := b') (h := lastHeadA d b) hμ0 m
    simp only [Side.size_a] at this
    linarith
  have hHA : ∀ m : ℕ, openHead d .a b' (lapMean d .b b) (lastHeadA d b) m ≤
      lastHeadA d b + 22 + 17 * d := fun m => by
    have := openHead_le (d := d) (r := .a) (b := b') (h := lastHeadA d b) (k := m)
      (show lapMean d .b b ≤ 1 by linarith)
    linarith [hXA m]
  have hlaneA : ∀ (m : ℕ) (q : Bool),
      openLane d .a b' sA (lapMean d .b b) (lastHeadA d b) m q 0 ≤ lastHeadA d b + 1 + 17 * d :=
    fun m q => (openLane_zero_le hsA (by linarith)).trans (hXA m)
  obtain ⟨hal, hah⟩ := biasChoiceTie_growA_ring (b := b) (b' := b') (sB := sB) hd hsA
    (σ' := pairShape b' (sA + 1) c b (sB + 1) true (.ofWord b)) rfl hb'
    (fun i => buildRoot_lt (s := sB) i hμ0 hu hsB (hb' i)) hμ0 hu hc
  cases v with
  | lane r k p j =>
    cases r with
    | a => exact (hal k p j).mono fun e he => Or.inl ⟨he.1, Or.inl he.2⟩
    | b =>
      have hk : (k : ℕ) < 3 * d := k.isLt
      refine (biasChoiceTie_lane_of_laneBias (X := lapRoot d .b b) (H := lapHead d .b b) hB hB' j
        (fun _ => rfl) rfl lapRoot_eq hμ0 (by linarith) (hrB _ _) (hrB _ _) ?_).mono
        fun e he => Or.inl ⟨he.1, Or.inl he.2⟩
      rw [constAppraisal_exit_b]
      simp only [openBiasA, Fin.val_zero]
      have h1 := hlaneA ((bitOf k : Fin (Side.a.size d)) : ℕ) p
      have h2 := hX k hk.le
      have h3 := hH k hk
      have hk' : (k : ℝ) + 1 ≤ 3 * d := by exact_mod_cast hk
      have hj : (j : ℝ) ≤ 4 := by exact_mod_cast (show (j : ℕ) ≤ 4 by omega)
      have hjμ : 0 ≤ (j : ℝ) * lapMean d .b b := mul_nonneg (Nat.cast_nonneg _) hμ0
      simp only [exitOffset]
      split_ifs <;> linarith
  | head r k =>
    cases r with
    | a => exact (hah k).mono fun e he => Or.inl ⟨he.1, Or.inl he.2⟩
    | b =>
      have hk : (k : ℕ) < 3 * d := k.isLt
      have hsk : ((cyclicSucc k : Fin (Side.b.size d)) : ℕ) < 3 * d := (cyclicSucc k).isLt
      refine biasChoiceTie_head_of_laneBias (X := lapRoot d .b b) (H := lapHead d .b b) (s := sB)
        hB' (Or.inl rfl) (fun _ => rfl) lapRoot_eq hsB (by linarith) (hrB _ _) ?_
      rw [constAppraisal_headExit_b]
      simp only [openBiasA]
      have h1 := hHA ((cyclicPred (bitOf k) : Fin (Side.a.size d)) : ℕ)
      have h2 := hX _ hsk.le
      have hk' : (k : ℝ) + 1 ≤ 3 * d := by exact_mod_cast hk
      simp only [exitOffset]
      linarith
  | laneGate i p j =>
    have hi := i.isLt
    have hsign := gateLane_sign (s := sB) (X := lapRoot d .b b) (H := lapHead d .b b) i p
      (fun _ => lapRoot_eq) hsB (lapRoot_middle_sub (by omega)) hu0 hμ0 (by linarith)
    refine biasChoiceTie_laneGate_keep (c := (GateShape.ofWord b : GateShape d).lane i p) rfl rfl
      ?_
    cases hc : (GateShape.ofWord b : GateShape d).lane i p
    · simp only [Bool.not_false]
      rw [constAppraisal_laneGateMove_true, constAppraisal_laneGateMove_false]
      have := hsign.2 hc
      simp only [openBiasA, lapLane, val_firstBlock, val_middleBlock, Fin.val_zero]
      refine lt_or_eq_and_of_le_of_pos hμ0 (by linarith) (fun hpos => ?_) (fun h0 =>
        Or.inl ⟨h0, Or.inr ⟨i, p, j, rfl, by simp [Shape.move, pairShape, hc]⟩⟩)
      have := gateLane_sign_lt (s := sB) (X := lapRoot d .b b) (H := lapHead d .b b) i p
        (fun _ => lapRoot_eq) hsB (lapRoot_middle_sub (by omega)) hu0 hpos (by linarith) hc
      linarith
    · simp only [Bool.not_true]
      rw [constAppraisal_laneGateMove_true, constAppraisal_laneGateMove_false]
      have := hsign.1 hc
      simp only [openBiasA, lapLane, val_firstBlock, val_middleBlock, Fin.val_zero]
      exact Or.inl (by linarith)
  | headGate i =>
    have hi := i.isLt
    have hsign := gateHead_sign (X := lapRoot d .b b) i (lapRoot_middle_sub (by omega)) hu0
      (by linarith)
    have e1 := lapHead_cyclicPred (d := d) (r := .b) (b := b) rfl (firstBlock i)
    have e2 := lapHead_cyclicPred (d := d) (r := .b) (b := b) rfl (middleBlock i)
    simp only [val_firstBlock, val_middleBlock] at e1 e2
    refine biasChoiceTie_headGate (c := (GateShape.ofWord b : GateShape d).head i) rfl ?_
    cases hc : (GateShape.ofWord b : GateShape d).head i
    · simp only [Bool.not_false]
      rw [constAppraisal_headGateMove_true, constAppraisal_headGateMove_false]
      simp only [openBiasA]
      rw [e1, e2]
      linarith [hsign.2 hc]
    · simp only [Bool.not_true]
      rw [constAppraisal_headGateMove_true, constAppraisal_headGateMove_false]
      simp only [openBiasA]
      rw [e1, e2]
      linarith [hsign.1 hc]

/-- **A step while ring `A` is built**: when `b'` is `b` with the carry rule applied, the mean
`μ_A` of the lap of `b'` on `A` differs from the mean `μ_B` of the lap of `b` on `B`, and
`c = true` if `μ_B < μ_A` and `c = false` if `μ_A < μ_B`, the bias step condition from
`pairShape b' sA false b sB true (GateShape.ofWord b)` to
`pairShape b' (sA + 1) c b (sB + 1) true (GateShape.ofWord b)` holds at every vertex. -/
theorem biasChoice_growA (hd : d ≠ 0) {sA sB : ℕ} (hsA : sA < 5) (hsB : sB < 5) {c : Bool}
    (hb' : ∀ i, b' i = if zerosBelow b i = 0 then !b i else b i)
    (hμ0 : 0 ≤ lapMean d .b b) (hu : 6 * d * lapMean d .b b < 1)
    (hc : c = true ∧ lapMean d .b b < lapMean d .a b' ∨
      c = false ∧ lapMean d .a b' < lapMean d .b b) (v : Vertex d) :
    BiasChoice (lapMean d .b b) (openBiasA d b' sA b sB (.ofWord b) (lastHeadA d b))
      (pairShape b' sA false b sB true (.ofWord b))
      (pairShape b' (sA + 1) c b (sB + 1) true (.ofWord b)) v :=
  (biasChoiceTie_growA hd hsA hsB hb' hμ0 hu hc v).biasChoice

/-- **The second step while ring `A` is built**: when `b'` is `b` with the carry rule applied and
the mean of the lap of `b'` on `A` exceeds that of `b` on `B`, the bias step condition from
`pairShape b' 1 false b 3 true (GateShape.ofWord b)` to
`pairShape b' 2 true b 4 true (GateShape.ofWord b)` holds at every vertex. -/
theorem biasChoice_close_toA (hd : d ≠ 0)
    (hb' : ∀ i, b' i = if zerosBelow b i = 0 then !b i else b i)
    (hμ0 : 0 ≤ lapMean d .b b) (hu : 6 * d * lapMean d .b b < 1)
    (hlt : lapMean d .b b < lapMean d .a b') (v : Vertex d) :
    BiasChoice (lapMean d .b b) (openBiasA d b' 1 b 3 (.ofWord b) (lastHeadA d b))
      (pairShape b' 1 false b 3 true (.ofWord b))
      (pairShape b' 2 true b 4 true (.ofWord b)) v :=
  biasChoice_growA hd (by norm_num) (by norm_num) hb' hμ0 hu (.inl ⟨rfl, hlt⟩) v

/-- While ring `A` is built, the second step changes the last head of `A`. -/
theorem exists_move_ne_close_toA (hd : d ≠ 0) :
    ∃ v, (pairShape b' 2 true b 4 true (.ofWord b : GateShape d)).move v ≠
      (pairShape b' 1 false b 3 true (.ofWord b : GateShape d)).move v := by
  refine ⟨.head .a ⟨d - 1, by simp only [Side.size_a]; omega⟩, ?_⟩
  rw [Shape.move_head_of_lap rfl, Shape.move_head_of_lap rfl, ite_eq_left (Or.inl rfl),
    ite_eq_right (by simp only [Bool.false_eq_true, false_or, Side.size_a, not_lt]; omega)]
  simp

end ToA

/-! ### The second step of a passage -/

/-- **The second step of every passage is forced**: after `3n + 1` steps, `n < 2^(d+1) - 1`, the
step is a bias step that closes the lap of the next word, and every step leads to the strategy
after `3n + 2` steps. -/
theorem isStep_runStrategy_three_mul_add_one (hd : d ≠ 0) {n : ℕ} (hn : n < passages d) :
    IsStep (weight d) (runStrategy d (3 * n + 1)) (fun _ => baseMean d n) (passBias d n)
        (runStrategy d (3 * n + 2)) ∧
      ∀ choice', IsStep (weight d) (runStrategy d (3 * n + 1)) (fun _ => baseMean d n)
        (passBias d n) choice' → choice' = runStrategy d (3 * n + 2) := by
  have hpos : (0 : ℝ) < 6 * d := by
    have : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
    positivity
  have hu_of : ∀ m, m ≤ passages d → 6 * d * baseMean d m < 1 := fun m hm => by
    have := baseMean_lt hd hm
    rw [lt_div_iff₀ hpos] at this
    linarith
  have hμ_of : ∀ m, m ≤ passages d → 0 ≤ baseMean d m := fun m hm => by
    rw [baseMean_eq hd hm]
    positivity
  have hlt := baseMean_lt_succ hd hn
  have hu := hu_of n hn.le
  have hu' := hu_of (n + 1) hn
  have hμ0 := hμ_of n hn.le
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · obtain ⟨h1, h2⟩ := lapMean_of_even (d := d) he
    have hs : baseSuffix n + 1 ≤ 3 := by
      unfold baseSuffix
      split_ifs <;> omega
    rw [runStrategy_three_mul_add_one_of_even hn he, runStrategy_three_mul_add_two_of_even hn he,
      passBias, ite_eq_left he, ← h1, show baseSuffix n + 2 = baseSuffix n + 1 + 1 by ring]
    rw [← h1] at hu
    rw [← h2] at hu'
    rw [← h1, ← h2] at hlt
    exact isStep_and_forced_of_forall_biasChoice
      (isMeanBias_openBiasB _ _ _ _ _ _ (lastHeadB_eq _)) (biasChoice_close_toB hd hs hu hlt hu')
      (exists_move_ne_close_toB hd)
  · obtain ⟨h1, h2⟩ := lapMean_of_odd (d := d) ho
    rw [runStrategy_three_mul_add_one_of_odd hn ho, runStrategy_three_mul_add_two_of_odd hn ho,
      passBias, ite_eq_right (by omega), ← h1]
    rw [← h1] at hu hμ0
    rw [← h1, ← h2] at hlt
    exact isStep_and_forced_of_forall_biasChoice
      (isMeanBias_openBiasA _ _ _ _ _ _ (lastHeadA_eq _))
      (biasChoice_close_toA hd (word_succ_of_odd ho) hμ0 hu hlt) (exists_move_ne_close_toA hd)

end Maths.HowardGated
