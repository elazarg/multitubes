/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.StrategyIteration.HowardGatedRings
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Bound

/-!
# The gated two-ring instance: the first step of a passage

After `3n` steps of the run on the gated two-ring instance (`Maths.HowardGated.runStrategy`),
`n < 2^(d+1) - 1`, the strategy holds the closed lap of `word n` on the active ring and every
other lane vertex and head exits.  This file proves that the next step is forced: it is the bias
step to the strategy after `3n + 1` steps, which opens the lap of the next word on the other ring
(`Maths.HowardGated.isStep_runStrategy_three_mul`).

**The active ring** gains one vertex on every opposite suffix and keeps everything else
(`Maths.HowardGated.biasChoice_lane_of_laneBias`, `Maths.HowardGated.biasChoice_head_of_laneBias`):
its biases lie within a few units of `0` on ring `A` and within `51d + 45` of `0` on ring `B`,
while each exit crosses into the other ring and back with weight at most `-64d` per crossing
(`Maths.HowardGated.lapBiasA_laneGate_lt`, `Maths.HowardGated.lapBiasA_headGate_lt`,
`Maths.HowardGated.gateLaneBias_le`, `Maths.HowardGated.gateHeadBias_le`).

**Building `B`** (`n` even, `Maths.HowardGated.biasChoice_open_toB`).  Root `p` of `B_k`,
`i = k mod d`, has bias `Z_k^p = K_k - μ + x(root p of A_i)`, so the preferred root, of bit
`b_i`, is ahead by `24 + r_i - 4μ > 7`, its head has bias `Z_k + 24 - μ`, and
`Z_(k+1) - Z_k = 64 + X_(i+1) - X_i > 24` while the wrap falls back by `64 (3d - 1)` up to two
units.  The private gates of `A` move to
`Maths.HowardGated.GateShape.opening`: their first moves win by `64d - 8` up to `25`, except at the
head of `A_0`, whose second move wins by `128d + 8` up to `4`.

**Building `A`** (`n` odd, `Maths.HowardGated.biasChoice_open_toA`).  The lane vertices of `A_i`
exit through private gates that pick their better moves (`Maths.HowardGated.gateLane_sign`), so
their roots have the values `Maths.HowardGated.buildRoot`, the preferred one being that of bit `i`
of the next word (`Maths.HowardGated.buildRoot_carry`, `Maths.HowardGated.buildRoot_lt`), and the
largest root values grow from block to block (`Maths.HowardGated.buildTop_mono`).  The private
gates keep their moves.

Both arguments use the opposite lanes of the active ring only through their roots, which reset
for every opposite suffix length `s < 5`, so they hold for every such `s`
(`Maths.HowardGated.biasChoice_open_toB_of_lt_five`,
`Maths.HowardGated.biasChoice_open_toA_of_lt_five`); the run uses `s = 0` and `s = 2`.

## Main results

* `Maths.HowardGated.biasChoice_open_toB`, `Maths.HowardGated.biasChoice_open_toA`: the bias step
  condition at every vertex.
* `Maths.HowardGated.biasChoice_open_toB_of_lt_five`,
  `Maths.HowardGated.biasChoice_open_toA_of_lt_five`: the same for every opposite suffix length
  `s < 5` of the active ring.
* `Maths.HowardGated.biasChoiceTie_open_toB_of_lt_five`,
  `Maths.HowardGated.biasChoiceTie_open_toA_of_lt_five`: the same with their ties, which occur only
  at the mean `0`.
* `Maths.HowardGated.isStep_runStrategy_three_mul`: **the first step of every passage is forced**.

## Tags

Howard's algorithm, policy iteration, forced run, bias step, binary counter
-/

@[expose] public section

noncomputable section

namespace Maths.HowardGated

open Finset Function EdgeGraph EdgeGraph.PositionalStrategy HowardIteration

variable {d : ℕ}

/-! ### Bounds on the biases of a closed lap -/

/-- The bit carried by a block of ring `B`, as a number. -/
@[simp]
theorem val_bitOf (k : Fin (Side.b.size d)) : (bitOf k : ℕ) = bitPos d .b k := rfl

/-- Block `k` of ring `A` carries bit `k`. -/
@[simp]
theorem bitPos_a (k : ℕ) : bitPos d .a k = k := rfl

section Bounds

variable {r : Side} {b : ℕ → Bool}

/-- The selected rewards of ring `A` are nonnegative. -/
theorem selReward_a_nonneg (k : ℕ) : 0 ≤ selReward d .a b k :=
  lastReward_a_nonneg _ _

/-- The mean of a closed lap of ring `A` is nonnegative. -/
theorem lapMean_a_nonneg : 0 ≤ lapMean d .a b := by
  unfold lapMean
  exact div_nonneg (sum_nonneg fun m _ => selReward_a_nonneg m) (by positivity)

/-- The partial sums of the selected rewards of ring `A` lie between `0` and `6dμ`. -/
theorem sum_range_selReward_a (hd : d ≠ 0) {k : ℕ} (hk : k ≤ d) :
    0 ≤ ∑ m ∈ range k, selReward d .a b m ∧
      ∑ m ∈ range k, selReward d .a b m ≤ 6 * d * lapMean d .a b := by
  have hall := sum_selReward (d := d) (r := .a) (b := b) hd
  simp only [Side.size_a] at hall
  refine ⟨sum_nonneg fun m _ => selReward_a_nonneg m, ?_⟩
  rw [← hall]
  exact sum_le_sum_of_subset_of_nonneg (range_mono hk) fun m _ _ => selReward_a_nonneg m

/-- The selected roots of a closed lap of ring `A` lie within `6dμ` of `0`. -/
theorem lapRoot_a_bounds (hd : d ≠ 0) {k : ℕ} (hk : k ≤ d) :
    -(6 * d * lapMean d .a b) ≤ lapRoot d .a b k ∧ lapRoot d .a b k ≤ 6 * d * lapMean d .a b := by
  obtain ⟨h0, h1⟩ := sum_range_selReward_a (b := b) hd hk
  have hμ := lapMean_a_nonneg (d := d) (b := b)
  have hkd : (k : ℝ) ≤ d := by exact_mod_cast hk
  have h2 : (k : ℝ) * lapMean d .a b ≤ d * lapMean d .a b := mul_le_mul_of_nonneg_right hkd hμ
  have h3 : 0 ≤ (k : ℝ) * lapMean d .a b := mul_nonneg (Nat.cast_nonneg _) hμ
  unfold lapRoot
  constructor <;> linarith

/-- A selected reward of ring `A` is at most `6dμ`. -/
theorem selReward_a_le (hd : d ≠ 0) {k : ℕ} (hk : k < d) :
    selReward d .a b k ≤ 6 * d * lapMean d .a b :=
  (single_le_sum (fun m _ => selReward_a_nonneg m) (mem_range.2 hk)).trans
    (sum_range_selReward_a hd le_rfl).2

/-- The heads of a closed lap of ring `A` lie within `12dμ` of `0`. -/
theorem lapHead_a_bounds (hd : d ≠ 0) {k : ℕ} (hk : k < d) :
    -(2 * (6 * d * lapMean d .a b)) ≤ lapHead d .a b k ∧
      lapHead d .a b k ≤ 2 * (6 * d * lapMean d .a b) := by
  obtain ⟨h1, h2⟩ := lapRoot_a_bounds (b := b) hd hk.le
  have h3 := selReward_a_le (b := b) hd hk
  have h4 := selReward_a_nonneg (d := d) (b := b) k
  have hμ := lapMean_a_nonneg (d := d) (b := b)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd
  have h5 : 5 * lapMean d .a b ≤ 6 * d * lapMean d .a b := by nlinarith
  unfold lapHead
  constructor <;> linarith

/-- A root of a closed lap whose opposite roots reset lies at most at the selected root. -/
theorem lapLane_zero_le {s k : ℕ} {p : Bool} (hs : s < 5) (hr : -16 ≤ selReward d r b k)
    (hμ : lapMean d r b ≤ 2) : lapLane d r b s k p 0 ≤ lapRoot d r b k := by
  unfold lapLane laneBias lapHead
  split_ifs with h1 h2
  · simp
  · omega
  · linarith

/-- The lane biases of a closed lap lie within `25` below and `17` above the range of its
selected root and head. -/
theorem lapLane_mem {s k j : ℕ} {p : Bool} {L U : ℝ} (hj : j ≤ 4)
    (hX : L ≤ lapRoot d r b k ∧ lapRoot d r b k ≤ U)
    (hH : L ≤ lapHead d r b k ∧ lapHead d r b k ≤ U) (hμ : 0 ≤ lapMean d r b)
    (hμ1 : lapMean d r b ≤ 1) (hr : -16 ≤ lastReward d r k p) (hr' : lastReward d r k p ≤ 17) :
    L - 25 ≤ lapLane d r b s k p j ∧ lapLane d r b s k p j ≤ U + 17 := by
  have hj' : (j : ℝ) ≤ 4 := by exact_mod_cast hj
  have h1 : (j : ℝ) * lapMean d r b ≤ 4 * lapMean d r b := mul_le_mul_of_nonneg_right hj' hμ
  have h2 : 0 ≤ (j : ℝ) * lapMean d r b := mul_nonneg (Nat.cast_nonneg _) hμ
  unfold lapLane laneBias
  split_ifs <;> constructor <;> linarith [hX.1, hX.2, hH.1, hH.2]

/-- The partial sums of the selected rewards of a lap lie between `-16k` and `17k`. -/
theorem sum_range_selReward_bounds {k : ℕ} (hk : k ≤ r.size d) :
    -(16 * (k : ℝ)) ≤ ∑ m ∈ range k, selReward d r b m ∧
      ∑ m ∈ range k, selReward d r b m ≤ 17 * k := by
  constructor
  · have := card_nsmul_le_sum (range k) (selReward d r b) (-16) fun m hm =>
      (lastReward_bounds (lt_of_lt_of_le (mem_range.1 hm) hk) _).1
    rw [card_range, nsmul_eq_mul] at this
    linarith
  · have := sum_le_card_nsmul (range k) (selReward d r b) 17 fun m hm =>
      (lastReward_bounds (lt_of_lt_of_le (mem_range.1 hm) hk) _).2
    rw [card_range, nsmul_eq_mul] at this
    linarith

/-- The selected roots of a closed lap of ring `B` lie between `-51d` and `51d + 3`. -/
theorem lapRoot_b_bounds (hμ : 0 ≤ lapMean d .b b) (hu : 6 * d * lapMean d .b b < 1) {k : ℕ}
    (hk : k ≤ 3 * d) :
    -(51 * (d : ℝ)) ≤ lapRoot d .b b k ∧ lapRoot d .b b k ≤ 51 * d + 3 := by
  obtain ⟨h1, h2⟩ := sum_range_selReward_bounds (d := d) (r := .b) (b := b) (k := k)
    (by simpa using hk)
  have hk' : (k : ℝ) ≤ 3 * d := by exact_mod_cast hk
  have h3 : (k : ℝ) * lapMean d .b b ≤ 3 * d * lapMean d .b b := by nlinarith
  have h4 : 0 ≤ (k : ℝ) * lapMean d .b b := mul_nonneg (Nat.cast_nonneg _) hμ
  unfold lapRoot
  constructor <;> nlinarith

/-- The heads of a closed lap of ring `B` lie between `-51d - 17` and `51d + 20`. -/
theorem lapHead_b_bounds (hμ : 0 ≤ lapMean d .b b) (hu : 6 * d * lapMean d .b b < 1) {k : ℕ}
    (hk : k < 3 * d) :
    -(51 * (d : ℝ)) - 17 ≤ lapHead d .b b k ∧ lapHead d .b b k ≤ 51 * d + 20 := by
  obtain ⟨h1, h2⟩ := lapRoot_b_bounds hμ hu hk.le
  obtain ⟨h3, h4⟩ := lastReward_bounds (d := d) (r := .b) (show k < Side.b.size d by
    simpa using hk) (b (bitPos d .b k))
  have hd : (1 : ℝ) ≤ d := by
    have : 1 ≤ d := by omega
    exact_mod_cast this
  have h5 : 5 * lapMean d .b b ≤ 1 := by nlinarith
  unfold lapHead selReward
  constructor <;> linarith

end Bounds

/-! ### Building ring `B` -/

section ToB

variable {b : ℕ → Bool} {s : ℕ} {g : GateShape d}

/-- While ring `A` holds a closed lap, the private gates of its lane vertices have bias below
`-200d`. -/
theorem lapBiasA_laneGate_lt (hd : d ≠ 0) (hu : 6 * d * lapMean d .a b < 1) (hs : s < 5)
    (i : Fin d) (p : Bool) (j : Fin 5) : lapBiasA d b s g (.laneGate i p j) < -(200 * (d : ℝ)) := by
  have hi := i.isLt
  have hi' : (i : ℝ) + 1 ≤ d := by exact_mod_cast hi
  have hj : (j : ℝ) ≤ 4 := by exact_mod_cast (show (j : ℕ) ≤ 4 by omega)
  have hμ := lapMean_a_nonneg (d := d) (b := b)
  have hroot : ∀ (k : ℕ) (q : Bool), k < d → lapLane d .a b s k q 0 ≤ 1 := fun k q hk =>
    (lapLane_zero_le hs (le_trans (by norm_num) (selReward_a_nonneg k)) (by nlinarith)).trans
      (by linarith [(lapRoot_a_bounds (b := b) hd hk.le).2])
  simp only [lapBiasA, exitLaneBias, exitOffset, val_firstBlock, val_middleBlock]
  split_ifs
  · have := hroot (bitPos d .b i) (!p) (bitPos_b_lt (by omega))
    push_cast
    linarith
  · have := hroot (bitPos d .b (d + i)) p (bitPos_b_lt (by omega))
    push_cast
    linarith

/-- While ring `A` holds a closed lap, the private gates of its heads have bias below `-200d`. -/
theorem lapBiasA_headGate_lt (hd : d ≠ 0) (hu : 6 * d * lapMean d .a b < 1) (i : Fin d) :
    lapBiasA d b s g (.headGate i) < -(200 * (d : ℝ)) := by
  have hi := i.isLt
  have hi' : (i : ℝ) + 1 ≤ d := by exact_mod_cast hi
  have hμ := lapMean_a_nonneg (d := d) (b := b)
  have hH : ∀ k : Fin d, lapHead d .a b k ≤ 2 := fun k => by
    linarith [(lapHead_a_bounds (b := b) hd k.isLt).2]
  have hk : ∀ k : Fin (Side.b.size d), (k : ℝ) + 1 ≤ 3 * d := fun k => by
    have := k.isLt
    simp only [Side.size_b] at this
    exact_mod_cast this
  simp only [lapBiasA, exitHeadBias, exitOffset]
  split_ifs
  · have h1 := hH (cyclicPred (bitOf (cyclicPred (firstBlock i))))
    have h2 := hk (cyclicPred (firstBlock i))
    linarith
  · have h1 := hH (cyclicPred (bitOf (cyclicPred (middleBlock i))))
    have h2 := hk (cyclicPred (middleBlock i))
    linarith

/-- **The first step while ring `B` is built, with its ties**: under the hypotheses of
`Maths.HowardGated.biasChoice_open_toB_of_lt_five` the bias step condition holds with ties only at
the mean `0`, and these are reset ties. -/
theorem biasChoiceTie_open_toB_of_lt_five (hd : d ≠ 0) (hs : s < 5)
    (hu : 6 * d * lapMean d .a b < 1) (v : Vertex d) :
    BiasChoiceTie (fun e => lapMean d .a b = 0 ∧ ResetTie (lapShape .a b s g).strategy e)
      (lapMean d .a b) (lapBiasA d b s g) (lapShape .a b s g)
      (pairShape b (s + 1) true b 1 false .opening) v := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd
  have hμ0 := lapMean_a_nonneg (d := d) (b := b)
  have hμ1 : lapMean d .a b < 1 := by nlinarith
  have hA : (lapShape .a b s g).ring .a = .lap b s true := by simp [lapShape]
  have hA' : (pairShape b (s + 1) true b 1 false (.opening : GateShape d)).ring .a =
      .lap b (s + 1) true := rfl
  have hB : (lapShape .a b s g).ring .b = .exits := by simp [lapShape]
  have hB' : (pairShape b (s + 1) true b 1 false (.opening : GateShape d)).ring .b =
      .lap b 1 false := rfl
  have hX : ∀ k : ℕ, k ≤ d → -1 < lapRoot d .a b k ∧ lapRoot d .a b k < 1 := fun k hk => by
    have := lapRoot_a_bounds (b := b) hd hk
    constructor <;> linarith [this.1, this.2]
  have hH : ∀ k : ℕ, k < d → -2 < lapHead d .a b k ∧ lapHead d .a b k < 2 := fun k hk => by
    have := lapHead_a_bounds (b := b) hd hk
    constructor <;> linarith [this.1, this.2]
  have hroot : ∀ k : ℕ, k < d → ∀ q : Bool,
      -28 < lapLane d .a b s k q 0 ∧ lapLane d .a b s k q 0 < 1 := fun k hk q => by
    have h1 := hX k hk.le
    have h2 := hH k hk
    have h3 := lastReward_a_nonneg (d := d) k q
    refine ⟨?_, lt_of_le_of_lt (lapLane_zero_le (by omega)
      (le_trans (by norm_num) (selReward_a_nonneg k)) (by linarith)) h1.2⟩
    unfold lapLane laneBias
    split_ifs <;> push_cast <;> linarith
  have hlaneGate := lapBiasA_laneGate_lt (g := g) hd hu (show s < 5 by omega)
  have hheadGate := lapBiasA_headGate_lt (s := s) (g := g) hd hu
  have hbit : ∀ k : Fin (Side.b.size d), bitPos d .b k < d := fun k => bitPos_b_lt k.isLt
  obtain ⟨hbl, hbh⟩ := biasChoiceTie_build (σ := lapShape .a b s g)
    (σ' := pairShape b (s + 1) true b 1 false .opening) (r := .b) (b := b)
    (isMeanBias_lapShape .a b s g) hB hB'
    (fun k p => exitOffset d k - lapMean d .a b + lapLane d .a b s (bitPos d .b k) p 0)
    (fun k => exitOffset d k - lapMean d .a b + lapRoot d .a b (bitPos d .b k))
    (fun k p j => by
      simp only [lapBias, lapBiasA, exitLaneBias]
      ring)
    (fun k => by
      simp only [lapBias, lapBiasA, exitHeadBias]
      rw [lapHead_cyclicPred (r := .a) (n := d) rfl, val_bitOf]
      ring)
    (fun k => by
      rw [lapLane, laneBias, bitPos_a, ite_eq_left rfl]
      simp)
    (fun k p hp => by
      have := hX (bitPos d .b k) (hbit k).le
      have := selReward_a_nonneg (d := d) (b := b) (bitPos d .b k)
      rw [lapLane, laneBias, bitPos_a, ite_eq_right hp, ite_eq_right (by omega), lapHead]
      linarith)
    (fun k hk => by
      have hsucc : (cyclicSucc k : ℕ) = k + 1 := by rw [val_cyclicSucc, ite_eq_left hk]
      have h1 := hX (bitPos d .b k) (hbit k).le
      have h2 := hX (bitPos d .b (k + 1)) (bitPos_b_lt (by simpa using hk)).le
      simp only [exitOffset, hsucc]
      push_cast
      linarith)
    (fun k hk => by
      have hsucc : (cyclicSucc k : ℕ) = 0 := by rw [val_cyclicSucc, ite_eq_right (by omega)]
      have hk' : (k : ℝ) + 1 = 3 * d := by
        have : (k : ℕ) + 1 = 3 * d := by simpa using hk
        exact_mod_cast this
      have h1 := hX (bitPos d .b k) (hbit k).le
      have h2 := hX (bitPos d .b 0) (bitPos_b_lt (by omega)).le
      simp only [exitOffset, hsucc]
      push_cast
      linarith)
    hμ0 hμ1 (fun k p => (lastReward_bounds k.isLt p).1)
  cases v with
  | lane r k p j =>
    cases r with
    | a =>
      have hk : (k : ℕ) < d := k.isLt
      refine biasChoiceTie_lane_of_laneBias (X := lapRoot d .a b) (H := lapHead d .a b) hA hA' j
        (fun _ => rfl) rfl lapRoot_eq hμ0 hμ1.le
        (le_trans (by norm_num) (lastReward_a_nonneg _ _))
        (le_trans (by norm_num) (selReward_a_nonneg _)) ?_
      rw [constAppraisal_exit_a]
      have h1 := hlaneGate k p j
      have h2 := hX k hk.le
      have h3 := hH k hk
      have hjμ : 0 ≤ (j : ℝ) * lapMean d .a b := mul_nonneg (Nat.cast_nonneg _) hμ0
      split_ifs <;> linarith
    | b => exact hbl k p j
  | head r k =>
    cases r with
    | a =>
      have hsk : ((cyclicSucc k : Fin (Side.a.size d)) : ℕ) < d := (cyclicSucc k).isLt
      refine biasChoiceTie_head_of_laneBias (X := lapRoot d .a b) (H := lapHead d .a b) (s := s)
        hA' (Or.inl rfl) (fun _ => rfl) lapRoot_eq (by omega) hμ1.le
        (le_trans (by norm_num) (selReward_a_nonneg _)) ?_
      rw [constAppraisal_headExit_a]
      have h1 := hheadGate k
      have h2 := hX _ hsk.le
      linarith
    | b => exact hbh k
  | laneGate i p j =>
    have hi := i.isLt
    refine biasChoiceTie_laneGate (c := false) rfl ?_
    simp only [Bool.not_false]
    rw [constAppraisal_laneGateMove_true, constAppraisal_laneGateMove_false]
    simp only [lapBiasA, exitLaneBias, exitOffset, val_firstBlock, val_middleBlock,
      bitPos_b_middle hi, bitPos_b_of_lt hi, Fin.val_zero]
    have h1 := hroot i hi p
    have h2 := hroot i hi (!p)
    push_cast
    linarith
  | headGate i =>
    have hi := i.isLt
    have hk : ∀ k : Fin (Side.b.size d), (k : ℝ) + 1 ≤ 3 * d := fun k => by
      have := k.isLt
      simp only [Side.size_b] at this
      exact_mod_cast this
    have hH1 := hH _ (cyclicPred (bitOf (cyclicPred (firstBlock i)))).isLt
    have hH2 := hH _ (cyclicPred (bitOf (cyclicPred (middleBlock i)))).isLt
    have e2 : ((cyclicPred (middleBlock i) : ℕ) : ℝ) + 1 = d + i := by
      have : (cyclicPred (middleBlock i) : ℕ) + 1 = d + i := by
        rw [val_cyclicPred, ite_eq_right (by simp only [val_middleBlock]; omega)]
        simp only [val_middleBlock]
        omega
      exact_mod_cast this
    by_cases hi0 : (i : ℕ) = 0
    · have e1 : ((cyclicPred (firstBlock i) : ℕ) : ℝ) + 1 = 3 * d := by
        have : (cyclicPred (firstBlock i) : ℕ) + 1 = 3 * d := by
          rw [val_cyclicPred, ite_eq_left (by simpa using hi0)]
          simp only [Side.size_b]
          omega
        exact_mod_cast this
      have hi0' : (i : ℝ) = 0 := by exact_mod_cast hi0
      refine biasChoiceTie_headGate (c := true)
        (by simp [Shape.move, pairShape, GateShape.opening, hi0]) ?_
      simp only [Bool.not_true]
      rw [constAppraisal_headGateMove_true, constAppraisal_headGateMove_false]
      simp only [lapBiasA, exitHeadBias, exitOffset]
      linarith
    · have e1 : ((cyclicPred (firstBlock i) : ℕ) : ℝ) + 1 = i := by
        have : (cyclicPred (firstBlock i) : ℕ) + 1 = i := by
          rw [val_cyclicPred, ite_eq_right (by simpa using hi0)]
          simp only [val_firstBlock]
          omega
        exact_mod_cast this
      refine biasChoiceTie_headGate (c := false)
        (by simp [Shape.move, pairShape, GateShape.opening, hi0]) ?_
      simp only [Bool.not_false]
      rw [constAppraisal_headGateMove_true, constAppraisal_headGateMove_false]
      simp only [lapBiasA, exitHeadBias, exitOffset]
      linarith

/-- **The first step while ring `B` is built, for any opposite suffix length `s < 5`**: the
bias step condition from the closed lap of `b` on ring `A` with opposite suffix length `s` to
`pairShape b (s + 1) true b 1 false GateShape.opening` holds at every vertex, whatever the
private gates. -/
theorem biasChoice_open_toB_of_lt_five (hd : d ≠ 0) (hs : s < 5)
    (hu : 6 * d * lapMean d .a b < 1) (v : Vertex d) :
    BiasChoice (lapMean d .a b) (lapBiasA d b s g) (lapShape .a b s g)
      (pairShape b (s + 1) true b 1 false .opening) v :=
  (biasChoiceTie_open_toB_of_lt_five hd hs hu v).biasChoice

/-- **The first step while ring `B` is built**: the bias step condition from the closed lap of
`b` on ring `A` to `pairShape b (s + 1) true b 1 false GateShape.opening` holds at every
vertex. -/
theorem biasChoice_open_toB (hd : d ≠ 0) (hs : s ≤ 2) (hu : 6 * d * lapMean d .a b < 1)
    (v : Vertex d) :
    BiasChoice (lapMean d .a b) (lapBiasA d b s g) (lapShape .a b s g)
      (pairShape b (s + 1) true b 1 false .opening) v :=
  biasChoice_open_toB_of_lt_five hd (by omega) hu v

/-- While ring `B` is built, the first step changes the head of `B_0`. -/
theorem exists_move_ne_open_toB (hd : d ≠ 0) :
    ∃ v, (pairShape b (s + 1) true b 1 false (.opening : GateShape d)).move v ≠
      (lapShape .a b s g).move v := by
  refine ⟨.head .b ⟨0, by simp only [Side.size_b]; omega⟩, ?_⟩
  rw [Shape.move_head_of_lap rfl, Shape.move_head_of_exits (by simp [lapShape]),
    ite_eq_left (Or.inr (by simp only [Side.size_b]; omega))]
  simp

end ToB

/-! ### Building ring `A` -/

section ToA

variable {b b' : ℕ → Bool}

/-- The root values of ring `A` while it builds a lap from ring `B` are at most `51d + 11`. -/
theorem buildRoot_le (hμ : 0 ≤ lapMean d .b b) (hu : 6 * d * lapMean d .b b < 1) {s : ℕ}
    (hs : s < 5) (i : Fin (Side.a.size d)) (p : Bool) : buildRoot d b s i p ≤ 51 * d + 11 := by
  have hi : (i : ℕ) < d := i.isLt
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hr : ∀ k, k < 3 * d → -16 ≤ selReward d .b b k := fun k hk =>
    (lastReward_bounds (show k < Side.b.size d by simpa using hk) _).1
  have hμ1 : lapMean d .b b ≤ 2 := by nlinarith
  unfold buildRoot
  split_ifs
  · have := (lapLane_zero_le (p := !p) hs (hr i (by omega)) hμ1).trans
      (lapRoot_b_bounds hμ hu (k := i) (by omega)).2
    linarith
  · have := (lapLane_zero_le (p := p) hs (hr (d + i) (by omega)) hμ1).trans
      (lapRoot_b_bounds hμ hu (k := d + i) (by omega)).2
    linarith

/-- The largest root values of ring `A` while it builds a lap from ring `B` are at most
`51d + 11`. -/
theorem buildTop_le (hμ : 0 ≤ lapMean d .b b) (hu : 6 * d * lapMean d .b b < 1) {i : ℕ}
    (hi : i < d) : buildTop d b i ≤ 51 * d + 11 := by
  unfold buildTop
  split_ifs
  · linarith [(lapRoot_b_bounds hμ hu (k := i) (by omega)).2]
  · linarith [(lapRoot_b_bounds hμ hu (k := d + i) (by omega)).2]

/-- While ring `B` holds a closed lap, the private gates of the lane vertices of `A` have bias at
most `-141d - 49`. -/
theorem gateLaneBias_le (hμ : 0 ≤ lapMean d .b b) (hu : 6 * d * lapMean d .b b < 1) {s : ℕ}
    (hs : s < 5) (g : GateShape d) (i : Fin d) (p : Bool) {j : ℕ} (hj : j ≤ 4) :
    gateLaneBias d b s g i p j ≤ -(141 * (d : ℝ)) - 49 := by
  have hi := i.isLt
  have hi' : (i : ℝ) + 1 ≤ d := by exact_mod_cast hi
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hμ2 : lapMean d .b b ≤ 2 := by nlinarith
  have hr : ∀ k, k < 3 * d → -16 ≤ selReward d .b b k := fun k hk =>
    (lastReward_bounds (show k < Side.b.size d by simpa using hk) _).1
  have h1 := (lapLane_zero_le (p := !p) hs (hr i (by omega)) hμ2).trans
    (lapRoot_b_bounds hμ hu (k := i) (by omega)).2
  have h2 := (lapLane_zero_le (p := p) hs (hr (d + i) (by omega)) hμ2).trans
    (lapRoot_b_bounds hμ hu (k := d + i) (by omega)).2
  have hj' : (j : ℝ) ≤ 4 := by exact_mod_cast hj
  unfold gateLaneBias
  simp only [val_firstBlock, val_middleBlock, exitOffset]
  split_ifs <;> linarith

/-- While ring `B` holds a closed lap, the private gates of the heads of `A` have bias at most
`-141d - 12`. -/
theorem gateHeadBias_le (hμ : 0 ≤ lapMean d .b b) (hu : 6 * d * lapMean d .b b < 1)
    (g : GateShape d) (i : Fin d) : gateHeadBias d b g i ≤ -(141 * (d : ℝ)) - 12 := by
  have hi' : (i : ℝ) + 1 ≤ d := by exact_mod_cast i.isLt
  have h1 := (lapHead_b_bounds hμ hu (cyclicPred (firstBlock i)).isLt).2
  have h2 := (lapHead_b_bounds hμ hu (cyclicPred (middleBlock i)).isLt).2
  unfold gateHeadBias
  simp only [exitOffset]
  split_ifs <;> linarith

/-- **The first step while ring `A` is built, with its ties**: under the hypotheses of
`Maths.HowardGated.biasChoice_open_toA_of_lt_five` the bias step condition holds with ties only at
the mean `0`, reset ties and gate ties. -/
theorem biasChoiceTie_open_toA_of_lt_five (hd : d ≠ 0) {s : ℕ} (hs : s < 5)
    (hb' : ∀ i, b' i = if zerosBelow b i = 0 then !b i else b i)
    (hμ0 : 0 ≤ lapMean d .b b) (hu : 6 * d * lapMean d .b b < 1) (v : Vertex d) :
    BiasChoiceTie (IsTie (lapMean d .b b) (lapShape .b b s (.ofWord b)).strategy)
      (lapMean d .b b) (lapBiasB d b s (.ofWord b)) (lapShape .b b s (.ofWord b))
      (pairShape b' 1 false b (s + 1) true (.ofWord b)) v := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd
  have hμ1 : lapMean d .b b < 1 := by nlinarith
  have hμ4 : 4 * lapMean d .b b < 1 := by nlinarith
  have hu0 : 0 ≤ 6 * (d : ℝ) * lapMean d .b b := mul_nonneg (by positivity) hμ0
  have hB : (lapShape .b b s (.ofWord b : GateShape d)).ring .b = .lap b s true := by
    simp [lapShape]
  have hB' : (pairShape b' 1 false b (s + 1) true (.ofWord b : GateShape d)).ring .b =
      .lap b (s + 1) true := rfl
  have hA : (lapShape .b b s (.ofWord b : GateShape d)).ring .a = .exits := by simp [lapShape]
  have hA' : (pairShape b' 1 false b (s + 1) true (.ofWord b : GateShape d)).ring .a =
      .lap b' 1 false := rfl
  have hX : ∀ k : ℕ, k ≤ 3 * d →
      -(51 * (d : ℝ)) ≤ lapRoot d .b b k ∧ lapRoot d .b b k ≤ 51 * d + 3 :=
    fun k hk => lapRoot_b_bounds hμ0 hu hk
  have hH : ∀ k : ℕ, k < 3 * d →
      -(51 * (d : ℝ)) - 17 ≤ lapHead d .b b k ∧ lapHead d .b b k ≤ 51 * d + 20 :=
    fun k hk => lapHead_b_bounds hμ0 hu hk
  have hr : ∀ (k : ℕ) (q : Bool), k < 3 * d →
      -16 ≤ lastReward d .b k q ∧ lastReward d .b k q ≤ 17 :=
    fun k q hk => lastReward_bounds (by simpa using hk) q
  have hbr := fun i p => buildRoot_le (b := b) hμ0 hu (s := s) hs i p
  have hbt := fun (i : ℕ) (hi : i < d) => buildTop_le (b := b) hμ0 hu hi
  obtain ⟨hal, hah⟩ := biasChoiceTie_build (σ := lapShape .b b s (.ofWord b))
    (σ' := pairShape b' 1 false b (s + 1) true (.ofWord b)) (r := .a) (b := b')
    (isMeanBias_lapShape .b b s (.ofWord b)) hA hA'
    (fun i p => exitOffset d i - 2 * lapMean d .b b + buildRoot d b s i p)
    (fun i => exitOffset d i - 2 * lapMean d .b b + buildTop d b i)
    (fun i p j => by
      simp only [lapBias, lapBiasB]
      exact gateLaneBias_ofWord i p j)
    (fun i => by
      simp only [lapBias, lapBiasB]
      rw [gateHeadBias_ofWord]
      ring)
    (fun i => by
      simp only [bitPos_a]
      rw [buildRoot_carry (s := s) i (hb' i)])
    (fun i p hp => by
      simp only [bitPos_a] at hp ⊢
      have hp' : p = !b' i := by
        revert hp
        cases b' i <;> cases p <;> simp
      rw [hp']
      have := buildRoot_lt (s := s) i hμ0 hu hs (hb' i)
      linarith)
    (fun i hi => by
      have hsucc : (cyclicSucc i : ℕ) = i + 1 := by rw [val_cyclicSucc, ite_eq_left hi]
      have := buildTop_mono (b := b) hμ0 (by linarith) (show (i : ℕ) ≤ i + 1 by omega)
        (by simpa using hi)
      simp only [exitOffset, hsucc]
      push_cast
      linarith)
    (fun i hi => by
      have hsucc : (cyclicSucc i : ℕ) = 0 := by rw [val_cyclicSucc, ite_eq_right (by omega)]
      have := buildTop_mono (b := b) hμ0 (by linarith) (Nat.zero_le (i : ℕ)) i.isLt
      have hi' : (i : ℝ) + 1 = d := by
        have : (i : ℕ) + 1 = d := by simpa using hi
        exact_mod_cast this
      simp only [exitOffset, hsucc]
      push_cast
      linarith)
    hμ0 hμ1 (fun i p => le_trans (by norm_num) (lastReward_a_nonneg _ _))
  cases v with
  | lane r k p j =>
    cases r with
    | a => exact hal k p j
    | b =>
      have hk : (k : ℕ) < 3 * d := by simpa using k.isLt
      refine (biasChoiceTie_lane_of_laneBias (X := lapRoot d .b b) (H := lapHead d .b b) hB hB' j
        (fun _ => rfl) rfl lapRoot_eq hμ0 hμ1.le (hr k p hk).1 (hr k _ hk).1 ?_).mono
        fun e he => Or.inl ⟨he.1, Or.inl he.2⟩
      rw [constAppraisal_exit_b]
      have hg := gateLaneBias_le (b := b) hμ0 hu (s := s) hs (.ofWord b)
        (bitOf k : Fin (Side.a.size d)) p (j := 0) (by norm_num)
      have h2 := hX k hk.le
      have h3 := hH k hk
      have hk' : (k : ℝ) + 1 ≤ 3 * d := by exact_mod_cast hk
      have hj : (j : ℝ) ≤ 4 := by exact_mod_cast (show (j : ℕ) ≤ 4 by omega)
      have hjμ : 0 ≤ (j : ℝ) * lapMean d .b b := mul_nonneg (Nat.cast_nonneg _) hμ0
      simp only [lapBiasB, Fin.val_zero, exitOffset]
      split_ifs <;> linarith
  | head r k =>
    cases r with
    | a => exact hah k
    | b =>
      have hk : (k : ℕ) < 3 * d := by simpa using k.isLt
      have hsk : ((cyclicSucc k : Fin (Side.b.size d)) : ℕ) < 3 * d := (cyclicSucc k).isLt
      refine biasChoiceTie_head_of_laneBias (X := lapRoot d .b b) (H := lapHead d .b b) (s := s)
        hB' (Or.inl rfl) (fun _ => rfl) lapRoot_eq hs hμ1.le (hr _ _ hsk).1 ?_
      rw [constAppraisal_headExit_b]
      have hg := gateHeadBias_le (b := b) hμ0 hu (.ofWord b)
        (cyclicPred (bitOf k) : Fin (Side.a.size d))
      have h2 := hX _ hsk.le
      have hk' : (k : ℝ) + 1 ≤ 3 * d := by exact_mod_cast hk
      simp only [lapBiasB, exitOffset]
      linarith
  | laneGate i p j =>
    have hi := i.isLt
    have hsign := gateLane_sign (s := s) (X := lapRoot d .b b) (H := lapHead d .b b) i p
      (fun _ => lapRoot_eq) hs (lapRoot_middle_sub (by omega)) hu0 hμ0 (by linarith)
    refine biasChoiceTie_laneGate_keep (c := (GateShape.ofWord b : GateShape d).lane i p) rfl rfl
      ?_
    cases hc : (GateShape.ofWord b : GateShape d).lane i p
    · simp only [Bool.not_false]
      rw [constAppraisal_laneGateMove_true, constAppraisal_laneGateMove_false]
      have := hsign.2 hc
      simp only [lapBiasB, lapLane, val_firstBlock, val_middleBlock, Fin.val_zero]
      refine lt_or_eq_and_of_le_of_pos hμ0 (by linarith) (fun hpos => ?_) (fun h0 =>
        Or.inl ⟨h0, Or.inr ⟨i, p, j, rfl, by simp [Shape.move, lapShape, hc]⟩⟩)
      have := gateLane_sign_lt (s := s) (X := lapRoot d .b b) (H := lapHead d .b b) i p
        (fun _ => lapRoot_eq) hs (lapRoot_middle_sub (by omega)) hu0 hpos (by linarith) hc
      linarith
    · simp only [Bool.not_true]
      rw [constAppraisal_laneGateMove_true, constAppraisal_laneGateMove_false]
      have := hsign.1 hc
      simp only [lapBiasB, lapLane, val_firstBlock, val_middleBlock, Fin.val_zero]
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
      simp only [lapBiasB]
      rw [e1, e2]
      linarith [hsign.2 hc]
    · simp only [Bool.not_true]
      rw [constAppraisal_headGateMove_true, constAppraisal_headGateMove_false]
      simp only [lapBiasB]
      rw [e1, e2]
      linarith [hsign.1 hc]

/-- **The first step while ring `A` is built, for any opposite suffix length `s < 5`**: when
`b'` is `b` with the carry rule applied, the bias step condition from the closed lap of `b` on
ring `B` with opposite suffix length `s` to
`pairShape b' 1 false b (s + 1) true (GateShape.ofWord b)` holds at every vertex. -/
theorem biasChoice_open_toA_of_lt_five (hd : d ≠ 0) {s : ℕ} (hs : s < 5)
    (hb' : ∀ i, b' i = if zerosBelow b i = 0 then !b i else b i)
    (hμ0 : 0 ≤ lapMean d .b b) (hu : 6 * d * lapMean d .b b < 1) (v : Vertex d) :
    BiasChoice (lapMean d .b b) (lapBiasB d b s (.ofWord b)) (lapShape .b b s (.ofWord b))
      (pairShape b' 1 false b (s + 1) true (.ofWord b)) v :=
  (biasChoiceTie_open_toA_of_lt_five hd hs hb' hμ0 hu v).biasChoice

/-- **The first step while ring `A` is built**: when `b'` is `b` with the carry rule applied, the
bias step condition from the closed lap of `b` on ring `B` to
`pairShape b' 1 false b 3 true (GateShape.ofWord b)` holds at every vertex. -/
theorem biasChoice_open_toA (hd : d ≠ 0)
    (hb' : ∀ i, b' i = if zerosBelow b i = 0 then !b i else b i)
    (hμ0 : 0 ≤ lapMean d .b b) (hu : 6 * d * lapMean d .b b < 1) (v : Vertex d) :
    BiasChoice (lapMean d .b b) (lapBiasB d b 2 (.ofWord b)) (lapShape .b b 2 (.ofWord b))
      (pairShape b' 1 false b 3 true (.ofWord b)) v :=
  biasChoice_open_toA_of_lt_five hd (by norm_num) hb' hμ0 hu v

/-- While ring `A` is built, the first step changes the root of the selected lane of `A_0`. -/
theorem exists_move_ne_open_toA (hd : d ≠ 0) :
    ∃ v, (pairShape b' 1 false b 3 true (.ofWord b : GateShape d)).move v ≠
      (lapShape .b b 2 (.ofWord b)).move v := by
  refine ⟨.lane .a ⟨0, Nat.pos_of_ne_zero hd⟩ (b' 0) 0, ?_⟩
  simp [Shape.move, pairShape, lapShape, RingShape.lap, RingShape.exits]

end ToA

/-! ### The first step of a passage -/

/-- The bits of the next word follow the carry rule. -/
theorem word_succ_of_odd {n : ℕ} (ho : n % 2 = 1) (i : ℕ) :
    word (n + 1) i = if zerosBelow (word n) i = 0 then !word n i else word n i := by
  unfold word
  rw [show (n + 1) / 2 = n / 2 + 1 by omega, testBit_succ_eq]

/-- **The first step of every passage is forced**: after `3n` steps, `n < 2^(d+1) - 1`, the step
is a bias step that opens the lap of the next word on the other ring, and every step leads to the
strategy after `3n + 1` steps. -/
theorem isStep_runStrategy_three_mul (hd : d ≠ 0) {n : ℕ} (hn : n < passages d) :
    IsStep (weight d) (runStrategy d (3 * n)) (fun _ => baseMean d n) (baseBias d n)
        (runStrategy d (3 * n + 1)) ∧
      ∀ choice', IsStep (weight d) (runStrategy d (3 * n)) (fun _ => baseMean d n)
        (baseBias d n) choice' → choice' = runStrategy d (3 * n + 1) := by
  have hlt := baseMean_lt hd hn.le
  have hpos : (0 : ℝ) < 6 * d := by
    have : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
    positivity
  have hu : 6 * d * baseMean d n < 1 := by
    rw [lt_div_iff₀ hpos] at hlt
    linarith
  have hμ0 : 0 ≤ baseMean d n := by
    rw [baseMean_eq hd hn.le]
    positivity
  rw [runStrategy_three_mul hn.le]
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · have hA : activeSide n = .a := by rw [activeSide, ite_eq_left he]
    have hbm : baseMean d n = lapMean d .a (word n) := by rw [baseMean, hA]
    have hbb : baseBias d n = lapBiasA d (word n) (baseSuffix n) (baseGate d n) := by
      rw [baseBias, hA]
      rfl
    have hs : baseSuffix n ≤ 2 := by
      unfold baseSuffix
      split_ifs <;> omega
    rw [runStrategy_three_mul_add_one_of_even hn he, hbm, hbb, hA]
    rw [hbm] at hu
    exact isStep_and_forced_of_forall_biasChoice (isMeanBias_lapShape .a _ _ _)
      (biasChoice_open_toB hd hs hu) (exists_move_ne_open_toB hd)
  · have hB : activeSide n = .b := by rw [activeSide, ite_eq_right (by omega)]
    have hs : baseSuffix n = 2 := ite_eq_right (by omega)
    have hg := baseGate_of_odd (d := d) ho
    have hbm : baseMean d n = lapMean d .b (word n) := by rw [baseMean, hB]
    have hbb : baseBias d n = lapBiasB d (word n) 2 (.ofWord (word n)) := by
      rw [baseBias, hB, hs, hg]
      rfl
    rw [runStrategy_three_mul_add_one_of_odd hn ho, hbm, hbb, hB, hs, hg]
    rw [hbm] at hu hμ0
    exact isStep_and_forced_of_forall_biasChoice (isMeanBias_lapShape .b _ _ _)
      (biasChoice_open_toA hd (word_succ_of_odd ho) hμ0 hu) (exists_move_ne_open_toA hd)

end Maths.HowardGated
