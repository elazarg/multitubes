/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.MaxAffine.HowardGatedTail

/-!
# The gated two-ring instance: the six final steps

After `3P` steps of the run on the gated two-ring instance (`Maths.HowardGated.runStrategy`),
`P = 2^(d+1) - 1`, ring `B` holds the closed lap of the word of ones and every vertex of ring `A`
exits.  The next word would be the word of zeros, of mean `0`, so the lap of `A` that the run
builds is never closed.  This file proves that each of the six remaining steps is forced and that
the last strategy admits no step, for `d ≥ 2`.

* **`s = 0 → 1`** opens the lap of `A` as in every passage
  (`Maths.HowardGated.isStep_runStrategy_passages`).
* **`s = 1 → 2 → 3`** lengthen the opposite suffixes of both rings by one, as in the second step
  of a passage, except that the last head of `A` keeps its exit: closing would gain
  `6d (μ_A - μ_*) < 0` for the mean `μ_A = 0` of the word of zeros
  (`Maths.HowardGated.biasChoice_openA_ring`, `Maths.HowardGated.biasChoice_stay`).
* **`s = 3 → 4`**: the lanes of `B` are now complete, so a head of `B` compares the last weights
  of the two lanes of the next block, which tie in the first group, favour lane one in the middle
  group and favour lane zero in the last group; the heads entering the last group switch to lane
  zero.  The private gates all switch to their second move, which wins by at least `8 - u_* > 0`
  for `u_* = 6dμ_* < 1` (`Maths.HowardGated.biasChoice_switch`).
* **`s = 4 → 5 → 6`** happen at the mean `ρ = (16 + ε) / 18` of the new closed walk of `B`: the
  last suffix of `A` completes and the private gates move to `GateShape.final`, and then the heads
  of `A` but the last switch to lane one (`Maths.HowardGated.biasChoice_complete`,
  `Maths.HowardGated.biasChoice_switchA`).
* **`s = 6`** is stable (`Maths.HowardGated.not_isStep_finalStrategy`).

The private gates use `d ≥ 2` through `u = 6dρ > 8`, and the last step changes the `d - 1 ≥ 1`
heads of `A` but the last.

## Main definitions

* `Maths.HowardGated.finalMean`, `Maths.HowardGated.finalBias`: the mean–bias pairs after
  `3P + s` steps, `1 ≤ s ≤ 6`.

## Main results

* `Maths.HowardGated.finalShape_of_le_three`, `Maths.HowardGated.finalShape_four`,
  `Maths.HowardGated.finalShape_five`, `Maths.HowardGated.finalShape_six`: the final shapes.
* `Maths.HowardGated.finalBias_of_le_three`, `Maths.HowardGated.finalBias_four`,
  `Maths.HowardGated.finalBias_five`, `Maths.HowardGated.finalBias_six`: the final biases.
* `Maths.HowardGated.isMeanBias_finalStrategy`,
  `Maths.HowardGated.hasDistinctCycleMeans_finalStrategy`: their mean–bias pairs and closed
  walks.
* `Maths.HowardGated.isStep_runStrategy_passages`, `Maths.HowardGated.isStep_finalStrategy`:
  **the six final steps are forced**.
* `Maths.HowardGated.not_hasBiasMove_finalStrategy`,
  `Maths.HowardGated.not_isStep_finalStrategy`: **the last strategy admits no step**.

## Tags

Howard's algorithm, policy iteration, forced run, stationarity, binary counter
-/

@[expose] public section

noncomputable section

namespace Maths.HowardGated

open Finset Function EdgeGraph EdgeGraph.PositionalStrategy HowardIteration

variable {d : ℕ}

/-! ### The words at the end of the counter -/

/-- The number of passages is odd. -/
theorem passages_odd : passages d % 2 = 1 := by
  have h := Nat.one_le_two_pow (n := d)
  simp only [passages, pow_succ]
  omega

/-- There is at least one passage. -/
theorem passages_ne_zero : passages d ≠ 0 := by
  have := passages_odd (d := d)
  omega

/-- After `3P` steps the word is the word of ones. -/
theorem word_passages {i : ℕ} (hi : i < d) : word (passages d) i = true := by
  have h := Nat.one_le_two_pow (n := d)
  have e : passages d / 2 = 2 ^ d - 1 := by
    simp only [passages, pow_succ]
    omega
  rw [word, e, Nat.testBit_two_pow_sub_one, decide_eq_true hi]

/-- The word after the word of ones is the word of zeros below `d`. -/
theorem word_passages_succ {i : ℕ} (hi : i < d) : word (passages d + 1) i = false := by
  have h := Nat.one_le_two_pow (n := d)
  have e : (passages d + 1) / 2 = 2 ^ d := by
    simp only [passages, pow_succ]
    omega
  rw [word, e, Nat.testBit_two_pow_of_ne (by omega)]

/-- A word with no zero below `d` has no zero below any `i ≤ d`. -/
theorem zerosBelow_eq_zero_of_ones {b : ℕ → Bool} (hones : ∀ i, i < d → b i = true) {i : ℕ}
    (hi : i ≤ d) : zerosBelow b i = 0 := by
  unfold zerosBelow
  rw [card_eq_zero, filter_eq_empty_iff]
  intro m hm
  rw [hones m (by simp only [mem_range] at hm; omega)]
  simp

/-- The closed lap of ring `A` of a word of zeros below `d` has mean `0`. -/
theorem lapMean_a_of_zeros {b : ℕ → Bool} (hzeros : ∀ i, i < d → b i = false) :
    lapMean d .a b = 0 := by
  rw [lapMean_a, wordValue, sum_eq_zero fun i hi => by rw [hzeros i (mem_range.1 hi)]; rfl,
    zero_div]

/-! ### Lengthening the lap of `A` without closing it -/

section Stay

variable {b b' : ℕ → Bool}

/-- **Ring `A` while its open lap grows and stays open.**  When `b'` is `b` with the carry rule
applied, the opposite roots of `A` lie more than `7` below the preferred ones, and the mean of the
lap of `b'` on `A` is below that of `b` on `B`, the bias step condition from
`pairShape b' sA false b sB true (GateShape.ofWord b)` towards any shape holding the open lap of
`b'` with opposite suffix length `sA + 1` on `A` holds at every vertex of `A`: the lanes grow, the
heads but the last keep the selected roots, and the last head keeps its exit. -/
theorem biasChoice_openA_ring (hd : d ≠ 0) {sA sB : ℕ} (hsA : sA < 5) {σ' : Shape d}
    (hσ' : σ'.ring .a = .lap b' (sA + 1) false)
    (hb' : ∀ i, b' i = if zerosBelow b i = 0 then !b i else b i)
    (hopp : ∀ i : Fin (Side.a.size d), buildRoot d b sB i (!b' i) < buildTop d b i - 7)
    (hμ0 : 0 ≤ lapMean d .b b) (hu : 6 * d * lapMean d .b b < 1)
    (hlt : lapMean d .a b' < lapMean d .b b) :
    (∀ k p j, BiasChoice (lapMean d .b b) (openBiasA d b' sA b sB (.ofWord b) (lastHeadA d b))
      (pairShape b' sA false b sB true (.ofWord b)) σ' (.lane .a k p j)) ∧
    ∀ k, BiasChoice (lapMean d .b b) (openBiasA d b' sA b sB (.ofWord b) (lastHeadA d b))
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
    refine biasChoice_lane_of_laneBias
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
      refine biasChoice_head_of_laneBias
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
      have hneg : 6 * (d : ℝ) * (lapMean d .a b' - lapMean d .b b) < 0 := by
        have h1 : lapMean d .a b' - lapMean d .b b < 0 := by linarith
        have h2 : (0 : ℝ) < 6 * d := by positivity
        nlinarith
      have hr0 := selReward_a_nonneg (d := d) (b := b') 0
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
      refine biasChoice_head_exit ?_ (hall false) (hall true)
      rw [Shape.move_head_of_lap hσ',
        ite_eq_right (by simp only [Bool.false_eq_true, false_or, Side.size_a, not_lt]; omega)]

/-- **The open lap of `A` grows and stays open**: under the hypotheses of
`Maths.HowardGated.biasChoice_openA_ring`, with resetting opposite roots in `B`, the bias step
condition from `pairShape b' sA false b sB true (GateShape.ofWord b)` to
`pairShape b' (sA + 1) false b (sB + 1) true (GateShape.ofWord b)` holds at every vertex. -/
theorem biasChoice_stay (hd : d ≠ 0) {sA sB : ℕ} (hsA : sA < 5) (hsB : sB < 5)
    (hb' : ∀ i, b' i = if zerosBelow b i = 0 then !b i else b i)
    (hμ0 : 0 ≤ lapMean d .b b) (hu : 6 * d * lapMean d .b b < 1)
    (hlt : lapMean d .a b' < lapMean d .b b) (v : Vertex d) :
    BiasChoice (lapMean d .b b) (openBiasA d b' sA b sB (.ofWord b) (lastHeadA d b))
      (pairShape b' sA false b sB true (.ofWord b))
      (pairShape b' (sA + 1) false b (sB + 1) true (.ofWord b)) v := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd
  have hμ1 : lapMean d .b b < 1 / 6 := by nlinarith
  have hu0 : 0 ≤ 6 * (d : ℝ) * lapMean d .b b := mul_nonneg (by positivity) hμ0
  have hB : (pairShape b' sA false b sB true (.ofWord b : GateShape d)).ring .b =
      .lap b sB true := rfl
  have hB' : (pairShape b' (sA + 1) false b (sB + 1) true (.ofWord b : GateShape d)).ring .b =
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
  obtain ⟨hal, hah⟩ := biasChoice_openA_ring (b := b) (b' := b') (sB := sB) hd hsA
    (σ' := pairShape b' (sA + 1) false b (sB + 1) true (.ofWord b)) rfl hb'
    (fun i => buildRoot_lt (s := sB) i hμ0 hu hsB (hb' i)) hμ0 hu hlt
  cases v with
  | lane r k p j =>
    cases r with
    | a => exact hal k p j
    | b =>
      have hk : (k : ℕ) < 3 * d := k.isLt
      refine biasChoice_lane_of_laneBias (X := lapRoot d .b b) (H := lapHead d .b b) hB hB' j
        (fun _ => rfl) rfl lapRoot_eq hμ0 (by linarith) (hrB _ _) (hrB _ _) ?_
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
    | a => exact hah k
    | b =>
      have hk : (k : ℕ) < 3 * d := k.isLt
      have hsk : ((cyclicSucc k : Fin (Side.b.size d)) : ℕ) < 3 * d := (cyclicSucc k).isLt
      refine biasChoice_head_of_laneBias (X := lapRoot d .b b) (H := lapHead d .b b) (s := sB)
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
    refine biasChoice_laneGate_keep (c := (GateShape.ofWord b : GateShape d).lane i p) rfl rfl ?_
    cases hc : (GateShape.ofWord b : GateShape d).lane i p
    · simp only [Bool.not_false]
      rw [constAppraisal_laneGateMove_true, constAppraisal_laneGateMove_false]
      have := hsign.2 hc
      simp only [openBiasA, lapLane, val_firstBlock, val_middleBlock, Fin.val_zero]
      linarith
    · simp only [Bool.not_true]
      rw [constAppraisal_laneGateMove_true, constAppraisal_laneGateMove_false]
      have := hsign.1 hc
      simp only [openBiasA, lapLane, val_firstBlock, val_middleBlock, Fin.val_zero]
      linarith
  | headGate i =>
    have hi := i.isLt
    have hsign := gateHead_sign (X := lapRoot d .b b) i (lapRoot_middle_sub (by omega)) hu0
      (by linarith)
    have e1 := lapHead_cyclicPred (d := d) (r := .b) (b := b) rfl (firstBlock i)
    have e2 := lapHead_cyclicPred (d := d) (r := .b) (b := b) rfl (middleBlock i)
    simp only [val_firstBlock, val_middleBlock] at e1 e2
    refine biasChoice_headGate_keep (c := (GateShape.ofWord b : GateShape d).head i) rfl rfl ?_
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

end Stay

/-! ### The heads of `B` switch -/

section Switch

variable {b b' : ℕ → Bool}

private theorem buildRoot_lt_of_ones_fin (hones : ∀ i, i < d → b i = true)
    (hb' : ∀ i, b' i = if zerosBelow b i = 0 then !b i else b i)
    (hu : 6 * d * lapMean d .b b < 1) (i : Fin d) :
    buildRoot d b 5 i (!b' i) < buildTop d b i - 7 := by
  have hi : (i : ℕ) < d := i.isLt
  have hz := zerosBelow_eq_zero_of_ones hones hi.le
  have hbi := hones i hi
  have hb'i : b' i = false := by rw [hb' i, ite_eq_left hz, hbi]; rfl
  have hdiff := lapRoot_middle_sub (d := d) (b := b) hi.le
  rw [hz] at hdiff
  unfold buildRoot buildTop
  rw [hb'i, Bool.not_false, ite_eq_left hz,
    ite_eq_right (by simp [GateShape.ofWord, hbi]), lapLane, laneBias, bitPos_b_middle hi,
    ite_eq_left hbi.symm]
  push_cast at hdiff ⊢
  linarith

/-- With complete lanes in `B` and the word of ones, the opposite roots of `A` still lie more than
`7` below the preferred ones: the gate of lane one of `A_i` takes its first move, worth
`X_(d+i) = X_i + u < X_i + 1`. -/
theorem buildRoot_lt_of_ones (hones : ∀ i, i < d → b i = true)
    (hb' : ∀ i, b' i = if zerosBelow b i = 0 then !b i else b i)
    (hu : 6 * d * lapMean d .b b < 1) (i : Fin (Side.a.size d)) :
    buildRoot d b 5 i (!b' i) < buildTop d b i - 7 :=
  buildRoot_lt_of_ones_fin (d := d) hones hb' hu i

/-- In the first two groups of `B` lane one has the larger last weight. -/
theorem lastReward_b_false_le_true {m : ℕ} (hm : m < 2 * d) :
    lastReward d .b m false ≤ lastReward d .b m true := by
  rw [lastReward_b_true_of_lt hm]
  by_cases h : m < d
  · rw [lastReward_b_of_lt h]
  · obtain ⟨i, rfl⟩ : ∃ i, m = d + i := ⟨m - d, by omega⟩
    rw [lastReward_b_middle (by omega)]
    norm_num

/-- In the last group of `B` lane zero has the larger last weight. -/
theorem lastReward_b_true_lt_false {m : ℕ} (hm : 2 * d ≤ m) (hm' : m < 3 * d) :
    lastReward d .b m true < lastReward d .b m false := by
  have h1 : ¬m < d := by omega
  have h2 : ¬m < 2 * d := by omega
  have hf := bitWeight_le_one (d := d) (show m - 2 * d < d by omega)
  rw [lastReward_b_false_of_le hm]
  simp only [lastReward, h1, h2, ite_true, ite_false]
  linarith

/-- **The heads of `B` switch**: when `b` is the word of ones and `b'` the next word, of smaller
mean on `A`, the bias step condition from `pairShape b' 3 false b 5 true (GateShape.ofWord b)`,
whose lanes of `B` are complete, to `tailShape b' 4 GateShape.second` holds at every vertex. -/
theorem biasChoice_switch (hd : d ≠ 0) (hones : ∀ i, i < d → b i = true)
    (hb' : ∀ i, b' i = if zerosBelow b i = 0 then !b i else b i)
    (hμ0 : 0 ≤ lapMean d .b b) (hu : 6 * d * lapMean d .b b < 1)
    (hlt : lapMean d .a b' < lapMean d .b b) (v : Vertex d) :
    BiasChoice (lapMean d .b b) (openBiasA d b' 3 b 5 (.ofWord b) (lastHeadA d b))
      (pairShape b' 3 false b 5 true (.ofWord b)) (tailShape b' 4 .second) v := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd
  have hμ1 : lapMean d .b b < 1 / 6 := by nlinarith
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
      openLane d .a b' 3 (lapMean d .b b) (lastHeadA d b) m q 0 ≤ lastHeadA d b + 1 + 17 * d :=
    fun m q => (openLane_zero_le (by norm_num) (by linarith)).trans (hXA m)
  have hsel : ∀ k : ℕ, k < 3 * d → b (bitPos d .b k) = true := fun k hk =>
    hones _ (bitPos_b_lt hk)
  have hlane5 : ∀ (k : ℕ) (q : Bool) (j : ℕ), lapLane d .b b 5 k q j =
      lapHead d .b b k + lastReward d .b k q - (5 - j) * lapMean d .b b := fun k q j =>
    laneBias_five lapRoot_eq
  obtain ⟨hal, hah⟩ := biasChoice_openA_ring (b := b) (b' := b') (sB := 5) hd
    (show 3 < 5 by norm_num) (σ' := tailShape b' 4 .second) rfl hb'
    (fun i => buildRoot_lt_of_ones hones hb' hu i) hμ0 hu hlt
  cases v with
  | lane r k p j =>
    cases r with
    | a => exact hal k p j
    | b =>
      have hk : (k : ℕ) < 3 * d := k.isLt
      refine biasChoice_lane_full j (H := lapHead d .b b k)
        (Shape.move_lane_of_tailRingB rfl k p j) (fun j' => hlane5 _ _ _) rfl hμ0
        (by linarith) (hrB _ _) ?_
      rw [constAppraisal_exit_b]
      simp only [openBiasA, Fin.val_zero]
      have h1 := hlaneA ((bitOf k : Fin (Side.a.size d)) : ℕ) p
      have h3 := hH k hk
      have h4 := hrB k p
      have hk' : (k : ℝ) + 1 ≤ 3 * d := by exact_mod_cast hk
      have hj : (j : ℝ) ≤ 4 := by exact_mod_cast (show (j : ℕ) ≤ 4 by omega)
      have hjμ : 0 ≤ (j : ℝ) * lapMean d .b b := mul_nonneg (Nat.cast_nonneg _) hμ0
      simp only [exitOffset]
      linarith
  | head r k =>
    cases r with
    | a => exact hah k
    | b =>
      have hk : (k : ℕ) < 3 * d := k.isLt
      have hk' : (k : ℝ) + 1 ≤ 3 * d := by exact_mod_cast hk
      have hsk : ((cyclicSucc k : Fin (Side.b.size d)) : ℕ) < 3 * d := (cyclicSucc k).isLt
      have henter : ∀ q, constAppraisal d (lapMean d .b b)
          (openBiasA d b' 3 b 5 (.ofWord b) (lastHeadA d b)) (.enter .b k q) =
            lapHead d .b b (cyclicSucc k) + lastReward d .b (cyclicSucc k) q -
              6 * lapMean d .b b := by
        intro q
        rw [constAppraisal_enter]
        simp only [openBiasA, Fin.val_zero]
        rw [hlane5]
        push_cast
        ring
      have hexit : constAppraisal d (lapMean d .b b)
          (openBiasA d b' 3 b 5 (.ofWord b) (lastHeadA d b)) (.headExit .b k) <
            lapHead d .b b (cyclicSucc k) - 16 - 6 * lapMean d .b b := by
        rw [constAppraisal_headExit_b]
        simp only [openBiasA]
        have h1 := hHA ((cyclicPred (bitOf k) : Fin (Side.a.size d)) : ℕ)
        have h2 := hH _ hsk
        simp only [exitOffset]
        linarith
      have hσ : (pairShape b' 3 false b 5 true (.ofWord b : GateShape d)).move (.head .b k) =
          .enter .b k true := by
        rw [Shape.move_head_of_lap rfl, ite_eq_left (Or.inl rfl), hsel _ hsk]
      by_cases hc : (k : ℕ) + 1 < 2 * d ∨ (k : ℕ) + 1 = 3 * d
      · have hsk2 : ((cyclicSucc k : Fin (Side.b.size d)) : ℕ) < 2 * d := by
          have hsz : Side.b.size d = 3 * d := rfl
          rw [val_cyclicSucc]
          split_ifs <;> omega
        refine biasChoice_head_keep (m := .enter .b k true) ?_ hσ ?_ le_rfl ?_
        · rw [Shape.move_head_of_tailRingB rfl, decide_tail_eq_true hc]
        · rw [henter, henter]
          linarith [lastReward_b_false_le_true (d := d) hsk2]
        · rw [henter]
          linarith [hexit, hrB ((cyclicSucc k : Fin (Side.b.size d)) : ℕ) true]
      · have hsucc : ((cyclicSucc k : Fin (Side.b.size d)) : ℕ) = k + 1 := by
          rw [val_cyclicSucc, ite_eq_left (show (k : ℕ) + 1 < Side.b.size d by
            simp only [Side.size_b]; omega)]
        refine biasChoice_head_enter (q := false) ?_ ?_ ?_
        · rw [Shape.move_head_of_tailRingB rfl,
            decide_tail_eq_false (k := (k : ℕ)) (by omega) (by omega)]
        · rw [henter, henter, Bool.not_false, hsucc]
          linarith [lastReward_b_true_lt_false (d := d) (m := (k : ℕ) + 1) (by omega) (by omega)]
        · rw [henter]
          linarith [hexit, hrB ((cyclicSucc k : Fin (Side.b.size d)) : ℕ) false]
  | laneGate i p j =>
    have hi := i.isLt
    have hdiff := lapRoot_middle_sub (d := d) (b := b) (i := i) hi.le
    rw [zerosBelow_eq_zero_of_ones hones hi.le] at hdiff
    have e1 := lapRoot_eq (d := d) (r := .b) (b := b) (k := d + i)
    have e2 := lapRoot_eq (d := d) (r := .b) (b := b) (k := i)
    rw [selReward, bitPos_b_middle hi, hones _ hi, lastReward_b_true_of_lt (by omega)] at e1
    rw [selReward, bitPos_b_of_lt hi, hones _ hi, lastReward_b_of_lt hi] at e2
    have hr1 : lastReward d .b (d + i) p ≤ 0 := by
      rw [lastReward_b_middle hi]
      cases p <;> norm_num
    refine biasChoice_laneGate (c := true) rfl ?_
    simp only [Bool.not_true]
    rw [constAppraisal_laneGateMove_true, constAppraisal_laneGateMove_false]
    simp only [openBiasA, val_firstBlock, val_middleBlock, Fin.val_zero]
    rw [hlane5, hlane5, lastReward_b_of_lt hi]
    push_cast at hdiff ⊢
    linarith
  | headGate i =>
    have hi := i.isLt
    have hdiff := lapRoot_middle_sub (d := d) (b := b) (i := i) hi.le
    rw [zerosBelow_eq_zero_of_ones hones hi.le] at hdiff
    have e1 := lapHead_cyclicPred (d := d) (r := .b) (b := b) rfl (firstBlock i)
    have e2 := lapHead_cyclicPred (d := d) (r := .b) (b := b) rfl (middleBlock i)
    simp only [val_firstBlock, val_middleBlock] at e1 e2
    refine biasChoice_headGate (c := true) rfl ?_
    simp only [Bool.not_true]
    rw [constAppraisal_headGateMove_true, constAppraisal_headGateMove_false]
    simp only [openBiasA]
    rw [e1, e2]
    push_cast at hdiff
    linarith

end Switch

/-! ### The final shapes -/

/-- After `3P + s` steps, `1 ≤ s ≤ 3`, ring `A` holds the open lap of the word of zeros with
opposite suffix length `s` and ring `B` the closed lap of the word of ones with opposite suffix
length `s + 2`. -/
theorem finalShape_of_le_three {s : ℕ} (hs : s ≤ 3) :
    finalShape d s = pairShape (word (passages d + 1)) s false (word (passages d)) (s + 2) true
      (.ofWord (word (passages d))) := by
  refine Shape.ext (funext fun r => ?_) ?_
  · cases r with
    | a =>
      refine RingShape.ext (funext fun k => funext fun p => ?_) (funext fun k => ?_)
      · have hk : (k : ℕ) < d := k.isLt
        simp only [finalShape, pairShape, RingShape.lap, bitPos_a, word_passages_succ hk]
        cases p <;> simp [show s ≤ 5 by omega]
      · have hk : (k : ℕ) < d := k.isLt
        simp only [finalShape, pairShape, RingShape.lap, Bool.false_eq_true, false_or]
        by_cases h : (k : ℕ) + 1 < d
        · have h' : (k : ℕ) + 1 < Side.a.size d := h
          have hsucc : (cyclicSucc k : ℕ) = k + 1 := by
            rw [val_cyclicSucc, ite_eq_left h']
          rw [ite_eq_left h, ite_eq_left h', bitPos_a, hsucc, word_passages_succ h]
          simp only [Option.some.injEq, decide_eq_false_iff_not]
          omega
        · rw [ite_eq_right h, ite_eq_right (show ¬((k : ℕ) + 1 < Side.a.size d) from h)]
    | b =>
      refine RingShape.ext (funext fun k => funext fun p => ?_) (funext fun k => ?_)
      · have hk : (k : ℕ) < 3 * d := k.isLt
        simp only [finalShape, pairShape, RingShape.lap, word_passages (bitPos_b_lt hk)]
        cases p <;> simp [show s + 2 ≤ 5 by omega]
      · have hk : ((cyclicSucc k : Fin (Side.b.size d)) : ℕ) < 3 * d := (cyclicSucc k).isLt
        simp only [finalShape, pairShape, RingShape.lap, word_passages (bitPos_b_lt hk)]
        simp [hs]
  · simp only [finalShape, pairShape, ite_eq_left hs, passages]

/-- After `3P + 4` steps the lanes of `B` are complete and its heads have switched. -/
theorem finalShape_four :
    finalShape d 4 = tailShape (word (passages d + 1)) 4 .second := by
  refine Shape.ext (funext fun r => ?_) ?_
  · cases r with
    | a =>
      refine RingShape.ext (funext fun k => funext fun p => ?_) (funext fun k => ?_)
      · have hk : (k : ℕ) < d := k.isLt
        simp only [finalShape, tailShape, RingShape.lap, bitPos_a, word_passages_succ hk]
        cases p <;> simp
      · simp only [finalShape, tailShape, RingShape.lap, Bool.false_eq_true, false_or]
        by_cases h : (k : ℕ) + 1 < d
        · have h' : (k : ℕ) + 1 < Side.a.size d := h
          have hsucc : (cyclicSucc k : ℕ) = k + 1 := by
            rw [val_cyclicSucc, ite_eq_left h']
          rw [ite_eq_left h, ite_eq_left h', bitPos_a, hsucc, word_passages_succ h]
          simp
        · rw [ite_eq_right h, ite_eq_right (show ¬((k : ℕ) + 1 < Side.a.size d) from h)]
    | b =>
      refine RingShape.ext (funext fun k => funext fun p => ?_) (funext fun k => ?_)
      · simp only [finalShape, tailShape, tailRingB]
        cases p <;> simp
      · simp [finalShape, tailShape, tailRingB]
  · simp [finalShape, tailShape]

/-- After `3P + 5` steps the lanes of `A` are complete and the private gates are final. -/
theorem finalShape_five :
    finalShape d 5 = tailShape (word (passages d + 1)) 5 (.final d) := by
  refine Shape.ext (funext fun r => ?_) ?_
  · cases r with
    | a =>
      refine RingShape.ext (funext fun k => funext fun p => ?_) (funext fun k => ?_)
      · have hk : (k : ℕ) < d := k.isLt
        simp only [finalShape, tailShape, RingShape.lap, bitPos_a, word_passages_succ hk]
        cases p <;> simp
      · simp only [finalShape, tailShape, RingShape.lap, Bool.false_eq_true, false_or]
        by_cases h : (k : ℕ) + 1 < d
        · have h' : (k : ℕ) + 1 < Side.a.size d := h
          have hsucc : (cyclicSucc k : ℕ) = k + 1 := by
            rw [val_cyclicSucc, ite_eq_left h']
          rw [ite_eq_left h, ite_eq_left h', bitPos_a, hsucc, word_passages_succ h]
          simp
        · rw [ite_eq_right h, ite_eq_right (show ¬((k : ℕ) + 1 < Side.a.size d) from h)]
    | b =>
      refine RingShape.ext (funext fun k => funext fun p => ?_) (funext fun k => ?_)
      · simp only [finalShape, tailShape, tailRingB]
        cases p <;> simp
      · simp [finalShape, tailShape, tailRingB]
  · simp [finalShape, tailShape]

/-- After `3P + 6` steps the heads of `A` but the last enter lane one. -/
theorem finalShape_six :
    finalShape d 6 = tailShape (word (passages d)) 5 (.final d) := by
  refine Shape.ext (funext fun r => ?_) ?_
  · cases r with
    | a =>
      refine RingShape.ext (funext fun k => funext fun p => ?_) (funext fun k => ?_)
      · simp only [finalShape, tailShape, RingShape.lap]
        cases p <;> simp
      · simp only [finalShape, tailShape, RingShape.lap, Bool.false_eq_true, false_or]
        by_cases h : (k : ℕ) + 1 < d
        · have h' : (k : ℕ) + 1 < Side.a.size d := h
          have hsucc : (cyclicSucc k : ℕ) = k + 1 := by
            rw [val_cyclicSucc, ite_eq_left h']
          rw [ite_eq_left h, ite_eq_left h', bitPos_a, hsucc, word_passages h]
          simp
        · rw [ite_eq_right h, ite_eq_right (show ¬((k : ℕ) + 1 < Side.a.size d) from h)]
    | b =>
      refine RingShape.ext (funext fun k => funext fun p => ?_) (funext fun k => ?_)
      · simp only [finalShape, tailShape, tailRingB]
        cases p <;> simp
      · simp [finalShape, tailShape, tailRingB]
  · simp [finalShape, tailShape]

/-- The strategy after `3P + s` steps, `s ≥ 1`. -/
theorem runStrategy_final {s : ℕ} (hs : 1 ≤ s) :
    runStrategy d (3 * passages d + s) = (finalShape d s).strategy := by
  rw [runStrategy, runShape_final hs]

/-! ### The mean–bias pairs -/

variable (d) in
/-- The mean after `3P + s` steps, `1 ≤ s ≤ 6`: that of the word of ones on `B` for `s ≤ 3`, and
`ρ` afterwards. -/
def finalMean (s : ℕ) : ℝ :=
  if s ≤ 3 then lapMean d .b (word (passages d)) else tailMean d

variable (d) in
/-- The bias after `3P + s` steps, `1 ≤ s ≤ 6`. -/
def finalBias (s : ℕ) : Vertex d → ℝ :=
  if s ≤ 3 then
    openBiasA d (word (passages d + 1)) s (word (passages d)) (s + 2)
      (.ofWord (word (passages d))) (lastHeadA d (word (passages d)))
  else if s = 4 then tailBias d (word (passages d + 1)) 4 .second (tailLast d 8)
  else if s = 5 then
    tailBias d (word (passages d + 1)) 5 (.final d) (tailLast d (6 * d * tailMean d))
  else tailBias d (word (passages d)) 5 (.final d) (tailLast d (6 * d * tailMean d))

/-- The mean after `3P + s` steps, `s ≤ 3`, is that of the word of ones on `B`. -/
theorem finalMean_of_le_three {s : ℕ} (hs : s ≤ 3) :
    finalMean d s = lapMean d .b (word (passages d)) := by
  rw [finalMean, ite_eq_left hs]

/-- The mean after `3P + s` steps, `s ≥ 4`, is `ρ`. -/
theorem finalMean_of_four_le {s : ℕ} (hs : 4 ≤ s) : finalMean d s = tailMean d := by
  rw [finalMean, ite_eq_right (by omega)]

/-- The bias after `3P + s` steps, `s ≤ 3`. -/
theorem finalBias_of_le_three {s : ℕ} (hs : s ≤ 3) :
    finalBias d s = openBiasA d (word (passages d + 1)) s (word (passages d)) (s + 2)
      (.ofWord (word (passages d))) (lastHeadA d (word (passages d))) := by
  rw [finalBias, ite_eq_left hs]

/-- The bias after `3P + 4` steps. -/
theorem finalBias_four :
    finalBias d 4 = tailBias d (word (passages d + 1)) 4 .second (tailLast d 8) := by
  rw [finalBias, ite_eq_right (by norm_num), ite_eq_left rfl]

/-- The bias after `3P + 5` steps. -/
theorem finalBias_five :
    finalBias d 5 =
      tailBias d (word (passages d + 1)) 5 (.final d) (tailLast d (6 * d * tailMean d)) := by
  rw [finalBias, ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl]

/-- The bias after `3P + 6` steps. -/
theorem finalBias_six :
    finalBias d 6 =
      tailBias d (word (passages d)) 5 (.final d) (tailLast d (6 * d * tailMean d)) := by
  rw [finalBias, ite_eq_right (by norm_num), ite_eq_right (by norm_num),
    ite_eq_right (by norm_num)]

/-- The head gates of `GateShape.second` score `8`. -/
theorem headScore_second (i : Fin d) : headScore d .second i = 8 := by
  simp [headScore, GateShape.second]

/-- The head gates of `GateShape.final` score `6dρ`. -/
theorem headScore_final (i : Fin d) : headScore d (.final d) i = 6 * d * tailMean d := by
  simp [headScore, GateShape.final]

/-- The lane gates of `GateShape.second` score `8`. -/
theorem laneScore_second (i : Fin d) (p : Bool) : laneScore d .second i p = 8 := by
  simp [laneScore, GateShape.second]

/-- The lane gates of `GateShape.final` score at most `6dρ`, for `d ≥ 2`. -/
theorem laneScore_final_le (hd : 2 ≤ d) (i : Fin d) (p : Bool) :
    laneScore d (.final d) i p ≤ 6 * d * tailMean d := by
  have hu := eight_lt_tailScore hd
  have hr : lastReward d .b (d + i) p ≤ 0 := by
    rw [lastReward_b_middle i.isLt]
    cases p <;> norm_num
  unfold laneScore
  split_ifs <;> linarith

/-- **The mean–bias pairs after `3P + s` steps**, `1 ≤ s ≤ 6`. -/
theorem isMeanBias_finalStrategy {s : ℕ} (hs1 : 1 ≤ s) (hs6 : s ≤ 6) :
    IsMeanBias (weight d) (runStrategy d (3 * passages d + s)) (fun _ => finalMean d s)
      (finalBias d s) := by
  rw [runStrategy_final hs1]
  by_cases h3 : s ≤ 3
  · rw [finalShape_of_le_three h3, finalMean, finalBias, ite_eq_left h3, ite_eq_left h3]
    exact isMeanBias_openBiasA _ _ _ _ _ _ (lastHeadA_eq _)
  · rw [finalMean, finalBias, ite_eq_right h3, ite_eq_right h3]
    rcases (show s = 4 ∨ s = 5 ∨ s = 6 by omega) with rfl | rfl | rfl
    · rw [finalShape_four, ite_eq_left rfl]
      exact isMeanBias_tail _ _ _ _ fun k hk => tailLast_eq headScore_second k hk
    · rw [finalShape_five, ite_eq_right (by norm_num), ite_eq_left rfl]
      exact isMeanBias_tail _ _ _ _ fun k hk => tailLast_eq headScore_final k hk
    · rw [finalShape_six, ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
      exact isMeanBias_tail _ _ _ _ fun k hk => tailLast_eq headScore_final k hk

/-- After `3P + s` steps, `1 ≤ s ≤ 6`, the closed walks have distinct means. -/
theorem hasDistinctCycleMeans_finalStrategy (hd : d ≠ 0) {s : ℕ} (hs1 : 1 ≤ s) (hs6 : s ≤ 6) :
    HasDistinctCycleMeans (weight d) (runStrategy d (3 * passages d + s)) := by
  rw [runStrategy_final hs1]
  by_cases h3 : s ≤ 3
  · rw [finalShape_of_le_three h3]
    exact hasDistinctCycleMeans_openA
  · rcases (show s = 4 ∨ s = 5 ∨ s = 6 by omega) with rfl | rfl | rfl
    · rw [finalShape_four]
      exact hasDistinctCycleMeans_tail hd
    · rw [finalShape_five]
      exact hasDistinctCycleMeans_tail hd
    · rw [finalShape_six]
      exact hasDistinctCycleMeans_tail hd

/-! ### The six final steps -/

/-- Two shapes holding laps of a word with `b 0 = false` on `A`, of opposite suffix lengths `s`
and `s + 1`, differ at the vertex `4 - s` of lane one of `A_0`. -/
theorem exists_move_ne_of_lap_a (hd : d ≠ 0) {σ σ' : Shape d} {b : ℕ → Bool} {s : ℕ}
    {c c' : Bool} (hσ : σ.ring .a = .lap b s c) (hσ' : σ'.ring .a = .lap b (s + 1) c')
    (hs : s < 5) (hb : b 0 = false) : ∃ v, σ'.move v ≠ σ.move v := by
  refine ⟨.lane .a ⟨0, Nat.pos_of_ne_zero hd⟩ true ⟨4 - s, by omega⟩, ?_⟩
  rw [Shape.move_lane_of_lap hσ', Shape.move_lane_of_lap hσ, ite_eq_left (Or.inr (by simp; omega)),
    ite_eq_right (by simp [hb]; omega)]
  simp

/-- The data of the counter at its end: the word of ones on `B`, the next word on `A`, and the
mean of `B`. -/
theorem final_data (hd : d ≠ 0) :
    (∀ i, i < d → word (passages d) i = true) ∧
    (∀ i, word (passages d + 1) i =
      if zerosBelow (word (passages d)) i = 0 then !word (passages d) i
      else word (passages d) i) ∧
    0 ≤ lapMean d .b (word (passages d)) ∧ 6 * d * lapMean d .b (word (passages d)) < 1 ∧
    lapMean d .a (word (passages d + 1)) < lapMean d .b (word (passages d)) := by
  have ho := passages_odd (d := d)
  have hB : lapMean d .b (word (passages d)) = baseMean d (passages d) := by
    rw [baseMean, activeSide, ite_eq_right (by omega)]
  have hpos : (0 : ℝ) < 6 * d := by
    have : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
    positivity
  have hlt := baseMean_lt hd (le_refl (passages d))
  have hμ := baseMean_eq hd (le_refl (passages d))
  have hP : (1 : ℝ) ≤ passages d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 passages_ne_zero
  have hμpos : 0 < baseMean d (passages d) := by
    rw [hμ]
    positivity
  refine ⟨fun i hi => word_passages hi, word_succ_of_odd ho, by rw [hB]; exact hμpos.le, ?_, ?_⟩
  · rw [hB]
    rw [lt_div_iff₀ hpos] at hlt
    linarith
  · rw [lapMean_a_of_zeros fun i hi => word_passages_succ hi, hB]
    exact hμpos

/-- **The first final step is forced**: after `3P` steps the lap of `A` opens as in every
passage. -/
theorem isStep_runStrategy_passages (hd : d ≠ 0) :
    IsStep (weight d) (runStrategy d (3 * passages d)) (fun _ => baseMean d (passages d))
        (baseBias d (passages d)) (runStrategy d (3 * passages d + 1)) ∧
      ∀ choice', IsStep (weight d) (runStrategy d (3 * passages d))
        (fun _ => baseMean d (passages d)) (baseBias d (passages d)) choice' →
          choice' = runStrategy d (3 * passages d + 1) := by
  have ho := passages_odd (d := d)
  obtain ⟨-, hb', hμ0, hu, -⟩ := final_data hd
  have hB : activeSide (passages d) = .b := by rw [activeSide, ite_eq_right (by omega)]
  have hs : baseSuffix (passages d) = 2 := ite_eq_right passages_ne_zero
  have hg := baseGate_of_odd (d := d) ho
  have hbm : baseMean d (passages d) = lapMean d .b (word (passages d)) := by rw [baseMean, hB]
  have hbb : baseBias d (passages d) =
      lapBiasB d (word (passages d)) 2 (.ofWord (word (passages d))) := by
    rw [baseBias, hB, hs, hg]
    rfl
  rw [runStrategy_three_mul le_rfl, runStrategy_final le_rfl,
    finalShape_of_le_three (by norm_num), hbm, hbb, hB, hs, hg]
  exact isStep_and_forced_of_forall_biasChoice (isMeanBias_lapShape .b _ _ _)
    (biasChoice_open_toA hd hb' hμ0 hu) (exists_move_ne_open_toA hd)

/-- **The steps after `3P + 4` steps**: the last suffix of `A` completes and the private gates
become final. -/
theorem biasChoice_complete (hd : 2 ≤ d) (a : ℕ → Bool) (v : Vertex d) :
    BiasChoice (tailMean d) (tailBias d a 4 .second (tailLast d 8)) (tailShape a 4 .second)
      (tailShape a 5 (.final d)) v := by
  have hd0 : d ≠ 0 := by omega
  have he8 : (8 : ℝ) ≤ 6 * d + 8 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    linarith
  have hσ'a : (tailShape a 5 (.final d) : Shape d).ring .a = .lap a 5 false := rfl
  cases v with
  | lane r k p j =>
    cases r with
    | a =>
      refine biasChoice_tail_lane_a (by norm_num) (fun i p => (laneScore_second i p).le)
        (fun k p j => ?_) k p j
      rw [Shape.move_lane_of_lap hσ'a, ite_eq_left (Or.inr (by omega))]
    | b => exact biasChoice_tail_lane_b hd0 he8 rfl k p j
  | head r k =>
    cases r with
    | a =>
      by_cases hk : (k : ℕ) + 1 < d
      · exact biasChoice_tail_head_a_keep (by norm_num) headScore_second hσ'a k hk
      · exact biasChoice_tail_head_a_last hd0 headScore_second hσ'a k
          (by have := k.isLt; simp only [Side.size_a] at this; omega)
    | b => exact biasChoice_tail_head_b hd0 he8 rfl k
  | laneGate i p j => exact biasChoice_tail_laneGate hd _ rfl i p j
  | headGate i => exact biasChoice_tail_headGate hd _ rfl i

/-- **The heads of `A` switch to lane one**, from the tail shape of `a` with complete lanes and
final gates to that of a word `a'` whose bits `1, …, d - 1` are one. -/
theorem biasChoice_switchA (hd : 2 ≤ d) (a a' : ℕ → Bool)
    (ha' : ∀ i, 0 < i → i < d → a' i = true) (v : Vertex d) :
    BiasChoice (tailMean d) (tailBias d a 5 (.final d) (tailLast d (6 * d * tailMean d)))
      (tailShape a 5 (.final d)) (tailShape a' 5 (.final d)) v := by
  have hd0 : d ≠ 0 := by omega
  have he8 : 6 * (d : ℝ) * tailMean d ≤ 6 * d + 8 := by
    have := tailMean_lt_one (d := d)
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    nlinarith
  have hσ'a : (tailShape a' 5 (.final d) : Shape d).ring .a = .lap a' 5 false := rfl
  cases v with
  | lane r k p j =>
    cases r with
    | a =>
      refine biasChoice_tail_lane_a (by norm_num) (laneScore_final_le hd) (fun k p j => ?_) k p j
      rw [Shape.move_lane_of_lap hσ'a, ite_eq_left (Or.inr (by omega))]
    | b => exact biasChoice_tail_lane_b hd0 he8 rfl k p j
  | head r k =>
    cases r with
    | a =>
      by_cases hk : (k : ℕ) + 1 < d
      · exact biasChoice_tail_head_a_switch headScore_final hσ'a ha' k hk
      · exact biasChoice_tail_head_a_last hd0 headScore_final hσ'a k
          (by have := k.isLt; simp only [Side.size_a] at this; omega)
    | b => exact biasChoice_tail_head_b hd0 he8 rfl k
  | laneGate i p j => exact biasChoice_tail_laneGate hd _ rfl i p j
  | headGate i => exact biasChoice_tail_headGate hd _ rfl i

/-- **The final steps are forced**: for `1 ≤ s ≤ 5` every step from the strategy after `3P + s`
steps leads to the strategy after `3P + s + 1` steps, and it is a step. -/
theorem isStep_finalStrategy (hd : 2 ≤ d) {s : ℕ} (hs1 : 1 ≤ s) (hs5 : s ≤ 5) :
    IsStep (weight d) (runStrategy d (3 * passages d + s)) (fun _ => finalMean d s)
        (finalBias d s) (runStrategy d (3 * passages d + s + 1)) ∧
      ∀ choice', IsStep (weight d) (runStrategy d (3 * passages d + s)) (fun _ => finalMean d s)
        (finalBias d s) choice' → choice' = runStrategy d (3 * passages d + s + 1) := by
  have hd0 : d ≠ 0 := by omega
  obtain ⟨hones, hb', hμ0, hu, hlt⟩ := final_data hd0
  have hb0 : word (passages d + 1) 0 = false := word_passages_succ (by omega)
  have hmean := isMeanBias_finalStrategy (d := d) hs1 (by omega)
  rw [runStrategy_final hs1] at hmean ⊢
  rw [show 3 * passages d + s + 1 = 3 * passages d + (s + 1) by ring,
    runStrategy_final (by omega)]
  rcases (show s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 by omega) with rfl | rfl | rfl | rfl | rfl
  · rw [finalShape_of_le_three (by norm_num), finalShape_of_le_three (by norm_num)] at *
    simp only [finalMean, finalBias, ite_eq_left (show (1 : ℕ) ≤ 3 by norm_num)] at hmean ⊢
    exact isStep_and_forced_of_forall_biasChoice hmean
      (biasChoice_stay hd0 (by norm_num) (by norm_num) hb' hμ0 hu hlt)
      (exists_move_ne_of_lap_a hd0 rfl rfl (by norm_num) hb0)
  · rw [finalShape_of_le_three (by norm_num), finalShape_of_le_three (by norm_num)] at *
    simp only [finalMean, finalBias, ite_eq_left (show (2 : ℕ) ≤ 3 by norm_num)] at hmean ⊢
    exact isStep_and_forced_of_forall_biasChoice hmean
      (biasChoice_stay hd0 (by norm_num) (by norm_num) hb' hμ0 hu hlt)
      (exists_move_ne_of_lap_a hd0 rfl rfl (by norm_num) hb0)
  · rw [finalShape_of_le_three (by norm_num), finalShape_four] at *
    simp only [finalMean, finalBias, ite_eq_left (show (3 : ℕ) ≤ 3 by norm_num)] at hmean ⊢
    exact isStep_and_forced_of_forall_biasChoice hmean
      (biasChoice_switch hd0 hones hb' hμ0 hu hlt)
      (exists_move_ne_of_lap_a hd0 rfl rfl (by norm_num) hb0)
  · rw [finalShape_four, finalShape_five] at *
    simp only [finalMean, finalBias, ite_eq_right (show ¬(4 : ℕ) ≤ 3 by norm_num),
      ite_true] at hmean ⊢
    exact isStep_and_forced_of_forall_biasChoice hmean (biasChoice_complete hd _)
      (exists_move_ne_of_lap_a hd0 rfl rfl (by norm_num) hb0)
  · rw [finalShape_five, finalShape_six] at *
    simp only [finalMean, finalBias, ite_eq_right (show ¬(5 : ℕ) ≤ 3 by norm_num),
      ite_eq_right (show (5 : ℕ) ≠ 4 by norm_num), ite_true] at hmean ⊢
    refine isStep_and_forced_of_forall_biasChoice hmean
      (biasChoice_switchA hd _ _ fun i _ hi => word_passages hi)
      ⟨.head .a ⟨0, (show 0 < d by omega)⟩, ?_⟩
    rw [Shape.move_head_of_lap rfl, Shape.move_head_of_lap rfl,
      ite_eq_left (Or.inr (by simp only [Side.size_a]; omega)),
      ite_eq_left (Or.inr (by simp only [Side.size_a]; omega))]
    have h1 : ((cyclicSucc (⟨0, (show 0 < d by omega)⟩ : Fin (Side.a.size d))) : ℕ) = 1 := by
      rw [val_cyclicSucc, ite_eq_left (by simp only [Side.size_a]; omega)]
    rw [bitPos_a, h1, word_passages (by omega), word_passages_succ (by omega)]
    intro h
    cases h

/-- **No vertex has an improving move at the last strategy**: after `3P + 6` steps every move
has appraisal at most the bias of its source. -/
theorem not_hasBiasMove_finalStrategy (hd : 2 ≤ d) (v : Vertex d) :
    ¬HasBiasMove (graph d) (weight d) (fun _ => finalMean d 6) (finalBias d 6) v := by
  have hmean := isMeanBias_finalStrategy (d := d) (s := 6) (by norm_num) le_rfl
  rw [runStrategy_final (by norm_num), finalShape_six] at hmean
  rw [finalMean_of_four_le (by norm_num), finalBias_six] at hmean ⊢
  exact not_hasBiasMove_of_forall_biasChoice hmean
    (fun v => biasChoice_switchA hd _ _ (fun i _ hi => word_passages hi) v) v

/-- **The last strategy admits no step**: after `3P + 6` steps no vertex has a move to a target
of larger mean or an improving appraisal. -/
theorem not_isStep_finalStrategy (hd : 2 ≤ d) (choice' : (graph d).PositionalStrategy) :
    ¬IsStep (weight d) (runStrategy d (3 * passages d + 6)) (fun _ => finalMean d 6)
      (finalBias d 6) choice' :=
  not_isStep (fun _ ⟨_, _, hlt⟩ => lt_irrefl _ hlt) (not_hasBiasMove_finalStrategy hd)

end Maths.HowardGated
