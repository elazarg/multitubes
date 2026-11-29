/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.MaxAffine.HowardGatedFinal

/-!
# An exponential forced run of Howard's algorithm

This file assembles the run on the gated two-ring instance (`Maths.HowardGated.graph`): for every
`d ≥ 2`, every run of Howard's algorithm in the form of Cochet-Terrasson, Cohen, Gaubert,
McGettrick and Quadrat (`Maths.HowardIteration.IsRun`) from the start strategy
(`Maths.HowardGated.startStrategy`) follows the strategies `Maths.HowardGated.runStrategy`, and
every such run that stops has exactly `6 · 2^d + 3` steps, whatever choices the rule leaves open
and whatever normalization of the bias it uses
(`Maths.HowardGated.eq_runStrategy_of_isRun`, `Maths.HowardGated.length_eq_of_isRun`).  The graph
has `55d` vertices and `154d` moves, so the number of steps is exponential in the size of the
instance.

**The run.**  The mean–bias pairs of the run (`Maths.HowardGated.runMean`,
`Maths.HowardGated.runBias`) are those of the passages after `3n`, `3n + 1` and `3n + 2` steps,
`n < P = 2^(d+1) - 1`, and of the final phase after `3P + s` steps.  Every strategy of the run
has closed walks of distinct means, every step from it leads to the next strategy, and the last
strategy admits no step (`Maths.HowardGated.isStep_run`,
`Maths.HowardGated.not_isStep_runStrategy_runLength`).  Each bias is normalized to `0` at the
selected root of block `0` of a ring holding a closed lap, so it is inherited on every closed walk
that a step keeps (`Maths.HowardGated.inheritsBias_run`), and the strategies with these pairs form
a run (`Maths.HowardGated.isRun_runStrategy`).  By `Maths.HowardIteration.IsRun.eq_of_forced`
every run from the start strategy follows it.

## Main definitions

* `Maths.HowardGated.runMean`, `Maths.HowardGated.runBias`: the mean–bias pairs of the run.

## Main results

* `Maths.HowardGated.isRun_runStrategy`: **the strategies of the run form a run of
  `6 · 2^d + 3` steps from the start strategy**, and
  `Maths.HowardGated.not_isStep_runStrategy_runLength`: its last strategy admits no step.
* `Maths.HowardGated.exists_isRun_stops`: a run of `6 · 2^d + 3` steps from the start strategy
  that stops.
* `Maths.HowardGated.eq_runStrategy_of_isRun`: **every run from the start strategy follows it**.
* `Maths.HowardGated.length_eq_of_isRun`: **every run from the start strategy that stops has
  exactly `6 · 2^d + 3` steps**.

## References

* J. Cochet-Terrasson, G. Cohen, S. Gaubert, M. McGettrick and J.-P. Quadrat, *Numerical
  computation of spectral elements in max-plus algebra*, IFAC Conference on System Structure and
  Control, Nantes, 1998.
* H. Zhong and Y. Ye, *Policy Iteration Is Not Polynomial for Deterministic Markov Decision
  Processes*, Section 5.

## Tags

Howard's algorithm, policy iteration, max-plus, lower bound, exponential run, forced run, binary
counter
-/

@[expose] public section

noncomputable section

namespace Maths.HowardGated

open Finset Function EdgeGraph EdgeGraph.PositionalStrategy HowardIteration

variable {d : ℕ}

/-! ### The mean–bias pairs of the run -/

variable (d) in
/-- The mean of the run after `t` steps. -/
def runMean (t : ℕ) : Vertex d → ℝ :=
  if t < 3 * passages d then
    if t % 3 = 2 then passMean d (t / 3) else fun _ => baseMean d (t / 3)
  else if t = 3 * passages d then fun _ => baseMean d (passages d)
  else fun _ => finalMean d (t - 3 * passages d)

variable (d) in
/-- The bias of the run after `t` steps. -/
def runBias (t : ℕ) : Vertex d → ℝ :=
  if t < 3 * passages d then
    if t % 3 = 0 then baseBias d (t / 3)
    else if t % 3 = 1 then passBias d (t / 3) else passBias' d (t / 3)
  else if t = 3 * passages d then baseBias d (passages d)
  else finalBias d (t - 3 * passages d)

/-- The mean of the run after `3n` steps. -/
theorem runMean_three_mul {n : ℕ} (hn : n ≤ passages d) :
    runMean d (3 * n) = fun _ => baseMean d n := by
  rcases Nat.lt_or_ge n (passages d) with h | h
  · rw [runMean, ite_eq_left (by omega), ite_eq_right (by omega),
      Nat.mul_div_cancel_left n (by norm_num)]
  · obtain rfl : n = passages d := by omega
    rw [runMean, ite_eq_right (by omega), ite_eq_left rfl]

/-- The bias of the run after `3n` steps. -/
theorem runBias_three_mul {n : ℕ} (hn : n ≤ passages d) : runBias d (3 * n) = baseBias d n := by
  rcases Nat.lt_or_ge n (passages d) with h | h
  · rw [runBias, ite_eq_left (by omega), ite_eq_left (by omega),
      Nat.mul_div_cancel_left n (by norm_num)]
  · obtain rfl : n = passages d := by omega
    rw [runBias, ite_eq_right (by omega), ite_eq_left rfl]

/-- The mean of the run after `3n + 1` steps. -/
theorem runMean_three_mul_add_one {n : ℕ} (hn : n < passages d) :
    runMean d (3 * n + 1) = fun _ => baseMean d n := by
  rw [runMean, ite_eq_left (by omega), ite_eq_right (by omega),
    show (3 * n + 1) / 3 = n by omega]

/-- The bias of the run after `3n + 1` steps. -/
theorem runBias_three_mul_add_one {n : ℕ} (hn : n < passages d) :
    runBias d (3 * n + 1) = passBias d n := by
  rw [runBias, ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    show (3 * n + 1) / 3 = n by omega]

/-- The mean of the run after `3n + 2` steps. -/
theorem runMean_three_mul_add_two {n : ℕ} (hn : n < passages d) :
    runMean d (3 * n + 2) = passMean d n := by
  rw [runMean, ite_eq_left (by omega), ite_eq_left (by omega),
    show (3 * n + 2) / 3 = n by omega]

/-- The bias of the run after `3n + 2` steps. -/
theorem runBias_three_mul_add_two {n : ℕ} (hn : n < passages d) :
    runBias d (3 * n + 2) = passBias' d n := by
  rw [runBias, ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    show (3 * n + 2) / 3 = n by omega]

/-- The mean of the run after `3P + s` steps, `s ≥ 1`. -/
theorem runMean_final {s : ℕ} (hs : 1 ≤ s) :
    runMean d (3 * passages d + s) = fun _ => finalMean d s := by
  rw [runMean, ite_eq_right (by omega), ite_eq_right (by omega),
    show 3 * passages d + s - 3 * passages d = s by omega]

/-- The bias of the run after `3P + s` steps, `s ≥ 1`. -/
theorem runBias_final {s : ℕ} (hs : 1 ≤ s) :
    runBias d (3 * passages d + s) = finalBias d s := by
  rw [runBias, ite_eq_right (by omega), ite_eq_right (by omega),
    show 3 * passages d + s - 3 * passages d = s by omega]

private theorem cases_run {P t : ℕ} (ht : t ≤ 3 * P + 6) :
    (∃ n < P, t = 3 * n) ∨ (∃ n < P, t = 3 * n + 1) ∨ (∃ n < P, t = 3 * n + 2) ∨
      t = 3 * P ∨ ∃ s, 1 ≤ s ∧ s ≤ 6 ∧ t = 3 * P + s := by
  rcases Nat.lt_or_ge t (3 * P) with h | h
  · rcases (show t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 by omega) with h0 | h0 | h0
    · exact Or.inl ⟨t / 3, by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨t / 3, by omega, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨t / 3, by omega, by omega⟩))
  · rcases Nat.eq_or_lt_of_le h with h' | h'
    · exact Or.inr (Or.inr (Or.inr (Or.inl h'.symm)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨t - 3 * P, by omega, by omega, by omega⟩)))

/-- **The mean–bias pairs of the run.** -/
theorem isMeanBias_run {t : ℕ} (ht : t ≤ runLength d) :
    IsMeanBias (weight d) (runStrategy d t) (runMean d t) (runBias d t) := by
  rcases cases_run (P := passages d) (t := t) (by unfold runLength at ht; omega) with
    ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ | rfl | ⟨s, hs1, hs6, rfl⟩
  · rw [runMean_three_mul hn.le, runBias_three_mul hn.le]
    exact isMeanBias_runStrategy hn.le
  · rw [runMean_three_mul_add_one hn, runBias_three_mul_add_one hn]
    exact isMeanBias_runStrategy_three_mul_add_one hn
  · rw [runMean_three_mul_add_two hn, runBias_three_mul_add_two hn]
    exact isMeanBias_runStrategy_three_mul_add_two hn
  · rw [runMean_three_mul le_rfl, runBias_three_mul le_rfl]
    exact isMeanBias_runStrategy le_rfl
  · rw [runMean_final hs1, runBias_final hs1]
    exact isMeanBias_finalStrategy hs1 hs6

/-- **The closed walks of every strategy of the run have distinct means.** -/
theorem hasDistinctCycleMeans_run (hd : d ≠ 0) {t : ℕ} (ht : t ≤ runLength d) :
    HasDistinctCycleMeans (weight d) (runStrategy d t) := by
  rcases cases_run (P := passages d) (t := t) (by unfold runLength at ht; omega) with
    ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ | rfl | ⟨s, hs1, hs6, rfl⟩
  · exact hasDistinctCycleMeans_runStrategy hn.le
  · exact hasDistinctCycleMeans_runStrategy_three_mul_add_one hn
  · exact hasDistinctCycleMeans_runStrategy_three_mul_add_two hd hn
  · exact hasDistinctCycleMeans_runStrategy le_rfl
  · exact hasDistinctCycleMeans_finalStrategy hd hs1 hs6

/-! ### The steps of the run -/

/-- **Every step of the run is forced**: for `d ≥ 2` and `t < 6 · 2^d + 3`, the strategy after
`t + 1` steps is a step from the strategy after `t` steps, and every step from it leads to it. -/
theorem isStep_run (hd : 2 ≤ d) {t : ℕ} (ht : t < runLength d) :
    IsStep (weight d) (runStrategy d t) (runMean d t) (runBias d t) (runStrategy d (t + 1)) ∧
      ∀ choice', IsStep (weight d) (runStrategy d t) (runMean d t) (runBias d t) choice' →
        choice' = runStrategy d (t + 1) := by
  have hd0 : d ≠ 0 := by omega
  rcases cases_run (P := passages d) (t := t) (by unfold runLength at ht; omega) with
    ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ | rfl | ⟨s, hs1, hs6, rfl⟩
  · rw [runMean_three_mul hn.le, runBias_three_mul hn.le]
    exact isStep_runStrategy_three_mul hd0 hn
  · rw [runMean_three_mul_add_one hn, runBias_three_mul_add_one hn]
    exact isStep_runStrategy_three_mul_add_one hd0 hn
  · rw [runMean_three_mul_add_two hn, runBias_three_mul_add_two hn]
    exact isStep_runStrategy_three_mul_add_two hd0 hn
  · rw [runMean_three_mul le_rfl, runBias_three_mul le_rfl]
    exact isStep_runStrategy_passages hd0
  · have hs5 : s ≤ 5 := by unfold runLength at ht; omega
    rw [runMean_final hs1, runBias_final hs1]
    exact isStep_finalStrategy hd hs1 hs5

/-- **The last strategy of the run admits no step.** -/
theorem not_isStep_runStrategy_runLength (hd : 2 ≤ d) (choice' : (graph d).PositionalStrategy) :
    ¬IsStep (weight d) (runStrategy d (runLength d)) (runMean d (runLength d))
      (runBias d (runLength d)) choice' := by
  rw [runLength, runMean_final (by norm_num), runBias_final (by norm_num)]
  exact not_isStep_finalStrategy hd choice'

/-! ### Inherited biases -/

/-- A new bias is inherited when it agrees with the old one at a vertex that the play of the new
strategy reaches from every closed walk the step keeps. -/
theorem inheritsBias_of_reach {choice choice' : (graph d).PositionalStrategy}
    {mean bias mean' bias' : Vertex d → ℝ} (h : IsMeanBias (weight d) choice mean bias)
    (h' : IsMeanBias (weight d) choice' mean' bias') (w : Vertex d) (hw : bias' w = bias w)
    (hreach : ∀ v ∈ periodicPts choice'.next,
      (∀ k, choice' (choice'.next^[k] v) = choice (choice'.next^[k] v)) →
        ∃ m, choice'.next^[m] v = w) :
    InheritsBias choice choice' bias bias' :=
  inheritsBias_of_exists h h' fun v hv hagree => by
    obtain ⟨m, hm⟩ := hreach v hv hagree
    exact ⟨m, by rw [hm, hw]⟩

/-- The selected root of block `0` of a lap has bias `0`. -/
theorem lapLane_root (r : Side) (b : ℕ → Bool) (s : ℕ) :
    lapLane d r b s 0 (b (bitPos d r 0)) 0 = 0 := by
  simp [lapLane, laneBias, lapRoot]

/-- The selected root of block `0` of a lap has bias `0`, written with its lane. -/
theorem lapLane_root_of {r : Side} {b : ℕ → Bool} {s : ℕ} {q : Bool}
    (hq : b (bitPos d r 0) = q) : lapLane d r b s 0 q 0 = 0 := by
  rw [← hq]
  exact lapLane_root r b s

/-- The root of lane one of `B_0` has bias `0` at the end of the run. -/
theorem tailLane_root (hd : d ≠ 0) : tailLane d 0 true 0 = 0 := by
  rw [tailLane_zero_of_lt (by omega), lastReward_b_true_of_lt (by omega)]
  simp

/-- **Every bias of the run is inherited** on the closed walks its step keeps. -/
theorem inheritsBias_run (hd : 2 ≤ d) {t : ℕ} (ht : t < runLength d) :
    InheritsBias (runStrategy d t) (runStrategy d (t + 1)) (runBias d t) (runBias d (t + 1)) := by
  have hd0 : d ≠ 0 := by omega
  have h0a : 0 < Side.a.size d := Nat.pos_of_ne_zero hd0
  have h0b : 0 < Side.b.size d := by simp only [Side.size_b]; omega
  have hmean := isMeanBias_run (d := d) (t := t) ht.le
  have hmean' := isMeanBias_run (d := d) (t := t + 1) ht
  rcases cases_run (P := passages d) (t := t) (by unfold runLength at ht; omega) with
    ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ | rfl | ⟨s, hs1, hs6, rfl⟩
  · -- after `3n` steps
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · have hA : activeSide n = .a := by rw [activeSide, ite_eq_left he]
      refine inheritsBias_of_reach hmean hmean' (.lane .a ⟨0, h0a⟩ (word n (bitPos d .a 0)) 0)
        ?_ fun v hv _ => ?_
      · rw [runBias_three_mul_add_one hn, runBias_three_mul hn.le, passBias, ite_eq_left he,
          baseBias, hA]
        simp only [openBiasB, lapBias, lapBiasA, Fin.val_zero, lapLane_root]
      · rw [runStrategy_three_mul_add_one_of_even hn he] at hv ⊢
        exact exists_iterate_next_eq_of rfl (mem_periodicPts_openB_iff.1 hv) ⟨rfl, rfl⟩
    · have hB : activeSide n = .b := by rw [activeSide, ite_eq_right (by omega)]
      refine inheritsBias_of_reach hmean hmean' (.lane .b ⟨0, h0b⟩ (word n (bitPos d .b 0)) 0)
        ?_ fun v hv _ => ?_
      · rw [runBias_three_mul_add_one hn, runBias_three_mul hn.le, passBias,
          ite_eq_right (by omega), baseBias, hB]
        simp only [openBiasA, lapBias, lapBiasB, Fin.val_zero, lapLane_root]
      · rw [runStrategy_three_mul_add_one_of_odd hn ho] at hv ⊢
        exact exists_iterate_next_eq_of rfl (mem_periodicPts_openA_iff.1 hv) ⟨rfl, rfl⟩
  · -- after `3n + 1` steps
    rw [show 3 * n + 1 + 1 = 3 * n + 2 from rfl] at hmean' ⊢
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · refine inheritsBias_of_reach hmean hmean' (.lane .a ⟨0, h0a⟩ (word n (bitPos d .a 0)) 0)
        ?_ fun v hv hagree => ?_
      · rw [runBias_three_mul_add_two hn, runBias_three_mul_add_one hn, passBias, passBias',
          ite_eq_left he, ite_eq_left he]
        simp only [openBiasB, twoLapBias, Fin.val_zero, lapLane_root]
      · have hv0 := mem_periodicPts_of_agree hagree hv
        rw [runStrategy_three_mul_add_one_of_even hn he] at hv0
        obtain ⟨m, hm⟩ := exists_iterate_next_eq_of (σ := pairShape (word n)
          (baseSuffix n + 1) true (word n) 1 false .opening) rfl
          (mem_periodicPts_openB_iff.1 hv0)
          (show OnLap d .a (word n) (.lane .a ⟨0, h0a⟩ (word n (bitPos d .a 0)) 0) from
            ⟨rfl, rfl⟩)
        refine ⟨m, ?_⟩
        rw [← iterate_next_eq_of_agree hagree m, runStrategy_three_mul_add_one_of_even hn he]
        exact hm
    · refine inheritsBias_of_reach hmean hmean' (.lane .b ⟨0, h0b⟩ (word n (bitPos d .b 0)) 0)
        ?_ fun v hv hagree => ?_
      · rw [runBias_three_mul_add_two hn, runBias_three_mul_add_one hn, passBias, passBias',
          ite_eq_right (by omega), ite_eq_right (by omega)]
        simp only [openBiasA, twoLapBias, Fin.val_zero, lapLane_root]
      · have hv0 := mem_periodicPts_of_agree hagree hv
        rw [runStrategy_three_mul_add_one_of_odd hn ho] at hv0
        obtain ⟨m, hm⟩ := exists_iterate_next_eq_of (σ := pairShape (word (n + 1)) 1 false
          (word n) 3 true (.ofWord (word n))) rfl (mem_periodicPts_openA_iff.1 hv0)
          (show OnLap d .b (word n) (.lane .b ⟨0, h0b⟩ (word n (bitPos d .b 0)) 0) from
            ⟨rfl, rfl⟩)
        refine ⟨m, ?_⟩
        rw [← iterate_next_eq_of_agree hagree m, runStrategy_three_mul_add_one_of_odd hn ho]
        exact hm
  · -- after `3n + 2` steps
    rw [show 3 * n + 2 + 1 = 3 * (n + 1) from by ring] at hmean' ⊢
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · have hB : activeSide (n + 1) = .b := by rw [activeSide, ite_eq_right (by omega)]
      refine inheritsBias_of_reach hmean hmean'
        (.lane .b ⟨0, h0b⟩ (word (n + 1) (bitPos d .b 0)) 0) ?_ fun v hv _ => ?_
      · rw [runBias_three_mul (by omega), runBias_three_mul_add_two hn, passBias',
          ite_eq_left he, baseBias, hB]
        simp only [lapBias, lapBiasB, twoLapBias, Fin.val_zero, word_succ_of_even he,
          lapLane_root]
      · rw [runStrategy_three_mul (by omega), hB] at hv ⊢
        exact exists_iterate_next_eq_of rfl (mem_periodicPts_lapShape_iff.1 hv) ⟨rfl, rfl⟩
    · have hA : activeSide (n + 1) = .a := by rw [activeSide, ite_eq_left (by omega)]
      refine inheritsBias_of_reach hmean hmean'
        (.lane .a ⟨0, h0a⟩ (word (n + 1) (bitPos d .a 0)) 0) ?_ fun v hv _ => ?_
      · rw [runBias_three_mul (by omega), runBias_three_mul_add_two hn, passBias',
          ite_eq_right (by omega), baseBias, hA]
        simp only [lapBias, lapBiasA, twoLapBias, Fin.val_zero, lapLane_root]
      · rw [runStrategy_three_mul (by omega), hA] at hv ⊢
        exact exists_iterate_next_eq_of rfl (mem_periodicPts_lapShape_iff.1 hv) ⟨rfl, rfl⟩
  · -- after `3P` steps
    have hB : activeSide (passages d) = .b := by
      rw [activeSide, ite_eq_right (by have := passages_odd (d := d); omega)]
    have hroot : word (passages d) (bitPos d .b 0) = true :=
      word_passages (bitPos_b_lt (by omega))
    refine inheritsBias_of_reach hmean hmean' (.lane .b ⟨0, h0b⟩ true 0) ?_ fun v hv _ => ?_
    · rw [runBias_final le_rfl, runBias_three_mul le_rfl, finalBias, ite_eq_left (by norm_num),
        baseBias, hB]
      simp only [openBiasA, lapBias, lapBiasB, Fin.val_zero, lapLane_root_of hroot]
    · rw [runStrategy_final le_rfl, finalShape_of_le_three (by norm_num)] at hv ⊢
      exact exists_iterate_next_eq_of rfl (mem_periodicPts_openA_iff.1 hv)
        (show OnLap d .b (word (passages d)) (.lane .b ⟨0, h0b⟩ true 0) from ⟨rfl, hroot.symm⟩)
  · -- after `3P + s` steps
    have hs5 : s ≤ 5 := by unfold runLength at ht; omega
    have hroot : word (passages d) (bitPos d .b 0) = true :=
      word_passages (bitPos_b_lt (by omega))
    rw [show 3 * passages d + s + 1 = 3 * passages d + (s + 1) by ring] at hmean' ⊢
    refine inheritsBias_of_reach hmean hmean' (.lane .b ⟨0, h0b⟩ true 0) ?_ fun v hv _ => ?_
    · rw [runBias_final hs1, runBias_final (by omega)]
      rcases (show s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 by omega) with
        rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reduceAdd]
      · rw [finalBias_of_le_three (by norm_num), finalBias_of_le_three (by norm_num)]
        simp only [openBiasA, Fin.val_zero, lapLane_root_of hroot]
      · rw [finalBias_of_le_three (by norm_num), finalBias_of_le_three (by norm_num)]
        simp only [openBiasA, Fin.val_zero, lapLane_root_of hroot]
      · rw [finalBias_four, finalBias_of_le_three le_rfl]
        simp only [openBiasA, tailBias, Fin.val_zero, lapLane_root_of hroot, tailLane_root hd0]
      · rw [finalBias_five, finalBias_four]
        simp only [tailBias]
      · rw [finalBias_six, finalBias_five]
        simp only [tailBias]
    · rw [runStrategy_final (by omega)] at hv ⊢
      by_cases h3 : s + 1 ≤ 3
      · rw [finalShape_of_le_three h3] at hv ⊢
        exact exists_iterate_next_eq_of rfl (mem_periodicPts_openA_iff.1 hv)
          (show OnLap d .b (word (passages d)) (.lane .b ⟨0, h0b⟩ true 0) from ⟨rfl, hroot.symm⟩)
      · rcases (show s + 1 = 4 ∨ s + 1 = 5 ∨ s + 1 = 6 by omega) with h | h | h <;>
          rw [h] at hv ⊢
        · rw [finalShape_four]
          exact exists_iterate_tail_eq hd0 v
        · rw [finalShape_five]
          exact exists_iterate_tail_eq hd0 v
        · rw [finalShape_six]
          exact exists_iterate_tail_eq hd0 v

/-! ### The theorem -/

/-- **The strategies of the run form a run** of `6 · 2^d + 3` steps from the start strategy, for
`d ≥ 2`. -/
theorem isRun_runStrategy (hd : 2 ≤ d) :
    IsRun (weight d) (runStrategy d) (runMean d) (runBias d) (6 * 2 ^ d + 3) := by
  rw [← runLength_eq]
  exact ⟨fun t ht => isMeanBias_run ht, fun t ht => (isStep_run hd ht).1,
    fun t ht => inheritsBias_run hd ht⟩

/-- **A run that stops after `6 · 2^d + 3` steps**: for `d ≥ 2` there is a run of `6 · 2^d + 3`
steps from the start strategy whose last strategy admits no step. -/
theorem exists_isRun_stops (hd : 2 ≤ d) :
    ∃ (choice : ℕ → (graph d).PositionalStrategy) (mean bias : ℕ → Vertex d → ℝ),
      IsRun (weight d) choice mean bias (6 * 2 ^ d + 3) ∧ choice 0 = startStrategy d ∧
        ∀ choice', ¬IsStep (weight d) (choice (6 * 2 ^ d + 3)) (mean (6 * 2 ^ d + 3))
          (bias (6 * 2 ^ d + 3)) choice' :=
  ⟨runStrategy d, runMean d, runBias d, isRun_runStrategy hd, runStrategy_zero, by
    rw [← runLength_eq]
    exact not_isStep_runStrategy_runLength hd⟩

/-- **Every run from the start strategy follows the run** `runStrategy`, for `d ≥ 2`: it has at
most `6 · 2^d + 3` steps and its strategies are those of `runStrategy`, whatever choices the rule
leaves open and whatever mean–bias pairs it uses. -/
theorem eq_runStrategy_of_isRun (hd : 2 ≤ d) {choice : ℕ → (graph d).PositionalStrategy}
    {mean bias : ℕ → Vertex d → ℝ} {n : ℕ} (hrun : IsRun (weight d) choice mean bias n)
    (hstart : choice 0 = startStrategy d) :
    n ≤ 6 * 2 ^ d + 3 ∧ ∀ t ≤ n, choice t = runStrategy d t := by
  rw [← runLength_eq]
  exact hrun.eq_of_forced (fun t ht => isMeanBias_run ht)
    (fun t ht => hasDistinctCycleMeans_run (by omega) ht) (fun t ht => (isStep_run hd ht).2)
    (not_isStep_runStrategy_runLength hd) (hstart.trans runStrategy_zero.symm)

/-- **Theorem G: an exponential forced run.**  For `d ≥ 2`, every run of Howard's algorithm from
the start strategy of the gated two-ring instance whose last strategy admits no step has exactly
`6 · 2^d + 3` steps, whatever choices the rule leaves open and whatever normalization of the bias
it uses. -/
theorem length_eq_of_isRun (hd : 2 ≤ d) {choice : ℕ → (graph d).PositionalStrategy}
    {mean bias : ℕ → Vertex d → ℝ} {n : ℕ} (hrun : IsRun (weight d) choice mean bias n)
    (hstart : choice 0 = startStrategy d)
    (hlast : ∀ choice', ¬IsStep (weight d) (choice n) (mean n) (bias n) choice') :
    n = 6 * 2 ^ d + 3 := by
  rw [← runLength_eq]
  exact hrun.length_eq_of_forced (fun t ht => isMeanBias_run ht)
    (fun t ht => hasDistinctCycleMeans_run (by omega) ht) (fun t ht => (isStep_run hd ht).1)
    (fun t ht => (isStep_run hd ht).2) (not_isStep_runStrategy_runLength hd)
    (hstart.trans runStrategy_zero.symm) hlast

end Maths.HowardGated
