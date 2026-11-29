/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.StrategyIteration.HowardGatedLexTail

/-!
# An exponential forced run of the lexicographic rule

This file assembles the run of the lexicographic rule (`Maths.HowardIteration.IsLexStep`) on the
gated two-ring instance (`Maths.HowardGated.graph`): for every `d ≥ 2`, every run of the
lexicographic rule (`Maths.HowardIteration.IsLexRun`) from the start strategy
(`Maths.HowardGated.startStrategy`) follows the strategies of `Maths.HowardGated.lexRunData`, and
every such run that stops has exactly `6 · 2^d + 3` steps, whatever choices the rule leaves open
and whatever mean–bias pairs it uses (`Maths.HowardGated.eq_lexRunData_of_isLexRun`,
`Maths.HowardGated.length_eq_of_isLexRun`).  At every step every vertex that switches has exactly
one maximizing move (`Maths.HowardGated.isStrictLexMax_of_isLexRun`).

**The run.**  Write `P = 2^(d+1) - 1`.  The strategies after `3n`, `3n + 1` and `3n + 2` steps,
`n < P`, are those of the passages (`Maths.HowardGated.lexBaseShape`,
`Maths.HowardGated.lexPassageShape`), and after `3P` steps the strategy is
`Maths.HowardGated.lexBaseShape d P`.  The final phase visits `Maths.HowardGated.lexFinalShape`
after `3P + s` steps for `1 ≤ s ≤ 3`, `Maths.HowardGated.lexExceptStrategy` after `3P + 4` steps,
and the last two strategies of the two-case rule (`Maths.HowardGated.finalShape`).  Each comes
with a mean–bias pair and has closed walks of distinct means, each step is a forced lexicographic
step with a lexicographic choice at every vertex (`Maths.HowardGated.isLexChoice_lexRun`,
`Maths.HowardGated.isLexStep_lexRun`), and the last strategy admits no lexicographic step
(`Maths.HowardGated.not_isLexStep_lexRun_runLength`).  The run has
`3 (2^(d+1) - 1) + 6 = 6 · 2^d + 3` steps, as many as the run of the two-case rule
(`Maths.HowardGated.runLength`), although the two runs differ.

## Main definitions

* `Maths.HowardGated.lexRunData`: the strategies of the run and their mean–bias pairs.

## Main results

* `Maths.HowardGated.lexRunData_zero`: the run starts at the start strategy.
* `Maths.HowardGated.isMeanBias_lexRun`, `Maths.HowardGated.hasDistinctCycleMeans_lexRun`: the
  mean–bias pairs and closed walks of the run.
* `Maths.HowardGated.isLexChoice_lexRun`, `Maths.HowardGated.isLexStep_lexRun`,
  `Maths.HowardGated.not_isLexStep_lexRun_runLength`: **every step is forced and the last strategy
  is stable**.
* `Maths.HowardGated.isLexRun_lexRun`: the strategies form a run of `6 · 2^d + 3` steps.
* `Maths.HowardGated.eq_lexRunData_of_isLexRun`, `Maths.HowardGated.length_eq_of_isLexRun`:
  **every run of the lexicographic rule from the start strategy follows it, and every such run
  that stops has exactly `6 · 2^d + 3` steps**.
* `Maths.HowardGated.isStrictLexMax_of_isLexRun`: **every switching vertex has a unique maximizing
  move**.

## Tags

Howard's algorithm, policy iteration, lexicographic rule, lower bound, exponential run, forced run
-/

@[expose] public section

noncomputable section

namespace Maths.HowardGated

open Function EdgeGraph EdgeGraph.PositionalStrategy HowardIteration

variable {d : ℕ}

variable (d) in
/-- The strategy of the lexicographic run after `t` steps, with its mean and its bias. -/
def lexRunData (t : ℕ) : (graph d).PositionalStrategy × (Vertex d → ℝ) × (Vertex d → ℝ) :=
  if t % 3 = 0 ∧ t ≤ 3 * passages d then
    ((lexBaseShape d (t / 3)).strategy, fun _ => baseMean d (t / 3), lexBaseBias d (t / 3))
  else if t < 3 * passages d then
    if t % 3 = 1 then
      ((lexPassageShape d (t / 3) 1).strategy, fun _ => baseMean d (t / 3), lexPassBias d (t / 3))
    else ((lexPassageShape d (t / 3) 2).strategy, passMean d (t / 3), lexPassBias' d (t / 3))
  else if t ≤ 3 * passages d + 3 then
    ((lexFinalShape d (t - 3 * passages d)).strategy, fun _ => lexFinalMean d (t - 3 * passages d),
      lexFinalBias d (t - 3 * passages d))
  else if h : t = 3 * passages d + 4 ∧ 0 < d then
    (lexExceptStrategy d ⟨d - 1, by simp only [Side.size_a]; omega⟩, fun _ => tailMean d,
      lexExceptBias d ⟨d - 1, by simp only [Side.size_a]; omega⟩)
  else
    ((finalShape d (t - 3 * passages d)).strategy, fun _ => finalMean d (t - 3 * passages d),
      finalBias d (t - 3 * passages d))

/-! ### The run by position -/

/-- After `3n` steps, `n ≤ 2^(d+1) - 1`. -/
theorem lexRunData_three_mul {n : ℕ} (hn : n ≤ passages d) :
    lexRunData d (3 * n) =
      ((lexBaseShape d n).strategy, fun _ => baseMean d n, lexBaseBias d n) := by
  rw [lexRunData, ite_eq_left ⟨by omega, by omega⟩, show 3 * n / 3 = n by omega]

/-- After `3n + 1` steps, `n < 2^(d+1) - 1`. -/
theorem lexRunData_three_mul_add_one {n : ℕ} (hn : n < passages d) :
    lexRunData d (3 * n + 1) =
      ((lexPassageShape d n 1).strategy, fun _ => baseMean d n, lexPassBias d n) := by
  rw [lexRunData, ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
    show (3 * n + 1) / 3 = n by omega]

/-- After `3n + 2` steps, `n < 2^(d+1) - 1`. -/
theorem lexRunData_three_mul_add_two {n : ℕ} (hn : n < passages d) :
    lexRunData d (3 * n + 2) =
      ((lexPassageShape d n 2).strategy, passMean d n, lexPassBias' d n) := by
  rw [lexRunData, ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
    show (3 * n + 2) / 3 = n by omega]

/-- After `3P + s` steps, `1 ≤ s ≤ 3`. -/
theorem lexRunData_final {s : ℕ} (hs1 : 1 ≤ s) (hs3 : s ≤ 3) :
    lexRunData d (3 * passages d + s) =
      ((lexFinalShape d s).strategy, fun _ => lexFinalMean d s, lexFinalBias d s) := by
  rw [lexRunData, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    show 3 * passages d + s - 3 * passages d = s by omega]

/-- After `3P + 4` steps. -/
theorem lexRunData_four (hd : d ≠ 0) :
    lexRunData d (3 * passages d + 4) =
      (lexExceptStrategy d ⟨d - 1, by simp only [Side.size_a]; omega⟩, fun _ => tailMean d,
        lexExceptBias d ⟨d - 1, by simp only [Side.size_a]; omega⟩) := by
  rw [lexRunData, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    dite_eq_left ⟨rfl, Nat.pos_of_ne_zero hd⟩]

/-- After `3P + s` steps, `s ≥ 5`. -/
theorem lexRunData_tail {s : ℕ} (hs : 5 ≤ s) :
    lexRunData d (3 * passages d + s) =
      ((finalShape d s).strategy, fun _ => finalMean d s, finalBias d s) := by
  rw [lexRunData, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    dite_eq_right (by omega), show 3 * passages d + s - 3 * passages d = s by omega]

/-- **The run starts at the start strategy.** -/
theorem lexRunData_zero : (lexRunData d 0).1 = startStrategy d := by
  rw [show (0 : ℕ) = 3 * 0 from rfl, lexRunData_three_mul (Nat.zero_le _), ← runStrategy_zero,
    runStrategy, show (0 : ℕ) = 3 * 0 from rfl, runShape_three_mul (Nat.zero_le _)]
  rfl

/-- The positions of the run: a passage, the strategy after `3P` steps, or the final phase. -/
theorem lexRun_cases (t : ℕ) :
    (∃ n, n ≤ passages d ∧ t = 3 * n) ∨ (∃ n, n < passages d ∧ t = 3 * n + 1) ∨
      (∃ n, n < passages d ∧ t = 3 * n + 2) ∨ ∃ s, 1 ≤ s ∧ t = 3 * passages d + s := by
  rcases Nat.lt_or_ge t (3 * passages d + 1) with h | h
  · rcases (show t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 by omega) with h3 | h3 | h3
    · exact Or.inl ⟨t / 3, by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨t / 3, by omega, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨t / 3, by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨t - 3 * passages d, by omega, by omega⟩))

/-! ### Mean–bias pairs, closed walks and steps -/

/-- **The mean–bias pairs of the run.** -/
theorem isMeanBias_lexRun (hd : d ≠ 0) {t : ℕ} (ht : t ≤ runLength d) :
    IsMeanBias (weight d) (lexRunData d t).1 (lexRunData d t).2.1 (lexRunData d t).2.2 := by
  rcases lexRun_cases (d := d) t with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨s, hs, rfl⟩
  · rw [lexRunData_three_mul hn]
    exact isMeanBias_lexBaseShape n
  · rw [lexRunData_three_mul_add_one hn]
    exact isMeanBias_lexPassageShape_one n
  · rw [lexRunData_three_mul_add_two hn]
    exact isMeanBias_lexPassageShape_two n
  · have hs6 : s ≤ 6 := by simp only [runLength] at ht; omega
    rcases (show s ≤ 3 ∨ s = 4 ∨ 5 ≤ s by omega) with h | rfl | h
    · rw [lexRunData_final hs h]
      exact isMeanBias_lexFinalShape s
    · rw [lexRunData_four hd]
      exact isMeanBias_lexExcept _
    · rw [lexRunData_tail h, ← runStrategy_final hs]
      exact isMeanBias_finalStrategy hs hs6

/-- **The closed walks of every strategy of the run have distinct means.** -/
theorem hasDistinctCycleMeans_lexRun (hd : d ≠ 0) {t : ℕ} (ht : t ≤ runLength d) :
    HasDistinctCycleMeans (weight d) (lexRunData d t).1 := by
  rcases lexRun_cases (d := d) t with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨s, hs, rfl⟩
  · rw [lexRunData_three_mul hn]
    exact hasDistinctCycleMeans_lexBaseShape n
  · rw [lexRunData_three_mul_add_one hn]
    exact hasDistinctCycleMeans_lexPassageShape_one n
  · rw [lexRunData_three_mul_add_two hn]
    exact hasDistinctCycleMeans_lexPassageShape_two hd hn
  · have hs6 : s ≤ 6 := by simp only [runLength] at ht; omega
    rcases (show s ≤ 3 ∨ s = 4 ∨ 5 ≤ s by omega) with h | rfl | h
    · rw [lexRunData_final hs h]
      exact hasDistinctCycleMeans_lexFinalShape hd
    · rw [lexRunData_four hd]
      exact hasDistinctCycleMeans_lexExcept hd _
    · rw [lexRunData_tail h, ← runStrategy_final hs]
      exact hasDistinctCycleMeans_finalStrategy hd hs hs6

/-- **Every step of the run, vertex by vertex**: the move of the next strategy is a lexicographic
choice at every vertex. -/
theorem isLexChoice_lexRun (hd : 2 ≤ d) {t : ℕ} (ht : t < runLength d) (v : Vertex d) :
    IsLexChoice (weight d) (lexRunData d t).2.1 (lexRunData d t).2.2 (lexRunData d t).1
      (lexRunData d (t + 1)).1 v := by
  have hd0 : d ≠ 0 := by omega
  rcases lexRun_cases (d := d) t with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨s, hs, rfl⟩
  · rw [lexRunData_three_mul hn]
    rcases Nat.lt_or_ge n (passages d) with hlt | hge
    · rw [lexRunData_three_mul_add_one hlt]
      exact isLexChoice_lexBaseShape hd0 hn v
    · obtain rfl : n = passages d := by omega
      rw [lexRunData_final le_rfl (by norm_num), lexFinalShape_one]
      exact isLexChoice_lexBaseShape hd0 hn v
  · rw [lexRunData_three_mul_add_one hn, show 3 * n + 1 + 1 = 3 * n + 2 by ring,
      lexRunData_three_mul_add_two hn]
    exact isLexChoice_lexPassageShape_one hd0 hn v
  · rw [lexRunData_three_mul_add_two hn, show 3 * n + 2 + 1 = 3 * (n + 1) by ring,
      lexRunData_three_mul (by omega)]
    exact isLexChoice_lexPassageShape_two hd0 hn v
  · have hs5 : s ≤ 5 := by simp only [runLength] at ht; omega
    rw [show 3 * passages d + s + 1 = 3 * passages d + (s + 1) by ring]
    rcases (show s ≤ 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 by omega) with h | rfl | rfl | rfl
    · rw [lexRunData_final hs (by omega), lexRunData_final (by omega) (by omega)]
      exact isLexChoice_lexFinalShape hd0 hs h v
    · rw [lexRunData_final hs le_rfl, lexRunData_four hd0]
      simp only [lexFinalShape, lexFinalMean, lexFinalBias, show ¬(3 ≤ 2) by norm_num,
        ite_false]
      exact isLexChoice_toExcept hd _ (by simp only; omega) v
    · rw [lexRunData_four hd0, lexRunData_tail (by norm_num), finalShape_five]
      exact isLexChoice_fromExcept hd _ (by simp only; omega) v
    · rw [lexRunData_tail le_rfl, lexRunData_tail (by norm_num)]
      exact isLexChoice_finalShape_five hd v

/-- **Every step of the run is a forced lexicographic step.** -/
theorem isLexStep_lexRun (hd : 2 ≤ d) {t : ℕ} (ht : t < runLength d) :
    IsLexStep (weight d) (lexRunData d t).1 (lexRunData d t).2.1 (lexRunData d t).2.2
        (lexRunData d (t + 1)).1 ∧
      ∀ choice', IsLexStep (weight d) (lexRunData d t).1 (lexRunData d t).2.1
        (lexRunData d t).2.2 choice' → choice' = (lexRunData d (t + 1)).1 := by
  have hd0 : d ≠ 0 := by omega
  rcases lexRun_cases (d := d) t with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨s, hs, rfl⟩
  · rw [lexRunData_three_mul hn]
    rcases Nat.lt_or_ge n (passages d) with hlt | hge
    · rw [lexRunData_three_mul_add_one hlt]
      exact isLexStep_lexBaseShape hd0 hn
    · obtain rfl : n = passages d := by omega
      rw [lexRunData_final le_rfl (by norm_num), lexFinalShape_one]
      exact isLexStep_lexBaseShape hd0 hn
  · rw [lexRunData_three_mul_add_one hn, show 3 * n + 1 + 1 = 3 * n + 2 by ring,
      lexRunData_three_mul_add_two hn]
    exact isLexStep_lexPassageShape_one hd0 hn
  · rw [lexRunData_three_mul_add_two hn, show 3 * n + 2 + 1 = 3 * (n + 1) by ring,
      lexRunData_three_mul (by omega)]
    exact isLexStep_lexPassageShape_two hd0 hn
  · have hs5 : s ≤ 5 := by simp only [runLength] at ht; omega
    rw [show 3 * passages d + s + 1 = 3 * passages d + (s + 1) by ring]
    rcases (show s ≤ 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 by omega) with h | rfl | rfl | rfl
    · rw [lexRunData_final hs (by omega), lexRunData_final (by omega) (by omega)]
      exact isLexStep_lexFinalShape hd0 hs h
    · rw [lexRunData_final hs le_rfl, lexRunData_four hd0]
      simp only [lexFinalShape, lexFinalMean, lexFinalBias, show ¬(3 ≤ 2) by norm_num,
        ite_false]
      exact isLexStep_toExcept hd _ (by simp only; omega)
    · rw [lexRunData_four hd0, lexRunData_tail (by norm_num), finalShape_five]
      exact isLexStep_fromExcept hd _ (by simp only; omega)
    · rw [lexRunData_tail le_rfl, lexRunData_tail (by norm_num)]
      exact isLexStep_finalShape_five hd

/-- **The last strategy of the run admits no lexicographic step.** -/
theorem not_isLexStep_lexRun_runLength (hd : 2 ≤ d) (choice' : (graph d).PositionalStrategy) :
    ¬IsLexStep (weight d) (lexRunData d (runLength d)).1 (lexRunData d (runLength d)).2.1
      (lexRunData d (runLength d)).2.2 choice' := by
  rw [runLength, lexRunData_tail (by norm_num)]
  exact not_isLexStep_finalShape_six hd choice'

/-! ### The forced run -/

/-- **The strategies of the run form a run of the lexicographic rule of `6 · 2^d + 3` steps from
the start strategy.** -/
theorem isLexRun_lexRun (hd : 2 ≤ d) :
    IsLexRun (weight d) (fun t => (lexRunData d t).1) (fun t => (lexRunData d t).2.1)
      (fun t => (lexRunData d t).2.2) (6 * 2 ^ d + 3) := by
  rw [← runLength_eq]
  exact ⟨fun t ht => isMeanBias_lexRun (by omega) ht, fun t ht => (isLexStep_lexRun hd ht).1⟩

/-- **Every run of the lexicographic rule from the start strategy follows the run**: it has at
most `6 · 2^d + 3` steps, whatever choices the rule leaves open and whatever mean–bias pairs it
uses. -/
theorem eq_lexRunData_of_isLexRun (hd : 2 ≤ d) {choice : ℕ → (graph d).PositionalStrategy}
    {mean bias : ℕ → Vertex d → ℝ} {n : ℕ} (hrun : IsLexRun (weight d) choice mean bias n)
    (hstart : choice 0 = startStrategy d) :
    n ≤ 6 * 2 ^ d + 3 ∧ ∀ t ≤ n, choice t = (lexRunData d t).1 := by
  rw [← runLength_eq]
  exact hrun.eq_of_forced (π := fun t => (lexRunData d t).1) (η := fun t => (lexRunData d t).2.1)
    (x := fun t => (lexRunData d t).2.2) (fun t ht => isMeanBias_lexRun (by omega) ht)
    (fun t ht => hasDistinctCycleMeans_lexRun (by omega) ht)
    (fun t ht => (isLexStep_lexRun hd ht).2) (not_isLexStep_lexRun_runLength hd)
    (hstart.trans lexRunData_zero.symm)

/-- **Every run of the lexicographic rule from the start strategy that stops has exactly
`6 · 2^d + 3` steps.** -/
theorem length_eq_of_isLexRun (hd : 2 ≤ d) {choice : ℕ → (graph d).PositionalStrategy}
    {mean bias : ℕ → Vertex d → ℝ} {n : ℕ} (hrun : IsLexRun (weight d) choice mean bias n)
    (hstart : choice 0 = startStrategy d)
    (hlast : ∀ choice', ¬IsLexStep (weight d) (choice n) (mean n) (bias n) choice') :
    n = 6 * 2 ^ d + 3 := by
  rw [← runLength_eq]
  exact hrun.length_eq_of_forced (π := fun t => (lexRunData d t).1)
    (η := fun t => (lexRunData d t).2.1) (x := fun t => (lexRunData d t).2.2)
    (fun t ht => isMeanBias_lexRun (by omega) ht)
    (fun t ht => hasDistinctCycleMeans_lexRun (by omega) ht)
    (fun t ht => (isLexStep_lexRun hd ht).1) (fun t ht => (isLexStep_lexRun hd ht).2)
    (not_isLexStep_lexRun_runLength hd) (hstart.trans lexRunData_zero.symm) hlast

/-- **Every switching vertex has a unique maximizing move**: along every run of the lexicographic
rule from the start strategy, with any mean–bias pairs, a vertex whose move changes at a step
switches to the strict lexicographic maximizer. -/
theorem isStrictLexMax_of_isLexRun (hd : 2 ≤ d) {choice : ℕ → (graph d).PositionalStrategy}
    {mean bias : ℕ → Vertex d → ℝ} {n : ℕ} (hrun : IsLexRun (weight d) choice mean bias n)
    (hstart : choice 0 = startStrategy d) {t : ℕ} (ht : t < n) {v : Vertex d}
    (hv : choice (t + 1) v ≠ choice t v) :
    IsStrictLexMax (weight d) (mean t) (bias t) (choice (t + 1)) v := by
  obtain ⟨hn, heq⟩ := eq_lexRunData_of_isLexRun hd hrun hstart
  have htl : t < runLength d := by rw [runLength_eq]; omega
  have hpair := hrun.isMeanBias t ht.le
  rw [heq t ht.le] at hpair
  rw [heq t ht.le, heq (t + 1) ht] at hv
  rw [heq (t + 1) ht]
  exact (isStrictLexMax_iff_of_hasDistinctCycleMeans (isMeanBias_lexRun (by omega) htl.le)
    hpair (hasDistinctCycleMeans_lexRun (by omega) htl.le)).1
    ((isLexChoice_lexRun hd htl v).isStrictLexMax_of_ne hv)

end Maths.HowardGated
