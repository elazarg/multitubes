/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.StrategyIteration.HowardGatedFinal
public import Maths.Networks.StrategyIteration.HowardGatedLex

/-!
# The gated two-ring instance under the lexicographic rule: the final phase

After `3P` steps of the lexicographic rule (`Maths.HowardIteration.IsLexStep`) on the gated
two-ring instance, `P = 2^(d+1) - 1`, ring `B` holds the closed lap of the word of ones with
opposite suffix length `3` (`Maths.HowardGated.lexBaseShape`), and the next word is the word of
zeros, of mean `0` on ring `A`.  This file treats the steps of the final phase that do not involve
the strategy after `3P + 4` steps.

* **`s = 0 → 1`** opens the lap of `A` as in every passage
  (`Maths.HowardGated.isLexStep_lexBaseShape`).
* **`s = 1 → 2 → 3`** (`Maths.HowardGated.lexFinalShape`): the mean is still constant, so the
  lexicographic step is the bias step.  The first lengthens the opposite suffixes of both rings
  while the lap of `A` stays open, since closing it would gain `6d (0 - μ_*) < 0`
  (`Maths.HowardGated.biasChoice_stay`); after it the lanes of `B` are complete.  The second
  switches the heads of `B` entering its last group to lane zero, whose last weight is larger
  there, and every private gate to its second move
  (`Maths.HowardGated.biasChoice_switch_of_lt_five`), while the opposite suffixes of `A` grow from
  two to three.  The new closed walk of `B` has the mean `ρ = (16 + ε) / 18`.
* **`s = 5 → 6`** happens at the constant mean `ρ` and is the step of the two-case rule, as is the
  stationarity of the last strategy (`Maths.HowardGated.isLexStep_finalShape_five`,
  `Maths.HowardGated.not_isLexStep_finalShape_six`).

## Main definitions

* `Maths.HowardGated.lexFinalShape`, `Maths.HowardGated.lexFinalMean`,
  `Maths.HowardGated.lexFinalBias`: the strategies after `3P + s` steps, `1 ≤ s ≤ 3`, and their
  mean–bias pairs.

## Main results

* `Maths.HowardGated.isMeanBias_lexFinalShape`,
  `Maths.HowardGated.hasDistinctCycleMeans_lexFinalShape`: mean–bias pairs and closed walks.
* `Maths.HowardGated.isLexChoice_lexFinalShape`, `Maths.HowardGated.isLexStep_lexFinalShape`:
  **the steps after `3P + 1` and `3P + 2` steps are forced lexicographic steps**.
* `Maths.HowardGated.isLexChoice_finalShape_five`, `Maths.HowardGated.isLexStep_finalShape_five`,
  `Maths.HowardGated.not_isLexStep_finalShape_six`: **the last step and the stationarity of the
  last strategy**.
* `Maths.HowardGated.isLexChoiceTie_lexFinalShape`,
  `Maths.HowardGated.isLexChoiceTie_finalShape_five`,
  `Maths.HowardGated.isLexChoiceTie_finalShape_six`: the same with their ties, entry ties at the
  heads of `B`.

## Tags

Howard's algorithm, policy iteration, lexicographic rule, forced run, stationarity
-/

@[expose] public section

noncomputable section

namespace Maths.HowardGated

open Function EdgeGraph EdgeGraph.PositionalStrategy HowardIteration

variable {d : ℕ}

variable (d) in
/-- The shape after `3P + s` steps under the lexicographic rule, `1 ≤ s ≤ 3`.  For `s ≤ 2`, ring
`A` holds the open lap of the word of zeros with opposite suffix length `s`, ring `B` the closed
lap of the word of ones with opposite suffix length `s + 3`, and the private gates are those of
the word of ones; for `s = 3`, the tail shape of the word of zeros with opposite suffix length
`3` and every private gate at its second move. -/
def lexFinalShape (s : ℕ) : Shape d :=
  if s ≤ 2 then
    pairShape (word (passages d + 1)) s false (word (passages d)) (s + 3) true
      (.ofWord (word (passages d)))
  else tailShape (word (passages d + 1)) s .second

variable (d) in
/-- The mean after `3P + s` steps, `1 ≤ s ≤ 3`: that of the word of ones on `B` for `s ≤ 2`, and
`ρ` for `s = 3`. -/
def lexFinalMean (s : ℕ) : ℝ :=
  if s ≤ 2 then lapMean d .b (word (passages d)) else tailMean d

variable (d) in
/-- The bias after `3P + s` steps, `1 ≤ s ≤ 3`. -/
def lexFinalBias (s : ℕ) : Vertex d → ℝ :=
  if s ≤ 2 then
    openBiasA d (word (passages d + 1)) s (word (passages d)) (s + 3)
      (.ofWord (word (passages d))) (lastHeadA d (word (passages d)))
  else tailBias d (word (passages d + 1)) s .second (tailLast d 8)

/-- After `3P + 1` steps the run is at the strategy of the passage. -/
theorem lexFinalShape_one : lexFinalShape d 1 = lexPassageShape d (passages d) 1 := by
  rw [lexPassageShape_one_of_odd passages_odd, lexFinalShape, ite_eq_left (by norm_num)]

/-- After `3P + 1` steps the bias is that of the passage. -/
theorem lexFinalBias_one : lexFinalBias d 1 = lexPassBias d (passages d) := by
  rw [lexPassBias, ite_eq_right (by have := passages_odd (d := d); omega), lexFinalBias,
    ite_eq_left (by norm_num)]

/-- After `3P + 1` steps the mean is that of the passage. -/
theorem lexFinalMean_one : lexFinalMean d 1 = baseMean d (passages d) := by
  rw [lexFinalMean, ite_eq_left (by norm_num), baseMean, activeSide,
    ite_eq_right (by have := passages_odd (d := d); omega)]

/-- **The mean–bias pairs after `3P + s` steps**, `1 ≤ s ≤ 3`; the formulas give mean–bias
pairs for every `s`. -/
theorem isMeanBias_lexFinalShape (s : ℕ) :
    IsMeanBias (weight d) (lexFinalShape d s).strategy (fun _ => lexFinalMean d s)
      (lexFinalBias d s) := by
  by_cases hs : s ≤ 2
  · rw [lexFinalShape, lexFinalMean, lexFinalBias, ite_eq_left hs, ite_eq_left hs,
      ite_eq_left hs]
    exact isMeanBias_openBiasA _ _ _ _ _ _ (lastHeadA_eq _)
  · rw [lexFinalShape, lexFinalMean, lexFinalBias, ite_eq_right hs, ite_eq_right hs,
      ite_eq_right hs]
    exact isMeanBias_tail _ _ _ _ fun k hk => tailLast_eq headScore_second k hk

/-- After `3P + s` steps, `s ≤ 3`, the closed walks have distinct means. -/
theorem hasDistinctCycleMeans_lexFinalShape (hd : d ≠ 0) {s : ℕ} :
    HasDistinctCycleMeans (weight d) (lexFinalShape d s).strategy := by
  by_cases hs : s ≤ 2
  · rw [lexFinalShape, ite_eq_left hs]
    exact hasDistinctCycleMeans_openA
  · rw [lexFinalShape, ite_eq_right hs]
    exact hasDistinctCycleMeans_tail hd

/-- **The steps after `3P + 1` and `3P + 2` steps, with their ties**: entry ties at the heads of
`B`, and ties at the mean `0`, which does not occur. -/
theorem isLexChoiceTie_lexFinalShape (hd : d ≠ 0) {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2)
    (v : Vertex d) :
    IsLexChoiceTie (weight d) (IsTie (lexFinalMean d s) (lexFinalShape d s).strategy)
      (fun _ => lexFinalMean d s) (lexFinalBias d s)
      (lexFinalShape d s).strategy (lexFinalShape d (s + 1)).strategy v := by
  obtain ⟨hones, hb', hμ0, hu, hlt⟩ := final_data hd
  refine isLexChoiceTie_of_biasChoiceTie ?_
  rw [lexFinalShape, lexFinalMean, lexFinalBias, ite_eq_left hs2, ite_eq_left hs2,
    ite_eq_left hs2]
  rcases (show s = 1 ∨ s = 2 by omega) with rfl | rfl
  · rw [lexFinalShape, ite_eq_left (by norm_num)]
    exact biasChoiceTie_stay hd (sA := 1) (sB := 4) (by norm_num) (by norm_num) hb' hμ0 hu hlt v
  · rw [lexFinalShape, ite_eq_right (by norm_num)]
    exact biasChoiceTie_switch_of_lt_five hd (sA := 2) (by norm_num) hones hb' hμ0 hu hlt v

/-- **The steps after `3P + 1` and `3P + 2` steps, vertex by vertex**: the move of the next
strategy is a lexicographic choice at every vertex. -/
theorem isLexChoice_lexFinalShape (hd : d ≠ 0) {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2)
    (v : Vertex d) :
    IsLexChoice (weight d) (fun _ => lexFinalMean d s) (lexFinalBias d s)
      (lexFinalShape d s).strategy (lexFinalShape d (s + 1)).strategy v :=
  (isLexChoiceTie_lexFinalShape hd hs1 hs2 v).isLexChoice

/-- **The steps after `3P + 1` and `3P + 2` steps are forced lexicographic steps.** -/
theorem isLexStep_lexFinalShape (hd : d ≠ 0) {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2) :
    IsLexStep (weight d) (lexFinalShape d s).strategy (fun _ => lexFinalMean d s)
        (lexFinalBias d s) (lexFinalShape d (s + 1)).strategy ∧
      ∀ choice', IsLexStep (weight d) (lexFinalShape d s).strategy (fun _ => lexFinalMean d s)
        (lexFinalBias d s) choice' → choice' = (lexFinalShape d (s + 1)).strategy := by
  refine isLexStep_and_forced_of_forall_isLexChoice (isMeanBias_lexFinalShape s)
    (isLexChoice_lexFinalShape hd hs1 hs2) ?_
  have hb0 : word (passages d + 1) 0 = false := word_passages_succ (Nat.pos_of_ne_zero hd)
  have hσ : (lexFinalShape d s).ring .a = .lap (word (passages d + 1)) s false := by
    rw [lexFinalShape, ite_eq_left hs2]
    rfl
  have hσ' : (lexFinalShape d (s + 1)).ring .a = .lap (word (passages d + 1)) (s + 1) false := by
    unfold lexFinalShape
    split_ifs <;> rfl
  exact exists_move_ne_of_lap_a hd hσ hσ' (by omega) hb0

/-- **The last step, with its ties**: entry ties at the heads of `B`. -/
theorem isLexChoiceTie_finalShape_five (hd : 2 ≤ d) (v : Vertex d) :
    IsLexChoiceTie (weight d) (IsTie (finalMean d 5) (finalShape d 5).strategy)
      (fun _ => finalMean d 5) (finalBias d 5) (finalShape d 5).strategy
      (finalShape d 6).strategy v := by
  rw [finalMean_of_four_le (by norm_num), finalBias_five, finalShape_five, finalShape_six]
  exact isLexChoiceTie_of_biasChoiceTie
    (biasChoiceTie_switchA hd _ _ (fun i _ hi => word_passages hi) v)

/-- **The last step, vertex by vertex**: after `3P + 5` steps the heads of `A` but the last switch
to lane one, and the move of the last strategy is a lexicographic choice at every vertex. -/
theorem isLexChoice_finalShape_five (hd : 2 ≤ d) (v : Vertex d) :
    IsLexChoice (weight d) (fun _ => finalMean d 5) (finalBias d 5) (finalShape d 5).strategy
      (finalShape d 6).strategy v :=
  (isLexChoiceTie_finalShape_five hd v).isLexChoice

/-- **The last step is a forced lexicographic step**: after `3P + 5` steps the mean is constant,
so the lexicographic steps are the steps of the two-case rule. -/
theorem isLexStep_finalShape_five (hd : 2 ≤ d) :
    IsLexStep (weight d) (finalShape d 5).strategy (fun _ => finalMean d 5) (finalBias d 5)
        (finalShape d 6).strategy ∧
      ∀ choice', IsLexStep (weight d) (finalShape d 5).strategy (fun _ => finalMean d 5)
        (finalBias d 5) choice' → choice' = (finalShape d 6).strategy := by
  have h := isStep_finalStrategy hd (s := 5) (by norm_num) le_rfl
  rw [runStrategy_final (by norm_num), show 3 * passages d + 5 + 1 = 3 * passages d + 6 by ring,
    runStrategy_final (by norm_num)] at h
  exact ⟨isLexStep_const_iff.2 h.1, fun choice' hstep => h.2 choice' (isLexStep_const_iff.1 hstep)⟩

/-- **The last strategy, vertex by vertex, with its ties**: at every vertex of the strategy after
`3P + 6` steps every other move has a smaller key, or ties with the move of the strategy in an entry
tie at a head of `B`. -/
theorem isLexChoiceTie_finalShape_six (hd : 2 ≤ d) (v : Vertex d) :
    IsLexChoiceTie (weight d) (IsTie (finalMean d 6) (finalShape d 6).strategy)
      (fun _ => finalMean d 6) (finalBias d 6) (finalShape d 6).strategy
      (finalShape d 6).strategy v := by
  rw [finalMean_of_four_le (by norm_num), finalBias_six, finalShape_six]
  exact isLexChoiceTie_of_biasChoiceTie
    (biasChoiceTie_switchA hd _ _ (fun i _ hi => word_passages hi) v)

/-- **The last strategy admits no lexicographic step**: after `3P + 6` steps the mean is constant
and no vertex has an improving appraisal. -/
theorem not_isLexStep_finalShape_six (hd : 2 ≤ d) (choice' : (graph d).PositionalStrategy) :
    ¬IsLexStep (weight d) (finalShape d 6).strategy (fun _ => finalMean d 6) (finalBias d 6)
      choice' :=
  not_isLexStep (fun _ ⟨_, _, hlt⟩ => lt_irrefl _ hlt) (not_hasBiasMove_finalStrategy hd)

end Maths.HowardGated
