/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.StrategyIteration.HowardGatedLexFinal

/-!
# The gated two-ring instance under the lexicographic rule: the exceptional root

After `3P + 3` steps of the lexicographic rule on the gated two-ring instance,
`P = 2^(d+1) - 1`, the strategy is the tail shape of the word of zeros with opposite suffix length
`3` and every private gate at its second move (`Maths.HowardGated.lexFinalShape`), at the mean
`ρ = (16 + ε) / 18` of the closed walk of ring `B`.  This file proves that the next two steps are
forced lexicographic steps, through a strategy that is not a shape: the root of lane one of the
last block `A_(d-1)` exits (`Maths.HowardGated.lexExceptStrategy`).

**The exceptional root.**  At the strategy after `3P + 3` steps the gates score `8`, the last head
of `A` has bias `h = K_(d-1) + 6(d-1)ρ + 24 - 3ρ + 8` and the root of lane one of `A_(d-1)`, whose
successor resets, compares its reset, of appraisal `h - 24 - ρ`, with its exit, of appraisal
`K_(d-1) + 6(d-1)ρ - 2ρ + 8`: the exit wins by `2ρ`.  At the other blocks the head lies `64` higher
and the reset wins.  So the step lengthens the opposite suffixes of `A` to four, sends the
exceptional root to its exit, and moves the private gates to `GateShape.final`
(`Maths.HowardGated.isLexChoice_toExcept`).  No move of the tail shapes enters that root, so its
change alters the bias there only (`Maths.HowardIteration.IsMeanBias.update`), and every play
still reaches the last head of `B` (`Maths.HowardGated.hasDistinctCycleMeans_lexExcept`).

**The next step.**  Every vertex of lane one of `A` now has a successor that advances all the
way, the exceptional root included, whose advance beats its exit by `24 + f_(d-1) - 6ρ` and less
the score of its gate below `6dρ`.  The head of `A_(d-2)` keeps lane zero, since the exceptional
root lies `24 - 6ρ` below the complete root of lane zero, and the exits of `B` into that root stay
far below.  So the step completes the lanes of `A` (`Maths.HowardGated.isLexChoice_fromExcept`),
and reaches the tail shape of the word of zeros with complete lanes and final gates, the strategy
after `3P + 5` steps of the two-case rule.

## Main definitions

* `Maths.HowardGated.lexExceptStrategy`, `Maths.HowardGated.lexExceptBias`: the strategy after
  `3P + 4` steps and its bias.

## Main results

* `Maths.HowardGated.tailShape_next_ne`: no move of a tail shape enters a root of lane one of
  `A`.
* `Maths.HowardGated.isMeanBias_lexExcept`, `Maths.HowardGated.hasDistinctCycleMeans_lexExcept`:
  its mean–bias pair and closed walks.
* `Maths.HowardGated.biasChoice_tail_lane_a_three`: the lanes of `A` with opposite suffix length
  three at the end of the run.
* `Maths.HowardGated.isLexChoice_toExcept`, `Maths.HowardGated.isLexStep_toExcept`: **the step
  after `3P + 3` steps**.
* `Maths.HowardGated.isLexChoice_fromExcept`, `Maths.HowardGated.isLexStep_fromExcept`: **the
  step after `3P + 4` steps**.
* `Maths.HowardGated.isLexChoiceTie_toExcept`, `Maths.HowardGated.isLexChoiceTie_fromExcept`: the
  two steps with their ties, entry ties at the heads of `B`.

## Tags

Howard's algorithm, policy iteration, lexicographic rule, forced run
-/

@[expose] public section

noncomputable section

namespace Maths.HowardGated

open Function EdgeGraph EdgeGraph.PositionalStrategy HowardIteration

variable {d : ℕ}

/-! ### The exceptional strategy -/

/-- **No move of a tail shape enters a root of lane one of `A`** when the word selects lane zero
in its block. -/
theorem tailShape_next_ne {a : ℕ → Bool} {s : ℕ} {g : GateShape d} {k : Fin (Side.a.size d)}
    (ha : a k = false) (w : Vertex d) :
    (tailShape a s g).strategy.next w ≠ .lane .a k true 0 := by
  rw [Shape.next_strategy]
  cases w with
  | lane r k' p j =>
    cases r with
    | a =>
      rw [Shape.move_lane_of_lap rfl]
      split_ifs
      · simp only [Move.target, advanceTarget]
        split_ifs
        · intro h
          injection h with _ _ _ h4
          exact absurd (congrArg Fin.val h4) (by simp)
        · intro h
          cases h
      · intro h
        cases h
    | b =>
      rw [Shape.move_lane_of_tailRingB rfl]
      simp only [Move.target, advanceTarget]
      split_ifs <;> intro h <;> cases h
  | head r k' =>
    cases r with
    | a =>
      rw [Shape.move_head_of_lap rfl]
      by_cases hc : false = true ∨ (k' : ℕ) + 1 < Side.a.size d
      · rw [ite_eq_left hc]
        intro h
        simp only [Move.target] at h
        injection h with _ h2 h3
        rw [bitPos_a, h2, ha] at h3
        exact absurd h3 (by simp)
      · rw [ite_eq_right hc]
        intro h
        cases h
    | b =>
      rw [Shape.move_head_of_tailRingB rfl]
      intro h
      cases h
  | laneGate i p j =>
    simp only [Shape.move, tailShape]
    cases g.lane i p <;> intro h <;> cases h
  | headGate i =>
    simp only [Shape.move, tailShape]
    cases g.head i <;> intro h <;> cases h

variable (d) in
/-- The strategy after `3P + 4` steps under the lexicographic rule, for the last block `k` of
ring `A`: the tail shape of the word of zeros with opposite suffix length `4` and the final
private gates, except that the root of lane one of `A_k` exits. -/
def lexExceptStrategy (k : Fin (Side.a.size d)) : (graph d).PositionalStrategy :=
  update (tailShape (word (passages d + 1)) 4 (.final d)).strategy (.lane .a k true 0)
    ⟨.exit .a k true 0, rfl⟩

variable (d) in
/-- The bias of `lexExceptStrategy`: that of the tail shape, except at the exceptional root,
which has the appraisal of its exit. -/
def lexExceptBias (k : Fin (Side.a.size d)) : Vertex d → ℝ :=
  update (tailBias d (word (passages d + 1)) 4 (.final d) (tailLast d (6 * d * tailMean d)))
    (.lane .a k true 0) (weight d (.exit .a k true 0) - tailMean d +
      tailBias d (word (passages d + 1)) 4 (.final d) (tailLast d (6 * d * tailMean d))
        (.laneGate k true 0))

/-- **The mean–bias pair after `3P + 4` steps.** -/
theorem isMeanBias_lexExcept (k : Fin (Side.a.size d)) :
    IsMeanBias (weight d) (lexExceptStrategy d k) (fun _ => tailMean d) (lexExceptBias d k) :=
  (isMeanBias_tail _ _ _ _ fun k hk => tailLast_eq headScore_final k hk).update
    (⟨.exit .a k true 0, rfl⟩ : {e : Move d // (graph d).source e = .lane .a k true 0})
    (tailShape_next_ne (word_passages_succ k.isLt)) (by intro h; cases h) rfl

/-- After `3P + 4` steps every play reaches the last head of `B`, so the closed walks have
distinct means. -/
theorem hasDistinctCycleMeans_lexExcept (hd : d ≠ 0) (k : Fin (Side.a.size d)) :
    HasDistinctCycleMeans (weight d) (lexExceptStrategy d k) :=
  hasDistinctCycleMeans_of_forall_exists_iterate_eq _
    (exists_iterate_next_update_eq
      (⟨.exit .a k true 0, rfl⟩ : {e : Move d // (graph d).source e = .lane .a k true 0})
      (tailShape_next_ne (word_passages_succ k.isLt)) (by intro h; cases h)
      (exists_iterate_tail_eq hd))

/-! ### The step after `3P + 3` steps -/

/-- **The lanes of `A` with opposite suffix length three at the end of the run, strictly**: the
statement of `Maths.HowardGated.biasChoice_tail_lane_a_three` with ties in any set, since the
mean `ρ` is positive. -/
theorem biasChoiceTie_tail_lane_a_three {T : Move d → Prop} {a : ℕ → Bool} {g : GateShape d} {e : ℝ}
    (hle : ∀ i p, laneScore d g i p ≤ e) {σ' : Shape d} (hσ' : σ'.ring .a = .lap a 4 false)
    (k : Fin (Side.a.size d)) (p : Bool) (j : Fin 5)
    (hv : p = a k ∨ 1 ≤ (j : ℕ) ∨ (k : ℕ) + 1 < d) :
    BiasChoiceTie T (tailMean d) (tailBias d a 3 g (tailLast d e)) (tailShape a 3 g) σ'
      (.lane .a k p j) := by
  have hk : (k : ℕ) < d := k.isLt
  have hρ0 := tailMean_pos (d := d)
  have hρ1 := tailMean_lt_one (d := d)
  have hj : (j : ℝ) ≤ 4 := by exact_mod_cast (show (j : ℕ) ≤ 4 by omega)
  have hj0 : 0 ≤ (j : ℝ) * tailMean d := mul_nonneg (Nat.cast_nonneg _) hρ0.le
  have hH := tail_openHead_ge (a := a) (e := e) k hk
  have hr := selReward_a_nonneg (d := d) (b := a) k
  have hrp := lastReward_a_nonneg (d := d) k p
  refine (biasChoiceTie_lane_of_laneBias' (b := a) (s := 3) (X := openRoot d .a a (tailMean d)
    (tailLast d e)) (H := openHead d .a a (tailMean d) (tailLast d e)) j
    (Shape.move_lane_of_lap rfl k p j) (Shape.move_lane_of_lap hσ' k p j) (fun _ => rfl) rfl
    openRoot_eq hρ0.le hρ1.le (lastReward_ge _ _ _) (le_trans (by norm_num) hr) ?_).mono
    fun _ h => absurd h hρ0.ne'
  rw [tail_exit_a, openRoot_eq]
  have := hle k p
  split_ifs with h1 h2
  · linarith
  · linarith
  · have hk1 : (k : ℕ) + 1 < d := by
      rcases hv with h | h | h
      · exact absurd h h1
      · omega
      · exact h
    have hH' := tail_openHead_gt (a := a) (e := e) k hk1
    linarith

/-- **The lanes of `A` with opposite suffix length three at the end of the run**: every vertex
but a root of lane one in the last block, where the comparison differs, keeps advancing, starts
advancing or keeps resetting, when every lane gate scores at most `e`. -/
theorem biasChoice_tail_lane_a_three {a : ℕ → Bool} {g : GateShape d} {e : ℝ}
    (hle : ∀ i p, laneScore d g i p ≤ e) {σ' : Shape d} (hσ' : σ'.ring .a = .lap a 4 false)
    (k : Fin (Side.a.size d)) (p : Bool) (j : Fin 5)
    (hv : p = a k ∨ 1 ≤ (j : ℕ) ∨ (k : ℕ) + 1 < d) :
    BiasChoice (tailMean d) (tailBias d a 3 g (tailLast d e)) (tailShape a 3 g) σ'
      (.lane .a k p j) :=
  (biasChoiceTie_tail_lane_a_three (T := fun _ => True) hle hσ' k p j hv).biasChoice

/-- **The step after `3P + 3` steps, with its ties**: entry ties at the heads of `B`. -/
theorem isLexChoiceTie_toExcept (hd : 2 ≤ d) (k : Fin (Side.a.size d)) (hk : (k : ℕ) + 1 = d)
    (v : Vertex d) :
    IsLexChoiceTie (weight d)
      (IsTie (tailMean d) (tailShape (word (passages d + 1)) 3 .second).strategy)
      (fun _ => tailMean d) (tailBias d (word (passages d + 1)) 3 .second (tailLast d 8))
      (tailShape (word (passages d + 1)) 3 .second).strategy (lexExceptStrategy d k) v := by
  have hd0 : d ≠ 0 := by omega
  have hρ0 := tailMean_pos (d := d)
  have hzero : ∀ i, i < d → word (passages d + 1) i = false := fun i hi => word_passages_succ hi
  by_cases hv : v = .lane .a k true 0
  · subst hv
    refine Or.inl (isStrictLexMax_const_iff.2 ?_)
    have hsel : (lexExceptStrategy d k (.lane .a k true 0) : Move d) = .exit .a k true 0 := by
      simp [lexExceptStrategy]
    rw [hsel]
    have hexit := tail_exit_a (d := d) (a := word (passages d + 1)) (s := 3) (g := .second)
      (tailLast d 8) k true 0
    have hls : laneScore d .second k true = 8 := laneScore_second _ _
    rw [hls] at hexit
    simp only [Fin.val_zero, Nat.cast_zero] at hexit
    have hlast : openHead d .a (word (passages d + 1)) (tailMean d) (tailLast d 8) k =
        tailLast d 8 := openHead_last (by simpa using hk)
    have hk1 : d - 1 = (k : ℕ) := by omega
    have hreset : constAppraisal d (tailMean d)
        (tailBias d (word (passages d + 1)) 3 .second (tailLast d 8)) (.reset .a k true 0) =
          -24 - tailMean d + tailLast d 8 := by
      rw [constAppraisal_reset]
      simp only [tailBias]
      rw [hlast]
    have hadv : constAppraisal d (tailMean d)
        (tailBias d (word (passages d + 1)) 3 .second (tailLast d 8)) (.advance .a k true 0) =
          tailLast d 8 - 24 - 2 * tailMean d := by
      rw [constAppraisal_advance, dite_eq_left (by norm_num)]
      simp only [tailBias, openLane, laneBias, bitPos_a, hzero k k.isLt, Bool.true_eq_false,
        ite_false]
      rw [ite_eq_right (by norm_num), hlast]
      ring
    refine forall_source_eq_lane.2 ⟨fun _ => ?_, fun _ => ?_, fun h => absurd rfl h⟩
    · change constAppraisal d _ _ _ < constAppraisal d _ _ _
      rw [hreset, hexit, tailLast, hk1]
      linarith
    · change constAppraisal d _ _ _ < constAppraisal d _ _ _
      rw [hadv, hexit, tailLast, hk1]
      linarith
  · refine IsLexChoiceTie.congr rfl (update_of_ne hv _ _).symm (isLexChoiceTie_of_biasChoiceTie
      (σ' := tailShape (word (passages d + 1)) 4 (.final d)) ?_)
    have he8 : (8 : ℝ) ≤ 6 * d + 8 := by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
      linarith
    have hσ'a : (tailShape (word (passages d + 1)) 4 (.final d) : Shape d).ring .a =
        .lap (word (passages d + 1)) 4 false := rfl
    cases v with
    | lane r k' p j =>
      cases r with
      | a =>
        refine biasChoiceTie_tail_lane_a_three (fun i p => (laneScore_second i p).le) hσ'a k' p j ?_
        by_cases hp : p = word (passages d + 1) k'
        · exact Or.inl hp
        · have hp' : p = true := by
            rw [hzero k' k'.isLt] at hp
            simpa using hp
          by_cases hj : (j : ℕ) = 0
          · refine Or.inr (Or.inr ?_)
            have hkk : k' ≠ k := by
              rintro rfl
              exact hv (by rw [hp', show j = 0 from Fin.ext hj])
            have := k'.isLt
            have : (k' : ℕ) ≠ k := fun h => hkk (Fin.ext h)
            simp only [Side.size_a] at *
            omega
          · exact Or.inr (Or.inl (by omega))
      | b => exact biasChoiceTie_tail_lane_b hd0 he8 rfl k' p j
    | head r k' =>
      cases r with
      | a =>
        by_cases hk' : (k' : ℕ) + 1 < d
        · exact biasChoiceTie_tail_head_a_keep (by norm_num) headScore_second hσ'a k' hk'
        · exact biasChoiceTie_tail_head_a_last hd0 headScore_second hσ'a k'
            (by have := k'.isLt; simp only [Side.size_a] at this; omega)
      | b => exact (biasChoiceTie_tail_head_b hd0 he8 rfl k').mono fun e he => Or.inr he
    | laneGate i p j => exact biasChoiceTie_tail_laneGate hd _ rfl i p j
    | headGate i => exact biasChoiceTie_tail_headGate hd _ rfl i

/-- **The step after `3P + 3` steps, vertex by vertex**: from the tail shape of the word of zeros
with opposite suffix length three and the second moves of the gates, the move of
`lexExceptStrategy` is a lexicographic choice at every vertex; at the exceptional root the exit
is the strict lexicographic maximizer. -/
theorem isLexChoice_toExcept (hd : 2 ≤ d) (k : Fin (Side.a.size d)) (hk : (k : ℕ) + 1 = d)
    (v : Vertex d) :
    IsLexChoice (weight d) (fun _ => tailMean d)
      (tailBias d (word (passages d + 1)) 3 .second (tailLast d 8))
      (tailShape (word (passages d + 1)) 3 .second).strategy (lexExceptStrategy d k) v :=
  (isLexChoiceTie_toExcept hd k hk v).isLexChoice

/-- **The step after `3P + 3` steps is a forced lexicographic step.** -/
theorem isLexStep_toExcept (hd : 2 ≤ d) (k : Fin (Side.a.size d)) (hk : (k : ℕ) + 1 = d) :
    IsLexStep (weight d) (tailShape (word (passages d + 1)) 3 .second).strategy
        (fun _ => tailMean d) (tailBias d (word (passages d + 1)) 3 .second (tailLast d 8))
        (lexExceptStrategy d k) ∧
      ∀ choice', IsLexStep (weight d) (tailShape (word (passages d + 1)) 3 .second).strategy
        (fun _ => tailMean d) (tailBias d (word (passages d + 1)) 3 .second (tailLast d 8))
        choice' → choice' = lexExceptStrategy d k := by
  refine isLexStep_and_forced_of_forall
    (isMeanBias_tail _ _ _ _ fun k hk => tailLast_eq headScore_second k hk)
    (isLexChoice_toExcept hd k hk) fun h => ?_
  have h1 := congrArg (fun choice => (choice (.lane .a k true 0) : Move d)) h
  simp only [lexExceptStrategy, update_self] at h1
  rw [Shape.strategy_apply, Shape.move_lane_of_lap rfl] at h1
  split_ifs at h1

/-! ### The step after `3P + 4` steps -/

/-- **The step after `3P + 4` steps, with its ties**: entry ties at the heads of `B`. -/
theorem isLexChoiceTie_fromExcept (hd : 2 ≤ d) (k : Fin (Side.a.size d)) (hk : (k : ℕ) + 1 = d)
    (v : Vertex d) :
    IsLexChoiceTie (weight d) (IsTie (tailMean d) (lexExceptStrategy d k)) (fun _ => tailMean d)
      (lexExceptBias d k) (lexExceptStrategy d k)
      (tailShape (word (passages d + 1)) 5 (.final d)).strategy v := by
  have hd0 : d ≠ 0 := by omega
  have hρ0 := tailMean_pos (d := d)
  have hρ1 := tailMean_lt_one (d := d)
  have hzero : ∀ i, i < d → word (passages d + 1) i = false := fun i hi => word_passages_succ hi
  have he8 : 6 * (d : ℝ) * tailMean d ≤ 6 * d + 8 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    nlinarith
  have hσ'a : (tailShape (word (passages d + 1)) 5 (.final d) : Shape d).ring .a =
      .lap (word (passages d + 1)) 5 false := rfl
  have hk1 : d - 1 = (k : ℕ) := by omega
  have hlast : openHead d .a (word (passages d + 1)) (tailMean d)
      (tailLast d (6 * d * tailMean d)) k = tailLast d (6 * d * tailMean d) :=
    openHead_last (by simpa using hk)
  have hgate := tailLaneGate_eq (d := d) (.final d) k true 0
  have hls := laneScore_final_le hd k true
  -- the value of the exceptional root
  have hroot : lexExceptBias d k (.lane .a k true 0) =
      -tailMean d + tailLaneGate d (.final d) k true 0 := by
    simp only [lexExceptBias, update_self, weight, tailBias, Fin.val_zero]
    ring
  -- the transfer from the tail shapes at the vertices whose moves avoid the exceptional root
  -- the entry ties of the tail shape are entry ties of the strategy
  have hentry : ∀ e, EntryTie (tailShape (word (passages d + 1)) 4 (.final d)).strategy e →
      EntryTie (lexExceptStrategy d k) e := fun e he =>
    he.of_imp (fun r k' => by simp [lexExceptStrategy]) fun r k' q j hadv => by
      by_cases hx : (Vertex.lane r k' q j : Vertex d) = .lane .a k true 0
      · rw [hx, Shape.strategy_apply, Shape.move_lane_of_lap rfl] at hadv
        simp only [bitPos_a, hzero k k.isLt, Bool.true_eq_false, false_or, Fin.val_zero,
          zero_add] at hadv
        split_ifs at hadv with h5
        omega
      · simp only [lexExceptStrategy]
        rw [update_of_ne hx]
        exact hadv
  have htransfer : ∀ w, w ≠ .lane .a k true 0 →
      (∀ e, (graph d).source e = w → (graph d).target e ≠ .lane .a k true 0) →
      BiasChoiceTie (EntryTie (tailShape (word (passages d + 1)) 4 (.final d)).strategy)
        (tailMean d)
        (tailBias d (word (passages d + 1)) 4 (.final d) (tailLast d (6 * d * tailMean d)))
        (tailShape (word (passages d + 1)) 4 (.final d))
        (tailShape (word (passages d + 1)) 5 (.final d)) w →
      IsLexChoiceTie (weight d) (IsTie (tailMean d) (lexExceptStrategy d k))
        (fun _ => tailMean d) (lexExceptBias d k) (lexExceptStrategy d k)
        (tailShape (word (passages d + 1)) 5 (.final d)).strategy w := by
    intro w hw hx hbc
    exact ((isLexChoiceTie_update_iff hx).2
      ((isLexChoiceTie_of_biasChoiceTie hbc).congr (update_of_ne hw _ _).symm rfl)).mono
        fun e he => Or.inr (hentry e he)
  cases v with
  | lane r k' p j =>
    cases r with
    | a =>
      by_cases hv : (Vertex.lane .a k' p j : Vertex d) = .lane .a k true 0
      · -- the exceptional root advances
        obtain ⟨rfl, rfl, rfl⟩ : k' = k ∧ p = true ∧ j = 0 := by
          injection hv with _ h2 h3 h4
          exact ⟨h2, h3, h4⟩
        refine Or.inl (isStrictLexMax_const_iff.2 ?_)
        have hsel : ((tailShape (word (passages d + 1)) 5 (.final d)).strategy
            (.lane .a k' true 0) : Move d) = .advance .a k' true 0 := by
          rw [Shape.strategy_apply, Shape.move_lane_of_lap hσ'a,
            ite_eq_left (Or.inr (by norm_num))]
        rw [hsel]
        have hreset : constAppraisal d (tailMean d) (lexExceptBias d k') (.reset .a k' true 0) =
            -24 - tailMean d + tailLast d (6 * d * tailMean d) := by
          rw [constAppraisal_reset]
          simp only [lexExceptBias]
          rw [update_of_ne (by intro h; cases h)]
          simp only [tailBias]
          rw [hlast]
        have hadv : constAppraisal d (tailMean d) (lexExceptBias d k') (.advance .a k' true 0) =
            tailLast d (6 * d * tailMean d) + lastReward d .a k' true - 5 * tailMean d := by
          rw [constAppraisal_advance, dite_eq_left (by norm_num)]
          simp only [lexExceptBias]
          rw [update_of_ne (by intro h; injection h with _ _ _ h4; simp at h4)]
          simp only [tailBias, openLane, laneBias, bitPos_a, hzero k' k'.isLt,
            Bool.true_eq_false, ite_false]
          rw [ite_eq_left (by norm_num), hlast]
          simp only [Fin.val_zero]
          push_cast
          ring
        have hexit : constAppraisal d (tailMean d) (lexExceptBias d k') (.exit .a k' true 0) =
            -tailMean d + tailLaneGate d (.final d) k' true 0 := by
          rw [constAppraisal_exit_a]
          simp only [lexExceptBias]
          rw [update_of_ne (by intro h; cases h)]
          rfl
        have hr := lastReward_a_nonneg (d := d) k' true
        refine forall_source_eq_lane.2 ⟨fun _ => ?_, fun h => absurd rfl h, fun _ => ?_⟩
        · change constAppraisal d _ _ _ < constAppraisal d _ _ _
          rw [hreset, hadv]
          linarith
        · change constAppraisal d _ _ _ < constAppraisal d _ _ _
          rw [hexit, hadv, hgate, tailLast, hk1]
          push_cast at hls ⊢
          linarith
      · refine htransfer _ hv (fun e he => ?_) (biasChoiceTie_tail_lane_a (by norm_num)
          (laneScore_final_le hd) (fun k p j => by
            rw [Shape.move_lane_of_lap hσ'a, ite_eq_left (Or.inr (by omega))]) k' p j)
        revert e
        refine forall_source_eq_lane.2 ⟨(by intro h; cases h), ?_, (by intro h; cases h)⟩
        change advanceTarget .a k' p j ≠ _
        unfold advanceTarget
        split_ifs
        · intro h
          injection h with _ _ _ h4
          simp at h4
        · intro h
          cases h
    | b =>
      have hk' : (k' : ℕ) < 3 * d := k'.isLt
      have hk'' : (k' : ℝ) + 1 ≤ 3 * d := by exact_mod_cast hk'
      have hj : (j : ℝ) ≤ 4 := by exact_mod_cast (show (j : ℕ) ≤ 4 by omega)
      refine (isLexChoiceTie_of_biasChoiceTie
        (σ := tailShape (word (passages d + 1)) 4 (.final d)) ?_).congr
        (update_of_ne (by intro h; cases h) _ _).symm rfl
      refine biasChoiceTie_lane_full j (H := tailHead d k')
        (Shape.move_lane_of_tailRingB rfl k' p j)
        (fun j' => by
          simp only [lexExceptBias]
          rw [update_of_ne (by intro h; cases h)]
          rfl)
        (by
          simp only [lexExceptBias]
          rw [update_of_ne (by intro h; cases h)]
          rfl) hρ0.le (by linarith) (lastReward_ge _ _ _) ?_
      rw [constAppraisal_exit_b]
      have hbit : ((bitOf k' : Fin (Side.a.size d)) : ℕ) < d := (bitOf k').isLt
      have hbound : lexExceptBias d k (.lane .a (bitOf k') p 0) ≤
          tailLast d (6 * d * tailMean d) + tailMean d + 17 * d + 1 := by
        by_cases hx : (Vertex.lane .a (bitOf k') p 0 : Vertex d) = .lane .a k true 0
        · rw [hx, hroot, hgate, tailLast, hk1]
          push_cast at hls ⊢
          have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
          nlinarith
        · simp only [lexExceptBias]
          rw [update_of_ne hx]
          simp only [tailBias, Fin.val_zero]
          have h1 := openLane_a_zero_le (a := word (passages d + 1)) (s := 4)
            (h := tailLast d (6 * d * tailMean d)) hbit p hρ1.le
          have h2 : openRoot d .a (word (passages d + 1)) (tailMean d)
              (tailLast d (6 * d * tailMean d)) ((bitOf k' : Fin (Side.a.size d)) : ℕ) ≤
                tailLast d (6 * d * tailMean d) + tailMean d + 17 * d := openRoot_le hρ0.le _
          linarith
      have h3 := tailLast_le hd0 he8
      have h4 : 0 ≤ tailRoot d ((k' : ℕ) + 1) := tailRoot_nonneg (by omega)
      have h5 := lastReward_ge (d := d) .b k' p
      have hjρ : 0 ≤ (j : ℝ) * tailMean d := mul_nonneg (Nat.cast_nonneg _) hρ0.le
      simp only [tailHead, exitOffset]
      linarith
  | head r k' =>
    cases r with
    | a =>
      by_cases hsk : cyclicSucc k' = k
      · -- the head entering the last block keeps lane zero
        have hkk : (k' : ℕ) + 1 = k := by
          have := congrArg Fin.val hsk
          rw [val_cyclicSucc] at this
          split_ifs at this <;> omega
        have hk1' : (k' : ℕ) + 1 < d := by omega
        refine (isLexChoiceTie_of_biasChoiceTie
          (σ := tailShape (word (passages d + 1)) 4 (.final d)) ?_).congr
          (update_of_ne (by intro h; cases h) _ _).symm rfl
        have hsucc : (cyclicSucc k' : ℕ) = k' + 1 := by
          rw [val_cyclicSucc, ite_eq_left (by simpa using hk1')]
        have henter_false : constAppraisal d (tailMean d) (lexExceptBias d k)
            (.enter .a k' false) = openHead d .a (word (passages d + 1)) (tailMean d)
              (tailLast d (6 * d * tailMean d)) k' := by
          rw [constAppraisal_enter]
          simp only [lexExceptBias]
          rw [update_of_ne (by intro h; injection h with _ _ h3; simp at h3)]
          have h2 := openHead_of_lt (d := d) (r := .a) (b := word (passages d + 1))
            (μ := tailMean d) (h := tailLast d (6 * d * tailMean d)) (s := 4) (k := k')
            (by simpa using hk1')
          simp only [tailBias, hsucc]
          rw [h2, bitPos_a, hzero _ (by omega)]
          simp only [Fin.val_zero]
        refine biasChoiceTie_head_enter (q := false) ?_ ?_ ?_
        · rw [Shape.move_head_of_lap hσ'a, ite_eq_left (Or.inr (by simpa using hk1')), bitPos_a,
            hsucc, hzero _ (by omega)]
        · rw [henter_false, constAppraisal_enter, hsk]
          simp only [Bool.not_false]
          have hsel0 : selReward d .a (word (passages d + 1)) k = 0 := by
            simp [selReward, lastReward, hzero _ k.isLt]
          rw [hroot, hgate, openHead_succ (show (k' : ℕ) + 1 < Side.a.size d by
            simp only [Side.size_a]; omega), hkk, hlast, hsel0, tailLast, hk1]
          push_cast at hls ⊢
          linarith
        · rw [henter_false, constAppraisal_headExit_a]
          simp only [lexExceptBias]
          rw [update_of_ne (by intro h; cases h)]
          have h1 := tail_openHead_gt (a := word (passages d + 1))
            (e := 6 * d * tailMean d) k' hk1'
          have h2 := tail_headExit_a (d := d) (a := word (passages d + 1)) (s := 4)
            (g := .final d) (tailLast d (6 * d * tailMean d)) k'
          have hhs : headScore d (.final d) k' = 6 * d * tailMean d := headScore_final _
          rw [constAppraisal_headExit_a, hhs] at h2
          linarith
      · refine htransfer _ (by intro h; cases h) (fun e he => ?_) ?_
        · revert e
          refine forall_source_eq_head.2 ⟨(by intro h; injection h with _ _ h3; simp at h3), ?_,
            (by intro h; cases h)⟩
          intro h
          injection h with _ h2
          exact hsk h2
        · by_cases hk' : (k' : ℕ) + 1 < d
          · exact biasChoiceTie_tail_head_a_keep (by norm_num) headScore_final hσ'a k' hk'
          · exact biasChoiceTie_tail_head_a_last hd0 headScore_final hσ'a k'
              (by have := k'.isLt; simp only [Side.size_a] at this; omega)
    | b =>
      refine htransfer _ (by intro h; cases h) (fun e he => ?_) (biasChoiceTie_tail_head_b hd0
        he8 rfl k')
      revert e
      exact forall_source_eq_head.2 ⟨(by intro h; cases h), (by intro h; cases h),
        (by intro h; cases h)⟩
  | laneGate i p j =>
    refine htransfer _ (by intro h; cases h) (fun e he => ?_) (biasChoiceTie_tail_laneGate hd _
      rfl i p j)
    revert e
    exact forall_source_eq_laneGate.2 ⟨(by intro h; cases h), (by intro h; cases h)⟩
  | headGate i =>
    refine htransfer _ (by intro h; cases h) (fun e he => ?_)
      (biasChoiceTie_tail_headGate hd _ rfl i)
    revert e
    exact forall_source_eq_headGate.2 ⟨(by intro h; cases h), (by intro h; cases h)⟩

/-- **The step after `3P + 4` steps, vertex by vertex**: from `lexExceptStrategy`, the move of the
tail shape of the word of zeros with complete lanes and final gates is a lexicographic choice at
every vertex. -/
theorem isLexChoice_fromExcept (hd : 2 ≤ d) (k : Fin (Side.a.size d)) (hk : (k : ℕ) + 1 = d)
    (v : Vertex d) :
    IsLexChoice (weight d) (fun _ => tailMean d) (lexExceptBias d k) (lexExceptStrategy d k)
      (tailShape (word (passages d + 1)) 5 (.final d)).strategy v :=
  (isLexChoiceTie_fromExcept hd k hk v).isLexChoice

/-- **The step after `3P + 4` steps is a forced lexicographic step.** -/
theorem isLexStep_fromExcept (hd : 2 ≤ d) (k : Fin (Side.a.size d)) (hk : (k : ℕ) + 1 = d) :
    IsLexStep (weight d) (lexExceptStrategy d k) (fun _ => tailMean d) (lexExceptBias d k)
        (tailShape (word (passages d + 1)) 5 (.final d)).strategy ∧
      ∀ choice', IsLexStep (weight d) (lexExceptStrategy d k) (fun _ => tailMean d)
        (lexExceptBias d k) choice' →
          choice' = (tailShape (word (passages d + 1)) 5 (.final d)).strategy := by
  refine isLexStep_and_forced_of_forall (isMeanBias_lexExcept k) (isLexChoice_fromExcept hd k hk)
    fun h => ?_
  have h1 := congrArg (fun choice => (choice (.lane .a k true 0) : Move d)) h
  simp only [lexExceptStrategy, update_self] at h1
  rw [Shape.strategy_apply, Shape.move_lane_of_lap rfl] at h1
  split_ifs at h1

end Maths.HowardGated
