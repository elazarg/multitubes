/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.StrategyIteration.HowardGatedLexRun
public import Maths.Networks.StrategyIteration.HowardGatedConsequences
public import Maths.Networks.StrategyIteration.HowardExplicit

/-!
# The gated two-ring instance: a perturbation that makes the lexicographic run strict

The run of the lexicographic rule on the gated two-ring instance (`Maths.HowardGated.lexRunData`)
is forced, but at some vertices the move of the next strategy is the current move kept at a tie.
Along the run these ties are of three kinds (`Maths.HowardGated.RunTie`): during the first two
steps, at the mean `0`, an advance of lane one into a vertex that resets ties with the reset; at
the second step a private gate of a lane vertex ties between its two moves; and in the final phase
a head of ring `B` entering the first group ties between the two complete lanes of the next block
(`Maths.HowardGated.isLexChoiceTie_lexRun`, `Maths.HowardGated.isLexChoiceTie_lexRun_runLength`).

The *tie-breaking weights* `χ` (`Maths.HowardGated.tieWeight`) are `-1` on each advance of lane
one at a position `j < 4`, `5` on the last advance of lane one, `1` on the first move of every
private gate and `0` elsewhere; a complete lane one gains `1`.  For every strategy and every
mean–bias pair for `χ`, each tie of the run is decided strictly in favour of the kept move:

* a reset beats the advance into a resetting vertex by `1 + η'`, where the mean `η'` for `χ`
  exceeds `-1` because `χ ≥ -1` and every play meets a move of weight above `-1` within five moves
  (`Maths.HowardGated.neg_one_lt_mean_tieWeight`,
  `Maths.HowardGated.appraisal_tieWeight_lt_of_resetTie`);
* the entry into a complete lane one beats the entry into a complete lane zero by `1`
  (`Maths.HowardGated.appraisal_tieWeight_lt_of_entryTie`);
* after one step the vertices of lane zero, the roots of lane one of ring `B` and the heads move
  along moves of `χ`-weight `0` and stay among themselves, so the mean for `χ` vanishes there and
  the bias for `χ` is constant along these moves; the two targets of a private gate then have the
  same bias for `χ`, and the first move wins by `1`
  (`Maths.HowardGated.appraisal_tieWeight_lt_of_gateTie_one`).

**The perturbation lemma.**  Hence, for the weights `w + δχ`
(`Maths.HowardGated.perturbedWeight`) and every `δ > 0` with `δ · 30 Q (55d)² < 1`, where
`Q = d 2^(d+1)`, the strategies of the run come with mean–bias pairs for which, at every vertex of
every strategy, the last included, the move of the next strategy (the own move at the last)
lexicographically dominates every other move (`Maths.HowardGated.lexDominates_perturbedWeight`).
The bound comes from `Maths.HowardIteration.lexDominates_add_smul_of_int`: the weights lie in
`(1/Q) ℤ` (`Maths.HowardGated.exists_int_gatedScale_mul_weight`), and `|χ| ≤ 5`
(`Maths.HowardGated.abs_tieWeight_le`).  In particular, for every small enough `δ > 0`
(`Maths.HowardGated.eventually_lexDominates_perturbedWeight`), the strategies form a run of the
lexicographic rule for `w + δχ` in which every switching vertex has a unique maximizing move, and
the last strategy admits no step (`Maths.HowardGated.eventually_isLexRun_perturbedWeight`).

The instance has `55d` vertices and `154d` moves (`Maths.HowardGated.card_vertex`,
`Maths.HowardGated.card_move`).

## Main definitions

* `Maths.HowardGated.tieWeight`: the tie-breaking weights.
* `Maths.HowardGated.perturbedWeight`: the weights `w + δχ`.
* `Maths.HowardGated.RunTie`: the ties of the run.

## Main results

* `Maths.HowardGated.card_vertex`, `Maths.HowardGated.card_move`: the size of the instance.
* `Maths.HowardGated.isLexChoiceTie_lexRun`, `Maths.HowardGated.isLexChoiceTie_lexRun_runLength`:
  the ties of the run of the lexicographic rule.
* `Maths.HowardGated.appraisal_tieWeight_lt_of_resetTie`,
  `Maths.HowardGated.appraisal_tieWeight_lt_of_entryTie`,
  `Maths.HowardGated.appraisal_tieWeight_lt_of_gateTie_one`: the tie-breaking weights decide every
  tie in favour of the kept move.
* `Maths.HowardGated.exists_int_gatedScale_mul_weight`, `Maths.HowardGated.abs_weight_le`,
  `Maths.HowardGated.abs_tieWeight_le`, `Maths.HowardGated.exists_int_tieWeight`: the weights lie
  in `(1/Q) ℤ` and are at most `256 d`; the tie-breaking weights are integers at most `5`.
* `Maths.HowardGated.lexDominates_perturbedWeight`: **the perturbation lemma**, for every
  `δ > 0` with `δ · 30 Q (55d)² < 1`.
* `Maths.HowardGated.eventually_lexDominates_perturbedWeight`: the perturbation lemma for every
  small enough `δ > 0`.
* `Maths.HowardGated.eventually_isLexRun_perturbedWeight`: the perturbed run of the lexicographic
  rule.

## Tags

Howard's algorithm, policy iteration, lexicographic rule, perturbation, tie-breaking, forced run
-/

@[expose] public section

noncomputable section

namespace Maths.HowardGated

open Filter Function EdgeGraph EdgeGraph.PositionalStrategy HowardIteration
open scoped Topology

variable {d : ℕ}

/-! ### The size of the instance -/

/-- The vertices of the instance, as a sum of products of finite types. -/
def Vertex.equivSum : Vertex d ≃ ((Fin d × Bool × Fin 5) ⊕ (Fin (3 * d) × Bool × Fin 5)) ⊕
    (Fin d ⊕ Fin (3 * d)) ⊕ (Fin d × Bool × Fin 5) ⊕ Fin d where
  toFun
    | .lane .a k p j => .inl (.inl (k, p, j))
    | .lane .b k p j => .inl (.inr (k, p, j))
    | .head .a k => .inr (.inl (.inl k))
    | .head .b k => .inr (.inl (.inr k))
    | .laneGate i p j => .inr (.inr (.inl (i, p, j)))
    | .headGate i => .inr (.inr (.inr i))
  invFun
    | .inl (.inl (k, p, j)) => .lane .a k p j
    | .inl (.inr (k, p, j)) => .lane .b k p j
    | .inr (.inl (.inl k)) => .head .a k
    | .inr (.inl (.inr k)) => .head .b k
    | .inr (.inr (.inl (i, p, j))) => .laneGate i p j
    | .inr (.inr (.inr i)) => .headGate i
  left_inv v := by
    rcases v with ⟨_ | _, k, p, j⟩ | ⟨_ | _, k⟩ | ⟨i, p, j⟩ | i <;> rfl
  right_inv x := by
    rcases x with (⟨k, p, j⟩ | ⟨k, p, j⟩) | (k | k) | ⟨i, p, j⟩ | i <;> rfl

/-- The lane moves of a ring: a reset, an advance or an exit of each lane vertex. -/
abbrev LaneMoves (n : ℕ) : Type := (Fin n × Bool × Fin 5) × Fin 3

/-- The moves of the instance, as a sum of products of finite types. -/
def Move.equivSum : Move d ≃ (LaneMoves d ⊕ LaneMoves (3 * d)) ⊕
    ((Fin d × Bool) ⊕ (Fin (3 * d) × Bool)) ⊕ (Fin d ⊕ Fin (3 * d)) ⊕
      ((Fin d × Bool × Fin 5) × Bool) ⊕ (Fin d × Bool) where
  toFun
    | .reset .a k p j => .inl (.inl ((k, p, j), 0))
    | .advance .a k p j => .inl (.inl ((k, p, j), 1))
    | .exit .a k p j => .inl (.inl ((k, p, j), 2))
    | .reset .b k p j => .inl (.inr ((k, p, j), 0))
    | .advance .b k p j => .inl (.inr ((k, p, j), 1))
    | .exit .b k p j => .inl (.inr ((k, p, j), 2))
    | .enter .a k p => .inr (.inl (.inl (k, p)))
    | .enter .b k p => .inr (.inl (.inr (k, p)))
    | .headExit .a k => .inr (.inr (.inl (.inl k)))
    | .headExit .b k => .inr (.inr (.inl (.inr k)))
    | .laneGateMove i p j c => .inr (.inr (.inr (.inl ((i, p, j), c))))
    | .headGateMove i c => .inr (.inr (.inr (.inr (i, c))))
  invFun
    | .inl (.inl ((k, p, j), m)) =>
      if m = 0 then .reset .a k p j else if m = 1 then .advance .a k p j else .exit .a k p j
    | .inl (.inr ((k, p, j), m)) =>
      if m = 0 then .reset .b k p j else if m = 1 then .advance .b k p j else .exit .b k p j
    | .inr (.inl (.inl (k, p))) => .enter .a k p
    | .inr (.inl (.inr (k, p))) => .enter .b k p
    | .inr (.inr (.inl (.inl k))) => .headExit .a k
    | .inr (.inr (.inl (.inr k))) => .headExit .b k
    | .inr (.inr (.inr (.inl ((i, p, j), c)))) => .laneGateMove i p j c
    | .inr (.inr (.inr (.inr (i, c)))) => .headGateMove i c
  left_inv e := by
    rcases e with ⟨_ | _, k, p, j⟩ | ⟨_ | _, k, p, j⟩ | ⟨_ | _, k, p, j⟩ | ⟨_ | _, k, p⟩ |
      ⟨_ | _, k⟩ | ⟨i, p, j, c⟩ | ⟨i, c⟩ <;> rfl
  right_inv x := by
    rcases x with (⟨⟨k, p, j⟩, m⟩ | ⟨⟨k, p, j⟩, m⟩) | (⟨k, p⟩ | ⟨k, p⟩) | (k | k) |
      ⟨⟨i, p, j⟩, c⟩ | ⟨i, c⟩
    all_goals first | rfl | (fin_cases m <;> rfl)

/-- The moves of the instance form a finite type. -/
instance : Fintype (Move d) :=
  Fintype.ofEquiv _ Move.equivSum.symm

/-- **The instance has `55d` vertices.** -/
theorem card_vertex : Fintype.card (Vertex d) = 55 * d := by
  rw [Fintype.card_congr Vertex.equivSum]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- **The instance has `154d` moves.** -/
theorem card_move : Fintype.card (Move d) = 154 * d := by
  rw [Fintype.card_congr Move.equivSum]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-! ### The tie-breaking weights -/

variable (d) in
/-- The *tie-breaking weights*: `-1` on each advance of lane one at a position `j < 4`, `5` on the
last advance of lane one, `1` on the first move of every private gate, and `0` on every other
move. -/
def tieWeight : Move d → ℝ
  | .advance _ _ p j => if p then (if (j : ℕ) + 1 < 5 then -1 else 5) else 0
  | .laneGateMove _ _ _ second => if second then 0 else 1
  | .headGateMove _ second => if second then 0 else 1
  | _ => 0

variable (d) in
/-- The perturbed weights `w + δχ` of the instance. -/
def perturbedWeight (δ : ℝ) (e : Move d) : ℝ :=
  weight d e + δ * tieWeight d e

/-- The tie-breaking weights are at least `-1`. -/
theorem neg_one_le_tieWeight (e : Move d) : -1 ≤ tieWeight d e := by
  cases e <;> simp only [tieWeight] <;> (try split_ifs) <;> norm_num

/-- The only moves of tie-breaking weight `-1` are the advances of lane one at positions
`j < 4`. -/
theorem exists_eq_advance_of_tieWeight {e : Move d} (h : ¬-1 < tieWeight d e) :
    ∃ (r : Side) (k : Fin (r.size d)) (j : Fin 5), (j : ℕ) + 1 < 5 ∧ e = .advance r k true j := by
  cases e with
  | advance r k p j =>
    simp only [tieWeight] at h
    split_ifs at h with hp hj
    · exact ⟨r, k, j, hj, by rw [hp]⟩
    · norm_num at h
    · norm_num at h
  | laneGateMove i p j c =>
    simp only [tieWeight] at h
    split_ifs at h <;> norm_num at h
  | headGateMove i c =>
    simp only [tieWeight] at h
    split_ifs at h <;> norm_num at h
  | reset => simp [tieWeight] at h
  | exit => simp [tieWeight] at h
  | enter => simp [tieWeight] at h
  | headExit => simp [tieWeight] at h

/-- **Every play meets a move of tie-breaking weight above `-1`**, within five moves. -/
theorem exists_tieWeight_gt (π : (graph d).PositionalStrategy) (v : Vertex d) :
    ∃ m, -1 < tieWeight d (π (π.next^[m] v)).1 := by
  suffices h : ∀ n, ∀ v : Vertex d, (∀ r k p j, v = .lane r k p j → 4 - (j : ℕ) ≤ n) →
      ∃ m, -1 < tieWeight d (π (π.next^[m] v)).1 from
    h 4 v fun _ _ _ _ _ => by omega
  intro n
  induction n with
  | zero =>
    intro v hv
    refine ⟨0, ?_⟩
    by_contra hle
    change ¬-1 < tieWeight d (π v).1 at hle
    obtain ⟨r, k, j, hj, he⟩ := exists_eq_advance_of_tieWeight hle
    have hsrc := (π v).2
    rw [he] at hsrc
    have := hv r k true j hsrc.symm
    omega
  | succ n ih =>
    intro v hv
    by_cases hgt : -1 < tieWeight d (π v).1
    · exact ⟨0, hgt⟩
    obtain ⟨r, k, j, hj, he⟩ := exists_eq_advance_of_tieWeight hgt
    have hsrc := (π v).2
    rw [he] at hsrc
    have hv' := hv r k true j hsrc.symm
    have hnext : π.next v = .lane r k true ⟨(j : ℕ) + 1, hj⟩ := by
      change Move.target (π v).1 = _
      rw [he]
      change advanceTarget r k true j = _
      rw [advanceTarget, dite_eq_left hj]
    obtain ⟨m, hm⟩ := ih (π.next v) fun r' k' p' j' h' => by
      rw [hnext] at h'
      cases h'
      simp only
      omega
    exact ⟨m + 1, by rwa [iterate_succ_apply]⟩

/-- **The mean for the tie-breaking weights exceeds `-1`**, for every positional strategy and
every mean–bias pair. -/
theorem neg_one_lt_mean_tieWeight {π : (graph d).PositionalStrategy} {mean bias : Vertex d → ℝ}
    (h : IsMeanBias (tieWeight d) π mean bias) (v : Vertex d) : -1 < mean v :=
  h.lt_mean_of_forall (fun _ => neg_one_le_tieWeight _) (exists_tieWeight_gt π) v

/-! ### The ties are decided by the tie-breaking weights -/

/-- **The bias at the root of a complete lane**: if every vertex of a lane advances, the root
has the mean of the head of its block, and its bias is the sum of the five advances, minus five
times that mean, plus the bias of the head. -/
theorem bias_lane_zero_of_advance {w : Move d → ℝ} {π : (graph d).PositionalStrategy}
    {mean bias : Vertex d → ℝ} (h : IsMeanBias w π mean bias) {r : Side} {k : Fin (r.size d)}
    {q : Bool} (hl : ∀ j, (π (.lane r k q j)).1 = .advance r k q j) :
    mean (.lane r k q 0) = mean (.head r k) ∧
      bias (.lane r k q 0) = w (.advance r k q 0) + w (.advance r k q 1) +
        w (.advance r k q 2) + w (.advance r k q 3) + w (.advance r k q 4) -
          5 * mean (.head r k) + bias (.head r k) := by
  have hn : ∀ j, π.next (.lane r k q j) = advanceTarget r k q j := fun j => by
    change Move.target (π _).1 = _
    rw [hl]
    rfl
  have n0 : π.next (.lane r k q 0) = .lane r k q 1 := hn 0
  have n1 : π.next (.lane r k q 1) = .lane r k q 2 := hn 1
  have n2 : π.next (.lane r k q 2) = .lane r k q 3 := hn 2
  have n3 : π.next (.lane r k q 3) = .lane r k q 4 := hn 3
  have n4 : π.next (.lane r k q 4) = .head r k := hn 4
  have m0 := h.mean_next (.lane r k q 0)
  have m1 := h.mean_next (.lane r k q 1)
  have m2 := h.mean_next (.lane r k q 2)
  have m3 := h.mean_next (.lane r k q 3)
  have m4 := h.mean_next (.lane r k q 4)
  have b0 := h.bias_eq (.lane r k q 0)
  have b1 := h.bias_eq (.lane r k q 1)
  have b2 := h.bias_eq (.lane r k q 2)
  have b3 := h.bias_eq (.lane r k q 3)
  have b4 := h.bias_eq (.lane r k q 4)
  rw [n0] at m0 b0
  rw [n1] at m1 b1
  rw [n2] at m2 b2
  rw [n3] at m3 b3
  rw [n4] at m4 b4
  rw [hl] at b0 b1 b2 b3 b4
  exact ⟨by linarith, by linarith⟩

/-- **A reset tie is decided by the tie-breaking weights.**  If a positional strategy resets no
vertex of lane zero, then at a reset tie the reset beats the advance into a resetting vertex by
`1 + η'` for the mean `η' > -1` of the tie-breaking weights. -/
theorem appraisal_tieWeight_lt_of_resetTie {π : (graph d).PositionalStrategy}
    {mean bias : Vertex d → ℝ} (h : IsMeanBias (tieWeight d) π mean bias) {e : Move d}
    (he : ResetTie π e) (hfalse : ∀ r k j, (π (.lane r k false j)).1 ≠ .reset r k false j) :
    appraisal (graph d) (tieWeight d) mean bias e <
      appraisal (graph d) (tieWeight d) mean bias (π ((graph d).source e)).1 := by
  obtain ⟨r, k, p, j, j', rfl, ht, h1, h2⟩ := he
  cases p
  · exact absurd h1 (hfalse r k j)
  have hj : (j : ℕ) + 1 < 5 := by
    by_contra hj
    change advanceTarget r k true j = _ at ht
    rw [advanceTarget, dite_eq_right hj] at ht
    cases ht
  have hnext : π.next (.lane r k true j') = .head r k := by
    change Move.target (π _).1 = _
    rw [h2]
    rfl
  have hb := h.bias_eq (.lane r k true j')
  have hm := h.mean_next (.lane r k true j')
  rw [hnext, h2] at hb
  rw [hnext] at hm
  have hη := neg_one_lt_mean_tieWeight h (.head r k)
  change appraisal (graph d) (tieWeight d) mean bias (.advance r k true j) <
    appraisal (graph d) (tieWeight d) mean bias (π (.lane r k true j)).1
  rw [h1]
  simp only [appraisal]
  rw [ht]
  change tieWeight d (.advance r k true j) - mean (.lane r k true j') + bias (.lane r k true j') <
    tieWeight d (.reset r k true j) - mean (.head r k) + bias (.head r k)
  simp only [tieWeight, hj, ite_true] at hb ⊢
  linarith

/-- **An entry tie is decided by the tie-breaking weights.**  The entry into a complete lane one
beats the entry into a complete lane zero by `1`, the tie-breaking weight of a complete lane one,
whatever the mean–bias pair of the tie-breaking weights. -/
theorem appraisal_tieWeight_lt_of_entryTie {π : (graph d).PositionalStrategy}
    {mean bias : Vertex d → ℝ} (h : IsMeanBias (tieWeight d) π mean bias) {e : Move d}
    (he : EntryTie π e) :
    appraisal (graph d) (tieWeight d) mean bias e <
      appraisal (graph d) (tieWeight d) mean bias (π ((graph d).source e)).1 := by
  obtain ⟨r, k, rfl, hhead, hlane⟩ := he
  change appraisal (graph d) (tieWeight d) mean bias (.enter r k false) <
    appraisal (graph d) (tieWeight d) mean bias (π (.head r k)).1
  rw [hhead]
  obtain ⟨m1, b1⟩ := bias_lane_zero_of_advance h (hlane true)
  obtain ⟨m0, b0⟩ := bias_lane_zero_of_advance h (hlane false)
  change tieWeight d (.enter r k false) - mean (.lane r (cyclicSucc k) false 0) +
      bias (.lane r (cyclicSucc k) false 0) <
    tieWeight d (.enter r k true) - mean (.lane r (cyclicSucc k) true 0) +
      bias (.lane r (cyclicSucc k) true 0)
  rw [m1, m0, b1, b0]
  simp only [tieWeight, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, ite_true,
    Bool.false_eq_true, ite_false]
  norm_num

variable (d) in
/-- The shape after one step of the run: on both rings the lap of the word of zeros with opposite
suffix length one, closed on ring `A` and open on ring `B`, and the opening private gates. -/
def oneStepShape : Shape d :=
  pairShape (fun _ => false) 1 true (fun _ => false) 1 false .opening

/-- **A gate tie after one step is decided by the tie-breaking weights.**  After one step the
vertices of lane zero, the roots of lane one of ring `B` and the heads move along moves of
tie-breaking weight `0` and stay among themselves, so the mean of the tie-breaking weights
vanishes there and the bias is constant along these moves; the two targets of a private gate then
have the bias of the head of `B_0`, and the first move wins by its weight `1`. -/
theorem appraisal_tieWeight_lt_of_gateTie_one {mean bias : Vertex d → ℝ}
    (h : IsMeanBias (tieWeight d) (oneStepShape d).strategy mean bias) {e : Move d}
    (he : GateTie (oneStepShape d).strategy e) :
    appraisal (graph d) (tieWeight d) mean bias e <
      appraisal (graph d) (tieWeight d) mean bias
        ((oneStepShape d).strategy ((graph d).source e)).1 := by
  set σ := oneStepShape d with hσ
  have hA : σ.ring .a = .lap (fun _ => false) 1 true := rfl
  have hB : σ.ring .b = .lap (fun _ => false) 1 false := rfl
  have hlane : ∀ (r : Side) (k : Fin (r.size d)) (j : Fin 5),
      σ.move (.lane r k false j) = .advance r k false j := fun r k j => by
    cases r
    · rw [Shape.move_lane_of_lap hA, ite_eq_left (Or.inl rfl)]
    · rw [Shape.move_lane_of_lap hB, ite_eq_left (Or.inl rfl)]
  have hroot : ∀ k, σ.move (.lane .b k true 0) = .reset .b k true 0 := fun k => by
    rw [Shape.move_lane_of_lap hB, ite_eq_right (by simp)]
  have hheadA : ∀ k, σ.move (.head .a k) = .enter .a k false := fun k => by
    rw [Shape.move_head_of_lap hA, ite_eq_left (Or.inl rfl)]
  have hheadB : ∀ k : Fin (Side.b.size d), (k : ℕ) + 1 < 3 * d →
      σ.move (.head .b k) = .enter .b k false := fun k hk => by
    rw [Shape.move_head_of_lap hB, ite_eq_left (Or.inr (show (k : ℕ) + 1 < Side.b.size d from hk))]
  have hlastB : ∀ k : Fin (Side.b.size d), ¬(k : ℕ) + 1 < 3 * d →
      σ.move (.head .b k) = .headExit .b k := fun k hk => by
    rw [Shape.move_head_of_lap hB, ite_eq_right (by simpa using hk)]
  set S : Set (Vertex d) := {v | (∃ (r : Side) (k : Fin (r.size d)) (j : Fin 5),
    v = .lane r k false j) ∨ (∃ k, v = .lane .b k true 0) ∨ ∃ (r : Side) (k : Fin (r.size d)),
      v = .head r k} with hS
  have hlaneS : ∀ (r : Side) (k : Fin (r.size d)) (j : Fin 5), (.lane r k false j : Vertex d) ∈ S :=
    fun r k j => Or.inl ⟨r, k, j, rfl⟩
  have hheadS : ∀ (r : Side) (k : Fin (r.size d)), (.head r k : Vertex d) ∈ S :=
    fun r k => Or.inr (Or.inr ⟨r, k, rfl⟩)
  have hclosed : ∀ v ∈ S, σ.strategy.next v ∈ S := by
    rintro v (⟨r, k, j, rfl⟩ | ⟨k, rfl⟩ | ⟨r, k, rfl⟩)
    · rw [Shape.next_strategy, hlane]
      change advanceTarget r k false j ∈ S
      unfold advanceTarget
      split_ifs
      · exact hlaneS _ _ _
      · exact hheadS _ _
    · rw [Shape.next_strategy, hroot]
      exact hheadS _ _
    · cases r with
      | a =>
        rw [Shape.next_strategy, hheadA]
        exact hlaneS _ _ _
      | b =>
        by_cases hk : (k : ℕ) + 1 < 3 * d
        · rw [Shape.next_strategy, hheadB k hk]
          exact hlaneS _ _ _
        · rw [Shape.next_strategy, hlastB k hk]
          exact hheadS _ _
  have hzero : ∀ v ∈ S, tieWeight d (σ.strategy v).1 = 0 := by
    rintro v (⟨r, k, j, rfl⟩ | ⟨k, rfl⟩ | ⟨r, k, rfl⟩)
    · rw [Shape.strategy_apply, hlane]
      simp [tieWeight]
    · rw [Shape.strategy_apply, hroot]
      rfl
    · cases r with
      | a =>
        rw [Shape.strategy_apply, hheadA]
        rfl
      | b =>
        by_cases hk : (k : ℕ) + 1 < 3 * d
        · rw [Shape.strategy_apply, hheadB k hk]
          rfl
        · rw [Shape.strategy_apply, hlastB k hk]
          rfl
  have hmean : ∀ v ∈ S, mean v = 0 := fun v hv => h.mean_eq_zero_of_mapsTo hclosed hzero hv
  have hstep : ∀ v ∈ S, bias v = bias (σ.strategy.next v) := fun v hv => by
    have := h.bias_eq v
    rw [hzero v hv, hmean v hv] at this
    linarith
  -- the roots of `B` have the bias of their head
  have hrootB : ∀ (k : Fin (Side.b.size d)) (q : Bool),
      bias (.lane .b k q 0) = bias (.head .b k) := by
    intro k q
    cases q
    · have hn : ∀ j, σ.strategy.next (.lane .b k false j) = advanceTarget .b k false j :=
        fun j => by rw [Shape.next_strategy, hlane]; rfl
      have e : ∀ j, bias (.lane .b k false j) = bias (advanceTarget .b k false j) := fun j => by
        rw [hstep _ (hlaneS _ _ j), hn]
      rw [e 0, show advanceTarget .b k false 0 = .lane .b k false 1 from rfl, e 1,
        show advanceTarget .b k false 1 = .lane .b k false 2 from rfl, e 2,
        show advanceTarget .b k false 2 = .lane .b k false 3 from rfl, e 3,
        show advanceTarget .b k false 3 = .lane .b k false 4 from rfl, e 4]
      rfl
    · rw [hstep _ (Or.inr (Or.inl ⟨k, rfl⟩)), Shape.next_strategy, hroot]
      rfl
  obtain ⟨i, p, j, rfl, hg⟩ := he
  have hd : 0 < 3 * d := by have := i.isLt; omega
  -- the heads of `B` share one bias
  have hheads : ∀ (m : ℕ) (hm : m < 3 * d),
      bias (.head .b ⟨m, hm⟩) = bias (.head .b ⟨0, hd⟩) := by
    intro m
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih =>
      intro hm
      have hm' : m < Side.b.size d := by simp only [Side.size_b]; omega
      have hsucc : cyclicSucc (⟨m, hm'⟩ : Fin (Side.b.size d)) = ⟨m + 1, hm⟩ :=
        Fin.ext (by rw [val_cyclicSucc, ite_eq_left (show m + 1 < Side.b.size d from hm)])
      have e1 : bias (.head .b ⟨m, hm'⟩) = bias (.head .b ⟨m + 1, hm⟩) := by
        rw [hstep _ (hheadS .b ⟨m, hm'⟩), Shape.next_strategy, hheadB ⟨m, hm'⟩ hm]
        change bias (.lane .b (cyclicSucc ⟨m, hm'⟩) false 0) = _
        rw [hrootB, hsucc]
      rw [← e1, ih hm']
  have hheads' : ∀ k : Fin (Side.b.size d), bias (.head .b k) = bias (.head .b ⟨0, hd⟩) :=
    fun k => hheads k.1 k.2
  have hrootS : ∀ (k : Fin (Side.b.size d)) (q : Bool), (.lane .b k q 0 : Vertex d) ∈ S := by
    intro k q
    cases q
    · exact hlaneS _ _ _
    · exact Or.inr (Or.inl ⟨k, rfl⟩)
  change appraisal (graph d) (tieWeight d) mean bias (.laneGateMove i p j true) <
    appraisal (graph d) (tieWeight d) mean bias (σ.strategy (.laneGate i p j)).1
  rw [hg]
  change tieWeight d (.laneGateMove i p j true) - mean (.lane .b (firstBlock i) (!p) 0) +
      bias (.lane .b (firstBlock i) (!p) 0) <
    tieWeight d (.laneGateMove i p j false) - mean (.lane .b (middleBlock i) p 0) +
      bias (.lane .b (middleBlock i) p 0)
  rw [hmean _ (hrootS _ _), hmean _ (hrootS _ _), hrootB, hrootB, hheads' (firstBlock i),
    hheads' (middleBlock i)]
  simp [tieWeight]

/-- After one step the shape is `Maths.HowardGated.oneStepShape`. -/
theorem lexRunData_one_fst : (lexRunData d 1).1 = (oneStepShape d).strategy := by
  have hP : 0 < passages d := Nat.pos_of_ne_zero passages_ne_zero
  rw [show (1 : ℕ) = 3 * 0 + 1 from rfl, lexRunData_three_mul_add_one hP,
    lexPassageShape_one_of_even rfl]
  have hw : word 0 = fun _ => false := funext fun i => by simp [word]
  rw [hw]
  rfl

/-- At the start no vertex of lane zero resets. -/
theorem startShape_move_ne_reset (r : Side) (k : Fin (r.size d)) (j : Fin 5) :
    (startShape d).move (.lane r k false j) ≠ .reset r k false j := by
  cases r <;> simp [Shape.move, startShape, RingShape.exits]

/-- After one step no vertex of lane zero resets. -/
theorem oneStepShape_move_ne_reset (r : Side) (k : Fin (r.size d)) (j : Fin 5) :
    (oneStepShape d).move (.lane r k false j) ≠ .reset r k false j := by
  cases r
  · rw [Shape.move_lane_of_lap (show (oneStepShape d).ring .a = .lap (fun _ => false) 1 true
      from rfl), ite_eq_left (Or.inl rfl)]
    exact fun h => by cases h
  · rw [Shape.move_lane_of_lap (show (oneStepShape d).ring .b = .lap (fun _ => false) 1 false
      from rfl), ite_eq_left (Or.inl rfl)]
    exact fun h => by cases h

/-! ### The ties of the run -/

/-- The ties of the run of the lexicographic rule after `t` steps, for its strategy `π`: reset ties
during the first two steps, gate ties at the second step, and entry ties. -/
def RunTie (t : ℕ) (π : (graph d).PositionalStrategy) (e : Move d) : Prop :=
  t ≤ 1 ∧ ResetTie π e ∨ t = 1 ∧ GateTie π e ∨ EntryTie π e

/-- **The ties of the run, vertex by vertex**: at every vertex of every strategy of the run of the
lexicographic rule but the last, the move of the next strategy is a lexicographic choice whose ties
are ties of the run. -/
theorem isLexChoiceTie_lexRun (hd : 2 ≤ d) {t : ℕ} (ht : t < runLength d) (v : Vertex d) :
    IsLexChoiceTie (weight d) (RunTie t (lexRunData d t).1) (lexRunData d t).2.1
      (lexRunData d t).2.2 (lexRunData d t).1 (lexRunData d (t + 1)).1 v := by
  have hd0 : d ≠ 0 := by omega
  have hentry : ∀ μ (π : (graph d).PositionalStrategy) (t : ℕ) e, 0 < μ → IsTie μ π e →
      RunTie t π e := fun μ π t e hμ he =>
    Or.inr (Or.inr (he.resolve_left fun h => hμ.ne' h.1))
  rcases lexRun_cases (d := d) t with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨s, hs, rfl⟩
  · rw [lexRunData_three_mul hn]
    have hT : ∀ e, (baseMean d n = 0 ∧ ResetTie (lexBaseShape d n).strategy e ∨
        EntryTie (lexBaseShape d n).strategy e) →
          RunTie (3 * n) (lexBaseShape d n).strategy e := by
      rintro e (⟨h0, h⟩ | h)
      · have hn0 : n = 0 := by
          by_contra hn0
          exact (baseMean_pos hd0 hn hn0).ne' h0
        exact Or.inl ⟨by omega, h⟩
      · exact Or.inr (Or.inr h)
    rcases Nat.lt_or_ge n (passages d) with hlt | hge
    · rw [lexRunData_three_mul_add_one hlt]
      exact (isLexChoiceTie_lexBaseShape hd0 hn v).mono hT
    · obtain rfl : n = passages d := by omega
      rw [lexRunData_final le_rfl (by norm_num), lexFinalShape_one]
      exact (isLexChoiceTie_lexBaseShape hd0 hn v).mono hT
  · rw [lexRunData_three_mul_add_one hn, show 3 * n + 1 + 1 = 3 * n + 2 by ring,
      lexRunData_three_mul_add_two hn]
    refine (isLexChoiceTie_lexPassageShape_one hd0 hn v).mono fun e he => ?_
    rcases he with ⟨h0, hr | hg⟩ | he
    · have hn0 : n = 0 := by
        by_contra hn0
        exact (baseMean_pos hd0 hn.le hn0).ne' h0
      exact Or.inl ⟨by omega, hr⟩
    · have hn0 : n = 0 := by
        by_contra hn0
        exact (baseMean_pos hd0 hn.le hn0).ne' h0
      exact Or.inr (Or.inl ⟨by omega, hg⟩)
    · exact Or.inr (Or.inr he)
  · rw [lexRunData_three_mul_add_two hn, show 3 * n + 2 + 1 = 3 * (n + 1) by ring,
      lexRunData_three_mul (by omega)]
    exact (isLexChoiceTie_lexPassageShape_two hd0 hn v).mono fun e he =>
      hentry _ _ _ e (baseMean_pos hd0 (by omega) (by omega)) he
  · have hs5 : s ≤ 5 := by simp only [runLength] at ht; omega
    have hP := baseMean_pos hd0 le_rfl (passages_ne_zero (d := d))
    have hρ := tailMean_pos (d := d)
    rw [show 3 * passages d + s + 1 = 3 * passages d + (s + 1) by ring]
    rcases (show s ≤ 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 by omega) with h | rfl | rfl | rfl
    · rw [lexRunData_final hs (by omega), lexRunData_final (by omega) (by omega)]
      have hμ : 0 < lexFinalMean d s := by
        rw [lexFinalMean, ite_eq_left h, ← lexFinalMean_one, lexFinalMean,
          ite_eq_left (by norm_num)] at *
        exact hP
      exact (isLexChoiceTie_lexFinalShape hd0 hs h v).mono fun e he => hentry _ _ _ e hμ he
    · rw [lexRunData_final hs le_rfl, lexRunData_four hd0]
      simp only [lexFinalShape, lexFinalMean, lexFinalBias, show ¬(3 ≤ 2) by norm_num,
        ite_false]
      exact (isLexChoiceTie_toExcept hd _ (by simp only; omega) v).mono fun e he =>
        hentry _ _ _ e hρ he
    · rw [lexRunData_four hd0, lexRunData_tail (by norm_num), finalShape_five]
      exact (isLexChoiceTie_fromExcept hd _ (by simp only; omega) v).mono fun e he =>
        hentry _ _ _ e hρ he
    · rw [lexRunData_tail le_rfl, lexRunData_tail (by norm_num)]
      exact (isLexChoiceTie_finalShape_five hd v).mono fun e he =>
        hentry _ _ _ e (by rw [finalMean_of_four_le (by norm_num)]; exact hρ) he

/-- **The ties of the last strategy**: at every vertex of the last strategy of the run every other
move has a smaller key or ties with the move of the strategy in an entry tie. -/
theorem isLexChoiceTie_lexRun_runLength (hd : 2 ≤ d) (v : Vertex d) :
    IsLexChoiceTie (weight d) (RunTie (runLength d) (lexRunData d (runLength d)).1)
      (lexRunData d (runLength d)).2.1 (lexRunData d (runLength d)).2.2
      (lexRunData d (runLength d)).1 (lexRunData d (runLength d)).1 v := by
  have hρ : 0 < finalMean d 6 := by
    rw [finalMean_of_four_le (by norm_num)]
    exact tailMean_pos
  rw [runLength, lexRunData_tail (by norm_num)]
  exact (isLexChoiceTie_finalShape_six hd v).mono fun e he =>
    Or.inr (Or.inr (he.resolve_left fun h => hρ.ne' h.1))

/-- **Every tie of the run is decided by the tie-breaking weights** in favour of the move of the
strategy, for every mean–bias pair of the tie-breaking weights. -/
theorem appraisal_tieWeight_lt_of_runTie {t : ℕ} {mean bias : Vertex d → ℝ}
    (h : IsMeanBias (tieWeight d) (lexRunData d t).1 mean bias) {e : Move d}
    (he : RunTie t (lexRunData d t).1 e) :
    appraisal (graph d) (tieWeight d) mean bias e <
      appraisal (graph d) (tieWeight d) mean bias ((lexRunData d t).1 ((graph d).source e)).1 := by
  rcases he with ⟨ht, hr⟩ | ⟨rfl, hg⟩ | he
  · refine appraisal_tieWeight_lt_of_resetTie h hr fun r k j => ?_
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · rw [lexRunData_zero]
      exact startShape_move_ne_reset r k j
    · rw [lexRunData_one_fst]
      exact oneStepShape_move_ne_reset r k j
  · rw [lexRunData_one_fst] at h hg ⊢
    exact appraisal_tieWeight_lt_of_gateTie_one h hg
  · exact appraisal_tieWeight_lt_of_entryTie h he

/-! ### The perturbation lemma -/

/-- The weights lie in `(1/Q) ℤ` for `Q = d 2^(d+1)`. -/
theorem exists_int_gatedScale_mul_weight (hd : d ≠ 0) (e : Move d) :
    ∃ z : ℤ, (gatedScale d : ℝ) * weight d e = z := by
  obtain ⟨k, -, hk⟩ := exists_nat_intWeight hd e
  refine ⟨k - 1 - gatedScale d * 256 * d, ?_⟩
  have h := congrFun (intWeight_eq (d := d)) e
  rw [hk] at h
  push_cast
  linarith

/-- The weights are at most `256 d` in absolute value. -/
theorem abs_weight_le (hd : d ≠ 0) (e : Move d) : |weight d e| ≤ 256 * d := by
  obtain ⟨k, hk0, hk⟩ := exists_nat_intWeight hd e
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  have hQ := gatedScale_pos hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd
  have hlow : 0 ≤ (gatedScale d : ℝ) * (weight d e + 256 * d) := by
    unfold intWeight at hk
    linarith
  have hlow' : -(256 * (d : ℝ)) ≤ weight d e := by
    have := (mul_nonneg_iff_of_pos_left hQ).1 hlow
    linarith
  rw [abs_le]
  exact ⟨hlow', by linarith [weight_le e]⟩

/-- The tie-breaking weights are at most `5` in absolute value. -/
theorem abs_tieWeight_le (e : Move d) : |tieWeight d e| ≤ 5 := by
  rw [abs_le]
  cases e <;> simp only [tieWeight] <;> (try split_ifs) <;> norm_num

/-- The tie-breaking weights are integers. -/
theorem exists_int_tieWeight (e : Move d) : ∃ z : ℤ, tieWeight d e = z := by
  cases e with
  | advance r k p j =>
    simp only [tieWeight]
    split_ifs
    exacts [⟨-1, by norm_num⟩, ⟨5, by norm_num⟩, ⟨0, by norm_num⟩]
  | laneGateMove i p j second =>
    simp only [tieWeight]
    split_ifs
    exacts [⟨0, by norm_num⟩, ⟨1, by norm_num⟩]
  | headGateMove i second =>
    simp only [tieWeight]
    split_ifs
    exacts [⟨0, by norm_num⟩, ⟨1, by norm_num⟩]
  | reset r k p j => exact ⟨0, by simp [tieWeight]⟩
  | exit r k p j => exact ⟨0, by simp [tieWeight]⟩
  | enter r k p => exact ⟨0, by simp [tieWeight]⟩
  | headExit r k => exact ⟨0, by simp [tieWeight]⟩

/-- **The perturbation lemma.**  Let `d ≥ 2`.  For every perturbation `0 < δ` with
`δ · 30 Q (55d)² < 1`, where `Q = d 2^(d+1)`, the strategies of the run of the lexicographic rule
on the gated two-ring instance have mean–bias pairs for the perturbed weights `w + δχ` such that,
at every vertex of every strategy but the last, the move of the next strategy lexicographically
dominates every other move, and at every vertex of the last strategy its own move
lexicographically dominates every other move. -/
theorem lexDominates_perturbedWeight (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ)
    (hsmall : δ * (30 * gatedScale d * (55 * d) ^ 2) < 1) :
    ∃ mean bias : ℕ → Vertex d → ℝ,
      (∀ t ≤ runLength d,
        IsMeanBias (perturbedWeight d δ) (lexRunData d t).1 (mean t) (bias t)) ∧
      (∀ t < runLength d, ∀ e, e ≠ ((lexRunData d (t + 1)).1 ((graph d).source e)).1 →
        LexDominates (perturbedWeight d δ) (lexRunData d t).1 (mean t) (bias t)
          ((lexRunData d (t + 1)).1 ((graph d).source e)).1 e) ∧
      ∀ e, e ≠ ((lexRunData d (runLength d)).1 ((graph d).source e)).1 →
        LexDominates (perturbedWeight d δ) (lexRunData d (runLength d)).1
          (mean (runLength d)) (bias (runLength d))
          ((lexRunData d (runLength d)).1 ((graph d).source e)).1 e := by
  have hd0 : d ≠ 0 := by omega
  choose mean' bias' hχ using fun t => exists_isMeanBias (tieWeight d) (lexRunData d t).1
  -- the strategy whose moves are compared at time `t`: the next one, or the last one
  set next : ℕ → (graph d).PositionalStrategy := fun t =>
    if t < runLength d then (lexRunData d (t + 1)).1 else (lexRunData d t).1 with hnext
  have hchoice : ∀ t ≤ runLength d, ∀ v, IsLexChoiceTie (weight d) (RunTie t (lexRunData d t).1)
      (lexRunData d t).2.1 (lexRunData d t).2.2 (lexRunData d t).1 (next t) v := by
    intro t ht v
    by_cases hlt : t < runLength d
    · simp only [hnext, ite_eq_left hlt]
      exact isLexChoiceTie_lexRun hd hlt v
    · obtain rfl : t = runLength d := by omega
      simp only [hnext, lt_irrefl, ite_false]
      exact isLexChoiceTie_lexRun_runLength hd v
  have hcond : ∀ t ≤ runLength d, ∀ e, e ≠ (next t ((graph d).source e)).1 →
      lexKey (graph d) (weight d) (lexRunData d t).2.1 (lexRunData d t).2.2 e <
          lexKey (graph d) (weight d) (lexRunData d t).2.1 (lexRunData d t).2.2
            (next t ((graph d).source e)).1 ∨
        lexKey (graph d) (weight d) (lexRunData d t).2.1 (lexRunData d t).2.2 e =
            lexKey (graph d) (weight d) (lexRunData d t).2.1 (lexRunData d t).2.2
              (next t ((graph d).source e)).1 ∧
          appraisal (graph d) (tieWeight d) (mean' t) (bias' t) e <
            appraisal (graph d) (tieWeight d) (mean' t) (bias' t)
              (next t ((graph d).source e)).1 := by
    intro t ht e hne
    rcases (hchoice t ht _).lexKey_lt_or rfl hne with hlt | ⟨heq, hT, hkept⟩
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      rw [hkept]
      exact appraisal_tieWeight_lt_of_runTie (hχ t) hT
  have hQ : 0 < gatedScale d := by
    unfold gatedScale
    positivity
  have hsmall' : δ * (6 * gatedScale d * Fintype.card (Vertex d) ^ 2 * 5) < 1 := by
    rw [card_vertex]
    push_cast
    linarith
  have hdom : ∀ t ≤ runLength d, ∀ e, e ≠ (next t ((graph d).source e)).1 →
      LexDominates (perturbedWeight d δ) (lexRunData d t).1
        (fun v => (lexRunData d t).2.1 v + δ * mean' t v)
        (fun v => (lexRunData d t).2.2 v + δ * bias' t v)
        (next t ((graph d).source e)).1 e := fun t ht e hne =>
    lexDominates_add_smul_of_int (isMeanBias_lexRun hd0 ht) (hasDistinctCycleMeans_lexRun hd0 ht)
      (hχ t) hQ (exists_int_gatedScale_mul_weight hd0) abs_tieWeight_le hδ hsmall'
      (hcond t ht e hne)
  refine ⟨fun t v => (lexRunData d t).2.1 v + δ * mean' t v,
    fun t v => (lexRunData d t).2.2 v + δ * bias' t v,
    fun t ht => (isMeanBias_lexRun hd0 ht).add_smul (hχ t) δ, fun t ht e hne => ?_,
    fun e hne => ?_⟩
  · have := hdom t ht.le e
    simp only [hnext, ite_eq_left ht] at this
    exact this hne
  · have := hdom (runLength d) le_rfl e
    simp only [hnext, lt_irrefl, ite_false] at this
    exact this hne

/-- **The perturbation lemma for small perturbations.**  Let `d ≥ 2`.  The conclusion of
`Maths.HowardGated.lexDominates_perturbedWeight` holds for every small enough `δ > 0`. -/
theorem eventually_lexDominates_perturbedWeight (hd : 2 ≤ d) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ mean bias : ℕ → Vertex d → ℝ,
      (∀ t ≤ runLength d,
        IsMeanBias (perturbedWeight d δ) (lexRunData d t).1 (mean t) (bias t)) ∧
      (∀ t < runLength d, ∀ e, e ≠ ((lexRunData d (t + 1)).1 ((graph d).source e)).1 →
        LexDominates (perturbedWeight d δ) (lexRunData d t).1 (mean t) (bias t)
          ((lexRunData d (t + 1)).1 ((graph d).source e)).1 e) ∧
      ∀ e, e ≠ ((lexRunData d (runLength d)).1 ((graph d).source e)).1 →
        LexDominates (perturbedWeight d δ) (lexRunData d (runLength d)).1
          (mean (runLength d)) (bias (runLength d))
          ((lexRunData d (runLength d)).1 ((graph d).source e)).1 e := by
  have hc : (0 : ℝ) < 30 * gatedScale d * (55 * d) ^ 2 := by
    have := gatedScale_pos (d := d) (by omega)
    have : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    positivity
  filter_upwards [Ioo_mem_nhdsGT (inv_pos.2 hc)] with δ hδ
  refine lexDominates_perturbedWeight hd hδ.1 ?_
  have := mul_lt_mul_of_pos_right hδ.2 hc
  rwa [inv_mul_cancel₀ hc.ne'] at this

/-- **The perturbed run of the lexicographic rule.**  Let `d ≥ 2`.  For every small enough
`δ > 0`, the strategies of the run of the lexicographic rule on the gated two-ring instance form,
with some mean–bias pairs, a run of `6 · 2^d + 3` steps of the lexicographic rule for the perturbed
weights `w + δχ`, in which at every step the move of the next strategy is the strict
lexicographic maximizer at every vertex, and no lexicographic step leaves the last strategy. -/
theorem eventually_isLexRun_perturbedWeight (hd : 2 ≤ d) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ mean bias : ℕ → Vertex d → ℝ,
      IsLexRun (perturbedWeight d δ) (fun t => (lexRunData d t).1) mean bias (6 * 2 ^ d + 3) ∧
      (∀ t < 6 * 2 ^ d + 3, ∀ v,
        IsStrictLexMax (perturbedWeight d δ) (mean t) (bias t) (lexRunData d (t + 1)).1 v) ∧
      ∀ choice', ¬IsLexStep (perturbedWeight d δ) (lexRunData d (6 * 2 ^ d + 3)).1
        (mean (6 * 2 ^ d + 3)) (bias (6 * 2 ^ d + 3)) choice' := by
  have hd0 : d ≠ 0 := by omega
  filter_upwards [eventually_lexDominates_perturbedWeight hd] with δ h
  obtain ⟨mean, bias, hpair, hstep, hstop⟩ := h
  refine ⟨mean, bias, ?_⟩
  rw [← runLength_eq]
  have hmax : ∀ t < runLength d, ∀ v,
      IsStrictLexMax (perturbedWeight d δ) (mean t) (bias t) (lexRunData d (t + 1)).1 v :=
    fun t ht v e he hne => (hstep t ht e (he ▸ hne)).lexKey_lt (hpair t ht.le) |>.trans_eq
      (by rw [he])
  refine ⟨⟨hpair, fun t ht => ?_⟩, hmax, not_isLexStep_of_isStrictLexMax (hpair _ le_rfl)
    fun v e he hne => (hstop e (he ▸ hne)).lexKey_lt (hpair _ le_rfl) |>.trans_eq (by rw [he])⟩
  exact (isLexStep_and_forced_of_forall (hpair t ht.le) (fun v => Or.inl (hmax t ht v))
    ((isLexStep_lexRun hd ht).1.ne (isMeanBias_lexRun hd0 ht.le))).1

end Maths.HowardGated
