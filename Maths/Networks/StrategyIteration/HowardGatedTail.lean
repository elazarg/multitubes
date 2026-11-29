/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.StrategyIteration.HowardGatedClose
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Bound
import Mathlib.Tactic.LinearCombination

/-!
# The gated two-ring instance: the strategies at the end of the run

The last three strategies of the run on the gated two-ring instance
(`Maths.HowardGated.runStrategy`) have the shape `Maths.HowardGated.tailShape a s g`: ring `A`
holds the open lap of a word `a` with opposite suffix length `s`, ring `B` has the shape
`Maths.HowardGated.tailRingB`, in which both lanes of every block advance throughout and the
heads of `B_(2d-1), …, B_(3d-2)` enter lane zero while the other heads enter lane one, and the
private gates follow `g`.  This file gives their mean–bias pairs, their closed walks, and the
comparisons of appraisals that make the last steps of the run forced and the last strategy
stable.

**The closed walk of ring `B`.**  It uses lane one in the first and middle groups, whose last
weights are `0`, and lane zero in the last group, whose last weights are `16 + ε`, so its mean is
`ρ = (16 + ε) / 18` (`Maths.HowardGated.tailMean`).  Normalized to `0` at the root of lane one of
`B_0`, the root entered at block `k` has bias `Y_k = 6kρ - 18 (k - 2d)⁺ ρ`
(`Maths.HowardGated.tailRoot`), the head of block `k` has bias `Y_(k+1) - ρ`, and the vertex
`(p, j)` of block `k` has bias `Y_(k+1) - ρ + r^p - (5 - j)ρ` (`Maths.HowardGated.tailLane`), since
both of its lanes advance all the way.  The private gate of `(p, j)` of `A_i` then has bias
`K_i + j - ρ + 6iρ` plus `8` on its second move and `6dρ + r^p_(d+i)` on its first, and the gate
of the head of `A_i` has bias `K_i + 24 - 2ρ + 6iρ` plus `8` or `6dρ`
(`Maths.HowardGated.tailLaneGate_eq`, `Maths.HowardGated.tailHeadGate_eq`).  The play from every
vertex reaches the last head of `B` (`Maths.HowardGated.exists_iterate_tail_eq`), so the closed
walks have distinct means (`Maths.HowardGated.hasDistinctCycleMeans_tail`).

**The comparisons.**  Write `u = 6dρ`; for `d ≥ 2` it exceeds `8`
(`Maths.HowardGated.eight_lt_tailScore`).  In ring `B` every lane beats resetting, since
`24 - 16 - 4ρ > 0`, a head compares the last weights of two complete lanes, which favour its
current choice, and the exits are far below
(`Maths.HowardGated.biasChoice_tail_lane_b`, `Maths.HowardGated.biasChoice_tail_head_b`).  The
private gates of `Maths.HowardGated.GateShape.final` pick their better moves strictly: the first
move of a gate of lane one or of a head wins by `u - 8 > 0`, and the gate of lane zero takes the
better of `u - 16` and `8` (`Maths.HowardGated.biasChoice_tail_laneGate`,
`Maths.HowardGated.biasChoice_tail_headGate`).  Along the open lap of `A` the heads but the last
beat their exits by at least `64` (`Maths.HowardGated.tail_openHead_gt`), so its lanes are
complete or growing and its heads enter lane one once it is complete
(`Maths.HowardGated.biasChoice_tail_lane_a`, `Maths.HowardGated.biasChoice_tail_head_a_keep`,
`Maths.HowardGated.biasChoice_tail_head_a_switch`), while closing the lap at the last head would
cost at least `u - 6dμ_A - 1 > 0` (`Maths.HowardGated.biasChoice_tail_head_a_last`).

## Main definitions

* `Maths.HowardGated.tailRingB`, `Maths.HowardGated.tailShape`: the strategies at the end of the
  run.
* `Maths.HowardGated.tailMean`, `Maths.HowardGated.tailRoot`, `Maths.HowardGated.tailHead`,
  `Maths.HowardGated.tailLane`, `Maths.HowardGated.tailLaneGate`,
  `Maths.HowardGated.tailHeadGate`, `Maths.HowardGated.tailLast`, `Maths.HowardGated.tailBias`:
  their mean–bias pairs.
* `Maths.HowardGated.laneScore`, `Maths.HowardGated.headScore`: the scores of the moves the
  private gates take.

## Main results

* `Maths.HowardGated.biasChoice_lane_of_laneBias'`, `Maths.HowardGated.biasChoice_lane_full`,
  `Maths.HowardGated.biasChoice_head_keep`: further vertex conditions of forced bias steps.
* `Maths.HowardGated.isMeanBias_tail`, `Maths.HowardGated.hasDistinctCycleMeans_tail`: **the
  mean–bias pairs and closed walks at the end of the run**.
* `Maths.HowardGated.biasChoice_tail_lane_b`, `Maths.HowardGated.biasChoice_tail_head_b`,
  `Maths.HowardGated.biasChoice_tail_laneGate`, `Maths.HowardGated.biasChoice_tail_headGate`,
  `Maths.HowardGated.biasChoice_tail_lane_a`, `Maths.HowardGated.biasChoice_tail_head_a_keep`,
  `Maths.HowardGated.biasChoice_tail_head_a_switch`,
  `Maths.HowardGated.biasChoice_tail_head_a_last`: the comparisons at the end of the run.
* `Maths.HowardGated.not_hasBiasMove_of_forall_biasChoice`: a strategy satisfying the bias step
  condition towards itself admits no bias move.
* `Maths.HowardGated.biasChoiceTie_tail_head_b` and the other `biasChoiceTie` forms of these
  comparisons: the only ties at the end of the run are entry ties at the heads of `B`.

## Tags

Howard's algorithm, policy iteration, forced run, bias step, stationarity, binary counter
-/

@[expose] public section

noncomputable section

namespace Maths.HowardGated

open Finset Function EdgeGraph EdgeGraph.PositionalStrategy HowardIteration

variable {d : ℕ}

/-! ### More vertex conditions of forced bias steps -/

section BiasChoice

variable {σ σ' : Shape d} {μ : ℝ} {bias : Vertex d → ℝ}

/-- The bias step condition at a head that keeps its move `m`, which no move beats. -/
theorem biasChoice_head_keep {r : Side} {k : Fin (r.size d)} {m : Move d}
    (h' : σ'.move (.head r k) = m) (h : σ.move (.head r k) = m)
    (h1 : constAppraisal d μ bias (.enter r k false) ≤ constAppraisal d μ bias m)
    (h2 : constAppraisal d μ bias (.enter r k true) ≤ constAppraisal d μ bias m)
    (h3 : constAppraisal d μ bias (.headExit r k) ≤ constAppraisal d μ bias m) :
    BiasChoice μ bias σ σ' (.head r k) := by
  refine Or.inr ⟨h'.trans h.symm, ?_⟩
  rw [h]
  exact forall_source_eq_head.2 ⟨h1, h2, h3⟩

/-- **A lane vertex of a lap in a bias step, with the moves given, with its ties**: under the
hypotheses of `Maths.HowardGated.biasChoice_lane_of_laneBias'` the bias step condition holds with
ties only at the mean `0`. -/
theorem biasChoiceTie_lane_of_laneBias' {r : Side} {b : ℕ → Bool} {s : ℕ} {X H : ℕ → ℝ}
    {k : Fin (r.size d)} {p : Bool} (j : Fin 5)
    (hσ : σ.move (.lane r k p j) =
      if p = b (bitPos d r k) ∨ 5 ≤ (j : ℕ) + s then .advance r k p j else .reset r k p j)
    (hσ' : σ'.move (.lane r k p j) =
      if p = b (bitPos d r k) ∨ 5 ≤ (j : ℕ) + (s + 1) then .advance r k p j
      else .reset r k p j)
    (hlane : ∀ j' : Fin 5, bias (.lane r k p j') = laneBias d μ X H r b s k p j')
    (hhead : bias (.head r k) = H k) (hX : X k = H k + selReward d r b k - 5 * μ)
    (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) (hr : -16 ≤ lastReward d r k p)
    (hr' : -16 ≤ selReward d r b k)
    (hexit : constAppraisal d μ bias (.exit r k p j) <
      if p = b (bitPos d r k) then X k + j * μ
      else if 5 ≤ (j : ℕ) + (s + 1) then H k + lastReward d r k p - (5 - j) * μ
      else H k - 24 - μ) :
    BiasChoiceTie (fun _ => μ = 0) μ bias σ σ' (.lane r k p j) := by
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
    · rw [hσ', ite_eq_left (Or.inl hp)]
    · rw [hres, hadv, hX]
      linarith
    · rw [hadv]
      exact hexit
  · rw [ite_eq_right hp] at hexit
    by_cases hs : 5 ≤ (j : ℕ) + (s + 1)
    · rw [ite_eq_left hs] at hexit
      have hadv : constAppraisal d μ bias (.advance r k p j) =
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
      · rw [hσ', ite_eq_left (Or.inr hs)]
      · rw [hres, hadv]
        linarith
      · rw [hadv]
        exact hexit
    · rw [ite_eq_right hs] at hexit
      have hadv : constAppraisal d μ bias (.advance r k p j) = H k - 24 - 2 * μ := by
        rw [constAppraisal_advance, dite_eq_left (by omega), hlane, laneBias, ite_eq_right hp]
        rw [ite_eq_right (by change ¬5 ≤ (j : ℕ) + 1 + s; omega)]
        ring
      refine biasChoiceTie_lane_keep (m := .reset r k p j) ?_ ?_ (fun h => absurd rfl h)
        (fun _ => ?_) (fun _ => Or.inl ?_)
      · rw [hσ', ite_eq_right (not_or.2 ⟨hp, hs⟩)]
      · rw [hσ, ite_eq_right (not_or.2 ⟨hp, by omega⟩)]
      · rw [hres, hadv]
        exact lt_or_eq_and_of_le_of_pos hμ (by linarith) (fun hpos => by linarith) id
      · rw [hres]
        linarith

/-- **A lane vertex of a lap in a bias step, with the moves given.**  If the lane biases follow
`laneBias` with opposite suffix length `s`, the vertex `(p, j)` moves as in a lap of `b` with
opposite suffix length `s` under `σ` and `s + 1` under `σ'`, and its exit is worse than its move
under `σ'`, the bias step condition holds there. -/
theorem biasChoice_lane_of_laneBias' {r : Side} {b : ℕ → Bool} {s : ℕ} {X H : ℕ → ℝ}
    {k : Fin (r.size d)} {p : Bool} (j : Fin 5)
    (hσ : σ.move (.lane r k p j) =
      if p = b (bitPos d r k) ∨ 5 ≤ (j : ℕ) + s then .advance r k p j else .reset r k p j)
    (hσ' : σ'.move (.lane r k p j) =
      if p = b (bitPos d r k) ∨ 5 ≤ (j : ℕ) + (s + 1) then .advance r k p j
      else .reset r k p j)
    (hlane : ∀ j' : Fin 5, bias (.lane r k p j') = laneBias d μ X H r b s k p j')
    (hhead : bias (.head r k) = H k) (hX : X k = H k + selReward d r b k - 5 * μ)
    (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) (hr : -16 ≤ lastReward d r k p)
    (hr' : -16 ≤ selReward d r b k)
    (hexit : constAppraisal d μ bias (.exit r k p j) <
      if p = b (bitPos d r k) then X k + j * μ
      else if 5 ≤ (j : ℕ) + (s + 1) then H k + lastReward d r k p - (5 - j) * μ
      else H k - 24 - μ) :
    BiasChoice μ bias σ σ' (.lane r k p j) :=
  (biasChoiceTie_lane_of_laneBias' j hσ hσ' hlane hhead hX hμ hμ1 hr hr' hexit).biasChoice

/-- **A complete lane in a bias step, strictly**: under the hypotheses of
`Maths.HowardGated.biasChoice_lane_full` the advance beats the other moves strictly, so the bias
step condition holds with ties in any set. -/
theorem biasChoiceTie_lane_full {T : Move d → Prop}
    {r : Side} {k : Fin (r.size d)} {p : Bool} (j : Fin 5) {H : ℝ}
    (hσ' : σ'.move (.lane r k p j) = .advance r k p j)
    (hlane : ∀ j' : Fin 5, bias (.lane r k p j') = H + lastReward d r k p - (5 - j') * μ)
    (hhead : bias (.head r k) = H) (hμ : 0 ≤ μ) (hμ1 : μ < 2)
    (hr : -16 ≤ lastReward d r k p)
    (hexit : constAppraisal d μ bias (.exit r k p j) < H + lastReward d r k p - (5 - j) * μ) :
    BiasChoiceTie T μ bias σ σ' (.lane r k p j) := by
  have hj := j.isLt
  have hjμ0 : 0 ≤ (j : ℝ) * μ := mul_nonneg (Nat.cast_nonneg _) hμ
  have hadv : constAppraisal d μ bias (.advance r k p j) =
      H + lastReward d r k p - (5 - j) * μ := by
    rw [constAppraisal_advance]
    split_ifs with h4
    · rw [hlane]
      push_cast
      ring
    · rw [hhead, show (j : ℕ) = 4 by omega]
      push_cast
      ring
  refine biasChoiceTie_lane (m := .advance r k p j) hσ' (fun _ => ?_) (fun h => absurd rfl h)
    (fun _ => ?_)
  · rw [constAppraisal_reset, hhead, hadv]
    linarith
  · rw [hadv]
    exact hexit

/-- **A complete lane in a bias step.**  If the vertex `(p, j)` advances under `σ'`, the vertices
of its lane have biases `H + r^p - (5 - j')μ` for the bias `H` of its head, and its exit is worse
than its advance, the bias step condition holds there: the advance beats the reset by
`24 + r^p - (4 - j)μ > 0`. -/
theorem biasChoice_lane_full {r : Side} {k : Fin (r.size d)} {p : Bool} (j : Fin 5) {H : ℝ}
    (hσ' : σ'.move (.lane r k p j) = .advance r k p j)
    (hlane : ∀ j' : Fin 5, bias (.lane r k p j') = H + lastReward d r k p - (5 - j') * μ)
    (hhead : bias (.head r k) = H) (hμ : 0 ≤ μ) (hμ1 : μ < 2)
    (hr : -16 ≤ lastReward d r k p)
    (hexit : constAppraisal d μ bias (.exit r k p j) < H + lastReward d r k p - (5 - j) * μ) :
    BiasChoice μ bias σ σ' (.lane r k p j) :=
  (biasChoiceTie_lane_full (T := fun _ => True) (σ := σ) j hσ' hlane hhead hμ hμ1 hr
    hexit).biasChoice

/-- **Stationarity from the bias step condition.**  If a shape satisfies the bias step condition
towards itself at every vertex, for a mean–bias pair with constant mean, no vertex has a bias
move. -/
theorem not_hasBiasMove_of_forall_biasChoice
    (h : IsMeanBias (weight d) σ.strategy (fun _ => μ) bias)
    (hv : ∀ vertex, BiasChoice μ bias σ σ vertex) (vertex : Vertex d) :
    ¬HasBiasMove (graph d) (weight d) (fun _ => μ) bias vertex := by
  rintro ⟨e, he, -, hlt⟩
  have hself : constAppraisal d μ bias (σ.move vertex) = bias vertex := h.appraisal_self vertex
  change bias vertex < constAppraisal d μ bias e at hlt
  rcases hv vertex with hbest | ⟨-, hle⟩
  · by_cases heq : e = σ.move vertex
    · rw [heq, hself] at hlt
      exact lt_irrefl _ hlt
    · have := hbest e he heq
      linarith
  · have := hle e he
    linarith

end BiasChoice

/-- The lanes of a lap with opposite suffix length `5` are complete: the vertex `(p, j)` of block
`k` has bias `H_k + r^p - (5 - j)μ`. -/
theorem laneBias_five {μ : ℝ} {X H : ℕ → ℝ} {r : Side} {b : ℕ → Bool} {k : ℕ} {p : Bool}
    {j : ℕ} (hX : X k = H k + selReward d r b k - 5 * μ) :
    laneBias d μ X H r b 5 k p j = H k + lastReward d r k p - (5 - j) * μ := by
  unfold laneBias
  split_ifs with hp h5
  · rw [hX, selReward, ← hp]
    ring
  · ring
  · omega

/-! ### The strategies at the end of the run -/

variable (d) in
/-- The shape of ring `B` at the end of the run: both lanes of every block advance throughout,
and the head of block `k` enters lane one, except that the heads of `B_(2d-1), …, B_(3d-2)` enter
lane zero. -/
def tailRingB : RingShape d .b where
  lane _ _ := some 5
  head k := some (decide ((k : ℕ) + 1 < 2 * d ∨ (k : ℕ) + 1 = 3 * d))

/-- The shapes at the end of the run: ring `A` holds the open lap of the word `a` with opposite
suffix length `s`, ring `B` has the shape `tailRingB`, and the private gates follow `g`. -/
def tailShape (a : ℕ → Bool) (s : ℕ) (g : GateShape d) : Shape d where
  ring
    | .a => .lap a s false
    | .b => tailRingB d
  gate := g

/-- Under `tailRingB` every lane vertex of ring `B` advances. -/
theorem Shape.move_lane_of_tailRingB {σ : Shape d} (hσ : σ.ring .b = tailRingB d)
    (k : Fin (Side.b.size d)) (p : Bool) (j : Fin 5) :
    σ.move (.lane .b k p j) = .advance .b k p j := by
  simp [Shape.move, hσ, tailRingB]

/-- Under `tailRingB` the head of block `k` enters lane zero exactly when `2d ≤ k + 1 < 3d`. -/
theorem Shape.move_head_of_tailRingB {σ : Shape d} (hσ : σ.ring .b = tailRingB d)
    (k : Fin (Side.b.size d)) :
    σ.move (.head .b k) = .enter .b k (decide ((k : ℕ) + 1 < 2 * d ∨ (k : ℕ) + 1 = 3 * d)) := by
  simp only [Shape.move, hσ, tailRingB]

variable (d) in
/-- The mean `ρ = (16 + ε) / 18` of the closed walk of ring `B` at the end of the run. -/
def tailMean : ℝ :=
  (16 + perturbation d) / 18

variable (d) in
/-- The bias `Y_k = 6kρ - 18 (k - 2d)⁺ ρ` of the root of block `k` of ring `B` on its closed walk
at the end of the run, normalized to `0` at block `0`. -/
def tailRoot (k : ℕ) : ℝ :=
  6 * k * tailMean d - 18 * ((k - 2 * d : ℕ) : ℝ) * tailMean d

variable (d) in
/-- The bias `Y_(k+1) - ρ` of the head of block `k` of ring `B` at the end of the run. -/
def tailHead (k : ℕ) : ℝ :=
  tailRoot d (k + 1) - tailMean d

variable (d) in
/-- The bias `Y_(k+1) - ρ + r^p - (5 - j)ρ` of the vertex `(p, j)` of block `k` of ring `B` at the
end of the run, both lanes advancing all the way. -/
def tailLane (k : ℕ) (p : Bool) (j : ℕ) : ℝ :=
  tailHead d k + lastReward d .b k p - (5 - j) * tailMean d

variable (d) in
/-- The bias of the private gate of the lane vertex `(p, j)` of `A_i` at the end of the run. -/
def tailLaneGate (g : GateShape d) (i : Fin d) (p : Bool) (j : ℕ) : ℝ :=
  if g.lane i p then exitOffset d i + j + 8 - tailMean d + tailLane d (firstBlock i) (!p) 0
  else exitOffset d i + j - tailMean d + tailLane d (middleBlock i) p 0

variable (d) in
/-- The bias of the private gate of the head of `A_i` at the end of the run. -/
def tailHeadGate (g : GateShape d) (i : Fin d) : ℝ :=
  if g.head i then exitOffset d i + 32 - tailMean d + tailHead d (cyclicPred (firstBlock i))
  else exitOffset d i + 24 - tailMean d + tailHead d (cyclicPred (middleBlock i))

variable (d) in
/-- The score of the move the private gate of lane `p` of `A_i` takes at the end of the run:
`8` for its second move and `6dρ + r^p_(d+i)` for its first. -/
def laneScore (g : GateShape d) (i : Fin d) (p : Bool) : ℝ :=
  if g.lane i p then 8 else 6 * d * tailMean d + lastReward d .b (d + i) p

variable (d) in
/-- The score of the move the private gate of the head of `A_i` takes at the end of the run:
`8` for its second move and `6dρ` for its first. -/
def headScore (g : GateShape d) (i : Fin d) : ℝ :=
  if g.head i then 8 else 6 * d * tailMean d

variable (d) in
/-- The bias `K_(d-1) + 6 (d - 1) ρ + 24 - 3ρ + e` of the last head of ring `A` at the end of the
run, for the score `e` of the head gates. -/
def tailLast (e : ℝ) : ℝ :=
  exitOffset d (d - 1) + 6 * ((d - 1 : ℕ) : ℝ) * tailMean d + 24 - 3 * tailMean d + e

variable (d) in
/-- The bias of the strategy `tailShape a s g`, normalized to `0` at the root of lane one of
`B_0`, for the bias `h` of the last head of ring `A`. -/
def tailBias (a : ℕ → Bool) (s : ℕ) (g : GateShape d) (h : ℝ) : Vertex d → ℝ
  | .lane .a k p j => openLane d .a a s (tailMean d) h k p j
  | .head .a k => openHead d .a a (tailMean d) h k
  | .lane .b k p j => tailLane d k p j
  | .head .b k => tailHead d k
  | .laneGate i p j => tailLaneGate d g i p j
  | .headGate i => tailHeadGate d g i

/-! ### The mean–bias pair -/

section Values

/-- The mean of the closed walk of ring `B` at the end of the run is positive. -/
theorem tailMean_pos : 0 < tailMean d := by
  have := perturbation_nonneg (d := d)
  unfold tailMean
  positivity

/-- The mean of the closed walk of ring `B` at the end of the run is below one. -/
theorem tailMean_lt_one : tailMean d < 1 := by
  have := perturbation_le_one (d := d)
  unfold tailMean
  rw [div_lt_one (by norm_num)]
  linarith

/-- The perturbation is positive for `d ≥ 1`. -/
theorem perturbation_pos (hd : d ≠ 0) : 0 < perturbation d := by
  have : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  unfold perturbation
  positivity

/-- The mean of the closed walk of ring `B` at the end of the run exceeds `8 / 9`. -/
theorem eight_ninths_lt_tailMean (hd : d ≠ 0) : 8 / 9 < tailMean d := by
  have := perturbation_pos hd
  unfold tailMean
  linarith

/-- `6dρ = d (16 + ε) / 3`. -/
theorem tailScore_eq : 6 * (d : ℝ) * tailMean d = d * (16 + perturbation d) / 3 := by
  unfold tailMean
  ring

/-- For `d ≥ 2`, `6dρ > 8`. -/
theorem eight_lt_tailScore (hd : 2 ≤ d) : 8 < 6 * (d : ℝ) * tailMean d := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have := perturbation_nonneg (d := d)
  rw [tailScore_eq]
  nlinarith

/-- For `d ≤ 4`, `6dρ < 24`. -/
theorem tailScore_lt_of_le_four (hd : d ≤ 4) : 6 * (d : ℝ) * tailMean d < 24 := by
  have hd' : (d : ℝ) ≤ 4 := by exact_mod_cast hd
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h0 := perturbation_nonneg (d := d)
  have h1 := perturbation_le_one (d := d)
  rw [tailScore_eq]
  nlinarith

/-- For `d ≥ 5`, `6dρ > 24`. -/
theorem lt_tailScore_of_five_le (hd : 5 ≤ d) : 24 < 6 * (d : ℝ) * tailMean d := by
  have hd' : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have := perturbation_nonneg (d := d)
  rw [tailScore_eq]
  nlinarith

/-- For `d ≥ 1`, `6dρ > d + 1`. -/
theorem lt_tailScore (hd : d ≠ 0) : (d : ℝ) + 1 < 6 * (d : ℝ) * tailMean d := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd
  have := perturbation_nonneg (d := d)
  rw [tailScore_eq]
  nlinarith

/-- The roots of the first two groups: `Y_k = 6kρ` for `k ≤ 2d`. -/
theorem tailRoot_of_le {k : ℕ} (hk : k ≤ 2 * d) : tailRoot d k = 6 * k * tailMean d := by
  rw [tailRoot, Nat.sub_eq_zero_of_le hk, Nat.cast_zero, mul_zero, zero_mul, sub_zero]

/-- The roots of ring `B` at the end of the run are nonnegative. -/
theorem tailRoot_nonneg {k : ℕ} (hk : k ≤ 3 * d) : 0 ≤ tailRoot d k := by
  have hρ := tailMean_pos (d := d)
  by_cases h : k ≤ 2 * d
  · rw [tailRoot_of_le h]
    positivity
  · have e : ((k - 2 * d : ℕ) : ℝ) = k - 2 * d := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hk' : (k : ℝ) ≤ 3 * d := by exact_mod_cast hk
    rw [tailRoot, e]
    nlinarith

/-- The last weight of lane one in the first two groups of `B` is `0`. -/
theorem lastReward_b_true_of_lt {m : ℕ} (hm : m < 2 * d) : lastReward d .b m true = 0 := by
  by_cases h : m < d <;> simp [lastReward, h, hm]

/-- The last weight of lane zero in the last group of `B` is `16 + ε`. -/
theorem lastReward_b_false_of_le {m : ℕ} (hm : 2 * d ≤ m) :
    lastReward d .b m false = 16 + perturbation d := by
  have h1 : ¬m < d := by omega
  have h2 : ¬m < 2 * d := by omega
  simp [lastReward, h1, h2]

/-- The last weights of the first group of `B` vanish. -/
theorem lastReward_b_of_lt {m : ℕ} (hm : m < d) (p : Bool) : lastReward d .b m p = 0 := by
  simp [lastReward, hm]

/-- The last weights of the middle group of `B`: `-16` on lane zero and `0` on lane one. -/
theorem lastReward_b_middle {i : ℕ} (hi : i < d) (p : Bool) :
    lastReward d .b (d + i) p = if p then 0 else -16 := by
  have e1 : ¬d + i < d := by omega
  have e2 : d + i < 2 * d := by omega
  simp only [lastReward, e1, e2, ite_true, ite_false]

/-- The last weights of ring `A` below `d` are at most one. -/
theorem lastReward_a_le_one {m : ℕ} (hm : m < d) (p : Bool) : lastReward d .a m p ≤ 1 := by
  simp only [lastReward]
  split_ifs
  · exact bitWeight_le_one hm
  · norm_num

/-- The selected last weights of ring `A` sum to at most `d`: `6dμ_A ≤ d`. -/
theorem six_mul_lapMean_a_le (hd : d ≠ 0) (a : ℕ → Bool) : 6 * d * lapMean d .a a ≤ d := by
  have hall := sum_selReward (d := d) (r := .a) (b := a) hd
  simp only [Side.size_a] at hall
  rw [← hall]
  have := sum_le_card_nsmul (range d) (selReward d .a a) 1 fun m hm =>
    lastReward_a_le_one (mem_range.1 hm) _
  rw [card_range, nsmul_eq_mul, mul_one] at this
  exact this

/-- The head of block `k` of ring `B` enters lane one at the end of the run when `k + 1 < 2d` or
`k + 1 = 3d`. -/
theorem decide_tail_eq_true {k : ℕ} (h : k + 1 < 2 * d ∨ k + 1 = 3 * d) :
    decide (k + 1 < 2 * d ∨ k + 1 = 3 * d) = true :=
  decide_eq_true h

/-- The head of block `k` of ring `B` enters lane zero at the end of the run when
`2d ≤ k + 1 < 3d`. -/
theorem decide_tail_eq_false {k : ℕ} (h : 2 * d ≤ k + 1) (h' : k + 1 ≠ 3 * d) :
    decide (k + 1 < 2 * d ∨ k + 1 = 3 * d) = false :=
  decide_eq_false (by omega)

/-- **The head equation at the end of the run**: the head of block `k` of ring `B` enters the
lane `decide (k + 1 < 2d ∨ k + 1 = 3d)` of the next block. -/
theorem tailHead_eq_enter (k : Fin (Side.b.size d)) :
    tailHead d k = -tailMean d +
      tailLane d (cyclicSucc k) (decide ((k : ℕ) + 1 < 2 * d ∨ (k : ℕ) + 1 = 3 * d)) 0 := by
  have hk : (k : ℕ) < 3 * d := k.isLt
  have hρ : 18 * tailMean d = 16 + perturbation d := by
    unfold tailMean
    ring
  by_cases h1 : (k : ℕ) + 1 < 3 * d
  · rw [val_cyclicSucc, ite_eq_left (show (k : ℕ) + 1 < Side.b.size d from h1)]
    simp only [tailLane, tailHead, Nat.cast_zero, sub_zero]
    by_cases h2 : (k : ℕ) + 1 < 2 * d
    · rw [decide_tail_eq_true (Or.inl h2), lastReward_b_true_of_lt h2,
        tailRoot_of_le (k := (k : ℕ) + 1) (by omega),
        tailRoot_of_le (k := (k : ℕ) + 1 + 1) (by omega)]
      push_cast
      ring
    · rw [decide_tail_eq_false (k := (k : ℕ)) (by omega) (by omega),
        lastReward_b_false_of_le (m := (k : ℕ) + 1) (by omega)]
      simp only [tailRoot]
      rw [show (k : ℕ) + 1 + 1 - 2 * d = ((k : ℕ) + 1 - 2 * d) + 1 by omega]
      push_cast
      linear_combination hρ
  · rw [val_cyclicSucc, ite_eq_right (show ¬((k : ℕ) + 1 < Side.b.size d) from h1)]
    simp only [tailLane, tailHead, Nat.cast_zero, sub_zero]
    rw [decide_tail_eq_true (Or.inr (by omega)), lastReward_b_true_of_lt (m := 0) (by omega),
      tailRoot_of_le (k := 0 + 1) (by omega), show (k : ℕ) + 1 = 3 * d by omega]
    simp only [tailRoot, show 3 * d - 2 * d = d by omega]
    push_cast
    ring

/-- The last head of ring `A` at the end of the run has the bias of its exit. -/
theorem tailLast_eq_of_headScore {g : GateShape d} {e : ℝ}
    (he : ∀ i, headScore d g i = e) (k : Fin d) (hk : (k : ℕ) + 1 = d)
    (hgate : tailHeadGate d g k = exitOffset d k + 24 - 2 * tailMean d +
      6 * (k : ℕ) * tailMean d + headScore d g k) :
    tailLast d e = -tailMean d + tailHeadGate d g k := by
  have hk' : (k : ℕ) = d - 1 := by omega
  rw [hgate, he, tailLast, hk']
  ring

end Values

/-- **The mean–bias pair at the end of the run**: the mean is `ρ` at every vertex and the bias
is `tailBias`, when `h` is the appraisal of the exit of the last head of `A`. -/
theorem isMeanBias_tail (a : ℕ → Bool) (s : ℕ) (g : GateShape d) (h : ℝ)
    (hh : ∀ k : Fin (Side.a.size d), (k : ℕ) + 1 = Side.a.size d →
      h = -tailMean d + tailHeadGate d g k) :
    IsMeanBias (weight d) (tailShape a s g).strategy (fun _ => tailMean d)
      (tailBias d a s g h) := by
  refine ⟨fun _ => rfl, fun vertex => ?_⟩
  rw [Shape.strategy_apply, Shape.next_strategy]
  have hA : (tailShape a s g).ring .a = .lap a s false := rfl
  have hB : (tailShape a s g).ring .b = tailRingB d := rfl
  cases vertex with
  | lane r k p j =>
    cases r with
    | a =>
      exact lane_bias_eq (fun _ _ => by rw [hA]; rfl)
        (X := openRoot d .a a (tailMean d) h) (H := openHead d .a a (tailMean d) h)
        (fun _ => openRoot_eq) (bias := tailBias d a s g h) (fun _ _ _ => rfl) (fun _ => rfl)
        k p j
    | b =>
      have hj := j.isLt
      rw [Shape.move_lane_of_tailRingB hB]
      simp only [weight, Move.target, advanceTarget]
      by_cases hj4 : (j : ℕ) + 1 < 5
      · rw [ite_eq_left hj4, dite_eq_left hj4]
        simp only [tailBias, tailLane]
        push_cast
        ring
      · rw [ite_eq_right hj4, dite_eq_right hj4]
        simp only [tailBias, tailLane, show (j : ℕ) = 4 by omega]
        push_cast
        ring
  | head r k =>
    cases r with
    | a =>
      refine open_head_bias_eq hA (fun _ _ _ => rfl) (fun _ => rfl) (fun k hk => ?_) k
      rw [hh k hk]
      simp [weight, Move.target, tailBias]
    | b =>
      rw [Shape.move_head_of_tailRingB hB]
      simp only [weight, Move.target, tailBias, Fin.val_zero]
      rw [tailHead_eq_enter k]
      ring
  | laneGate i p j =>
    cases hg : g.lane i p <;>
      simp [tailBias, tailLaneGate, Shape.move, tailShape, weight, Move.target, hg]
  | headGate i =>
    cases hg : g.head i <;>
      simp [tailBias, tailHeadGate, Shape.move, tailShape, weight, Move.target, hg]

/-! ### The closed walk -/

variable (d) in
/-- A rank decreasing along the strategies at the end of the run until the last head of
ring `B`. -/
def tailRank : Vertex d → ℕ
  | .lane .a k _ j => 18 * d + 2 + 6 * (d - 1 - k) + 5 - j
  | .head .a k => 18 * d + 2 + 6 * (d - 1 - k)
  | .lane .b k _ j => 6 * (3 * d - 1 - k) + 6 - j
  | .head .b k => 6 * (3 * d - 1 - k) + 1
  | .laneGate .. => 18 * d + 1
  | .headGate _ => 18 * d + 1

/-- Off the last head of ring `B` the rank `tailRank` decreases. -/
theorem tailRank_next_lt {a : ℕ → Bool} {s : ℕ} {g : GateShape d} (hd : d ≠ 0)
    {vertex : Vertex d}
    (hvertex : vertex ≠ .head .b ⟨3 * d - 1, by simp only [Side.size_b]; omega⟩) :
    tailRank d ((tailShape a s g).strategy.next vertex) < tailRank d vertex := by
  have hA : (tailShape a s g).ring .a = .lap a s false := rfl
  have hB : (tailShape a s g).ring .b = tailRingB d := rfl
  cases vertex with
  | lane r k p j =>
    have hj := j.isLt
    have hk := k.isLt
    cases r with
    | a =>
      rw [Shape.next_strategy, Shape.move_lane_of_lap hA]
      simp only [Side.size_a] at hk
      split_ifs
      · simp only [Move.target, advanceTarget]
        split_ifs <;> simp only [tailRank] <;> omega
      · simp only [Move.target, tailRank]
        omega
    | b =>
      rw [Shape.next_strategy, Shape.move_lane_of_tailRingB hB]
      simp only [Side.size_b] at hk
      simp only [Move.target, advanceTarget]
      split_ifs <;> simp only [tailRank] <;> omega
  | head r k =>
    have hk := k.isLt
    cases r with
    | a =>
      rw [Shape.next_strategy, Shape.move_head_of_lap hA]
      simp only [Side.size_a] at hk
      by_cases hlt : (k : ℕ) + 1 < d
      · have hsucc : (cyclicSucc k : ℕ) = k + 1 := by
          rw [val_cyclicSucc, ite_eq_left (by simpa using hlt)]
        rw [ite_eq_left (Or.inr (by simpa using hlt))]
        simp only [Move.target, tailRank, hsucc, Fin.val_zero]
        omega
      · rw [ite_eq_right (by simpa using hlt)]
        simp only [Move.target, tailRank]
        omega
    | b =>
      have hne : (k : ℕ) ≠ 3 * d - 1 := fun h => hvertex (by
        rw [show k = ⟨3 * d - 1, by simp only [Side.size_b]; omega⟩ from Fin.ext h])
      rw [Shape.next_strategy, Shape.move_head_of_tailRingB hB]
      simp only [Side.size_b] at hk
      have hsucc : (cyclicSucc k : ℕ) = k + 1 := by
        rw [val_cyclicSucc, ite_eq_left (by simp only [Side.size_b]; omega)]
      simp only [Move.target, tailRank, hsucc, Fin.val_zero]
      omega
  | laneGate i p j =>
    have hi := i.isLt
    simp only [Shape.next_strategy, Shape.move, tailShape]
    cases g.lane i p <;> simp only [Move.target, tailRank, val_firstBlock, val_middleBlock,
      Fin.val_zero] <;> omega
  | headGate i =>
    have hi := i.isLt
    simp only [Shape.next_strategy, Shape.move, tailShape]
    cases g.head i <;> simp only [Move.target, tailRank] <;> omega

/-- **The play from every vertex reaches the root of lane one of `B_0`** under the strategies at
the end of the run. -/
theorem exists_iterate_tail_eq {a : ℕ → Bool} {s : ℕ} {g : GateShape d} (hd : d ≠ 0)
    (vertex : Vertex d) :
    ∃ m, (tailShape a s g).strategy.next^[m] vertex =
      .lane .b ⟨0, by simp only [Side.size_b]; omega⟩ true 0 := by
  obtain ⟨m, hm⟩ := exists_iterate_of_rank (f := (tailShape a s g).strategy.next)
    (P := fun v => v = .head .b ⟨3 * d - 1, by simp only [Side.size_b]; omega⟩) (tailRank d)
    (fun _ hv => tailRank_next_lt hd hv) vertex
  refine ⟨m + 1, ?_⟩
  rw [iterate_succ_apply', show (tailShape a s g).strategy.next^[m] vertex = _ from hm,
    Shape.next_strategy, Shape.move_head_of_tailRingB (σ := tailShape a s g) rfl]
  have h1 : cyclicSucc (⟨3 * d - 1, by simp only [Side.size_b]; omega⟩ : Fin (Side.b.size d)) =
      ⟨0, by simp only [Side.size_b]; omega⟩ :=
    Fin.ext (by rw [val_cyclicSucc, ite_eq_right (by simp only [Side.size_b]; omega)])
  have h2 : decide (3 * d - 1 + 1 < 2 * d ∨ 3 * d - 1 + 1 = 3 * d) = true :=
    decide_tail_eq_true (Or.inr (by omega))
  simp only [Move.target, h1, h2]

/-- **The closed walks at the end of the run have distinct means.** -/
theorem hasDistinctCycleMeans_tail {a : ℕ → Bool} {s : ℕ} {g : GateShape d} (hd : d ≠ 0) :
    HasDistinctCycleMeans (weight d) (tailShape a s g).strategy :=
  hasDistinctCycleMeans_of_forall_exists_iterate_eq _ (exists_iterate_tail_eq hd)

/-! ### Closed forms -/

section ClosedForms

/-- The heads of the first two groups of `B`: `Y_(k+1) - ρ = 6 (k + 1) ρ - ρ`. -/
theorem tailHead_of_lt {k : ℕ} (hk : k < 2 * d) :
    tailHead d k = 6 * (k + 1) * tailMean d - tailMean d := by
  rw [tailHead, tailRoot_of_le (k := k + 1) (by omega)]
  push_cast
  ring

/-- The roots of the first two groups of `B`: `6kρ + r^p`. -/
theorem tailLane_zero_of_lt {k : ℕ} (hk : k < 2 * d) (p : Bool) :
    tailLane d k p 0 = 6 * k * tailMean d + lastReward d .b k p := by
  rw [tailLane, tailHead_of_lt hk]
  push_cast
  ring

/-- The head before `B_i`: `6iρ - ρ`, also at the wrap from `B_(3d-1)`. -/
theorem tailHead_cyclicPred_firstBlock (i : Fin d) :
    tailHead d (cyclicPred (firstBlock i)) = 6 * (i : ℕ) * tailMean d - tailMean d := by
  have hi := i.isLt
  rw [val_cyclicPred_firstBlock, tailHead]
  split_ifs with h0
  · rw [show 3 * d - 1 + 1 = 3 * d by omega, h0]
    simp only [tailRoot, show 3 * d - 2 * d = d by omega]
    push_cast
    ring
  · rw [show (i : ℕ) - 1 + 1 = i by omega, tailRoot_of_le (k := i) (by omega)]

/-- The head before `B_(d+i)`: `6 (d + i) ρ - ρ`. -/
theorem tailHead_cyclicPred_middleBlock (i : Fin d) :
    tailHead d (cyclicPred (middleBlock i)) = 6 * (d + (i : ℕ)) * tailMean d - tailMean d := by
  have hi := i.isLt
  rw [val_cyclicPred_middleBlock, tailHead, show d + (i : ℕ) - 1 + 1 = d + i by omega,
    tailRoot_of_le (k := d + i) (by omega)]
  push_cast
  ring

/-- **The private gates of the lane vertices at the end of the run**:
`K_i + j - ρ + 6iρ` plus the score of the move taken. -/
theorem tailLaneGate_eq (g : GateShape d) (i : Fin d) (p : Bool) (j : ℕ) :
    tailLaneGate d g i p j =
      exitOffset d i + j - tailMean d + 6 * (i : ℕ) * tailMean d + laneScore d g i p := by
  have hi := i.isLt
  unfold tailLaneGate laneScore
  split_ifs
  · rw [val_firstBlock, tailLane_zero_of_lt (k := i) (by omega), lastReward_b_of_lt hi]
    ring
  · rw [val_middleBlock, tailLane_zero_of_lt (k := d + i) (by omega)]
    push_cast
    ring

/-- **The private gates of the heads at the end of the run**: `K_i + 24 - 2ρ + 6iρ` plus the
score of the move taken. -/
theorem tailHeadGate_eq (g : GateShape d) (i : Fin d) :
    tailHeadGate d g i =
      exitOffset d i + 24 - 2 * tailMean d + 6 * (i : ℕ) * tailMean d + headScore d g i := by
  unfold tailHeadGate headScore
  split_ifs
  · rw [tailHead_cyclicPred_firstBlock]
    ring
  · rw [tailHead_cyclicPred_middleBlock]
    ring

/-- The last head of ring `A` at the end of the run has bias `tailLast d e` when every head gate
has score `e`. -/
theorem tailLast_eq {g : GateShape d} {e : ℝ} (he : ∀ i, headScore d g i = e) (k : Fin d)
    (hk : (k : ℕ) + 1 = d) : tailLast d e = -tailMean d + tailHeadGate d g k :=
  tailLast_eq_of_headScore he k hk (tailHeadGate_eq g k)

/-- The last head of ring `A` at the end of the run lies below `-180d - 32`. -/
theorem tailLast_le (hd : d ≠ 0) {e : ℝ} (he8 : e ≤ 6 * d + 8) :
    tailLast d e ≤ -(180 * (d : ℝ)) - 32 := by
  have hρ1 := tailMean_lt_one (d := d)
  have hρ0 := tailMean_pos (d := d)
  have hdd : ((d - 1 : ℕ) : ℝ) = d - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hd1 : (0 : ℝ) ≤ d - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd
    linarith
  have h1 : ((d : ℝ) - 1) * tailMean d ≤ d - 1 := by nlinarith
  unfold tailLast exitOffset
  rw [hdd]
  linarith

end ClosedForms

/-! ### The comparisons at the end of the run -/

section Comparisons

variable {a : ℕ → Bool} {s : ℕ} {g : GateShape d} {e : ℝ}

/-- A root of an open lap of ring `A` lies at most one above its selected root. -/
theorem openLane_a_zero_le {μ h : ℝ} {k : ℕ} (hk : k < d) (p : Bool) (hμ1 : μ ≤ 1) :
    openLane d .a a s μ h k p 0 ≤ openRoot d .a a μ h k + 1 := by
  have h1 := lastReward_a_le_one (d := d) hk p
  have h2 := selReward_a_nonneg (d := d) (b := a) k
  simp only [selReward] at h2
  simp only [openLane, laneBias, openHead, selReward, Nat.cast_zero, zero_mul, add_zero, sub_zero]
  split_ifs <;> linarith

/-- The exit of a lane vertex of ring `A` at the end of the run has appraisal
`K_k + j - 2ρ + 6kρ` plus the score of its gate. -/
theorem tail_exit_a (h : ℝ) (k : Fin (Side.a.size d)) (p : Bool) (j : Fin 5) :
    constAppraisal d (tailMean d) (tailBias d a s g h) (.exit .a k p j) =
      exitOffset d k + j - 2 * tailMean d + 6 * (k : ℕ) * tailMean d + laneScore d g k p := by
  rw [constAppraisal_exit_a]
  simp only [tailBias]
  rw [tailLaneGate_eq g k p j]
  ring

/-- The exit of a head of ring `A` at the end of the run has appraisal
`K_k + 24 - 3ρ + 6kρ` plus the score of its gate. -/
theorem tail_headExit_a (h : ℝ) (k : Fin (Side.a.size d)) :
    constAppraisal d (tailMean d) (tailBias d a s g h) (.headExit .a k) =
      exitOffset d k + 24 - 3 * tailMean d + 6 * (k : ℕ) * tailMean d + headScore d g k := by
  rw [constAppraisal_headExit_a]
  simp only [tailBias]
  rw [tailHeadGate_eq g k]
  ring

/-- **The heads of the open lap of `A` at the end of the run stay above their exits.** -/
theorem tail_openHead_ge (k : ℕ) (hk : k < d) :
    exitOffset d k + 6 * k * tailMean d + 24 - 3 * tailMean d + e ≤
      openHead d .a a (tailMean d) (tailLast d e) k := by
  have := openHead_ge (d := d) (r := .a) (b := a) (μ := tailMean d) (h := tailLast d e)
    (fun i => exitOffset d i + 6 * i * tailMean d - 2 * tailMean d + e)
    (by simp only [Side.size_a, tailLast]; ring)
    (fun i hi => by
      have := selReward_a_nonneg (d := d) (b := a) (i + 1)
      simp only [exitOffset]
      push_cast
      linarith) k (by simpa using hk)
  linarith

/-- **The heads of the open lap of `A` but the last beat their exits by `64`.** -/
theorem tail_openHead_gt (k : ℕ) (hk : k + 1 < d) :
    exitOffset d k + 6 * k * tailMean d + 24 - 3 * tailMean d + e + 64 ≤
      openHead d .a a (tailMean d) (tailLast d e) k := by
  have := openHead_gt (d := d) (r := .a) (b := a) (μ := tailMean d) (h := tailLast d e)
    (c := 64) (fun i => exitOffset d i + 6 * i * tailMean d - 2 * tailMean d + e)
    (by simp only [Side.size_a, tailLast]; ring)
    (fun i hi => by
      have := selReward_a_nonneg (d := d) (b := a) (i + 1)
      simp only [exitOffset]
      push_cast
      linarith) (by norm_num) k (by simpa using hk)
  linarith

/-- **The lane vertices of `B` at the end of the run keep advancing, strictly.** -/
theorem biasChoiceTie_tail_lane_b {T : Move d → Prop}
    (hd : d ≠ 0) (he8 : e ≤ 6 * d + 8) {σ' : Shape d}
    (hσ' : σ'.ring .b = tailRingB d) (k : Fin (Side.b.size d)) (p : Bool) (j : Fin 5) :
    BiasChoiceTie T (tailMean d) (tailBias d a s g (tailLast d e)) (tailShape a s g) σ'
      (.lane .b k p j) := by
  have hk : (k : ℕ) < 3 * d := k.isLt
  have hk' : (k : ℝ) + 1 ≤ 3 * d := by exact_mod_cast hk
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hρ0 := tailMean_pos (d := d)
  have hρ1 := tailMean_lt_one (d := d)
  have hj : (j : ℝ) ≤ 4 := by exact_mod_cast (show (j : ℕ) ≤ 4 by omega)
  have hj0 : 0 ≤ (j : ℝ) * tailMean d := mul_nonneg (Nat.cast_nonneg _) hρ0.le
  refine biasChoiceTie_lane_full j (H := tailHead d k) (Shape.move_lane_of_tailRingB hσ' k p j)
    (fun _ => rfl) rfl hρ0.le (by linarith) (lastReward_ge _ _ _) ?_
  rw [constAppraisal_exit_b]
  simp only [tailBias, Fin.val_zero]
  have hbit : ((bitOf k : Fin (Side.a.size d)) : ℕ) < d := (bitOf k).isLt
  have h1 := openLane_a_zero_le (a := a) (s := s) (h := tailLast d e) hbit p hρ1.le
  have h2 : openRoot d .a a (tailMean d) (tailLast d e) ((bitOf k : Fin (Side.a.size d)) : ℕ) ≤
      tailLast d e + tailMean d + 17 * d := openRoot_le hρ0.le _
  have h3 := tailLast_le hd he8
  have h4 : 0 ≤ tailRoot d ((k : ℕ) + 1) := tailRoot_nonneg (by omega)
  have h5 := lastReward_ge (d := d) .b k p
  simp only [tailHead, exitOffset]
  linarith

/-- **The lane vertices of `B` at the end of the run keep advancing.** -/
theorem biasChoice_tail_lane_b (hd : d ≠ 0) (he8 : e ≤ 6 * d + 8) {σ' : Shape d}
    (hσ' : σ'.ring .b = tailRingB d) (k : Fin (Side.b.size d)) (p : Bool) (j : Fin 5) :
    BiasChoice (tailMean d) (tailBias d a s g (tailLast d e)) (tailShape a s g) σ'
      (.lane .b k p j) :=
  (biasChoiceTie_tail_lane_b (T := fun _ => True) hd he8 hσ' k p j).biasChoice

/-- The heads of `B` at the end of the run enter the lane of larger last weight. -/
theorem lastReward_tail_le (hd : d ≠ 0) (k : Fin (Side.b.size d)) (q : Bool) :
    lastReward d .b (cyclicSucc k) q ≤
      lastReward d .b (cyclicSucc k) (decide ((k : ℕ) + 1 < 2 * d ∨ (k : ℕ) + 1 = 3 * d)) := by
  have hk : (k : ℕ) < 3 * d := k.isLt
  by_cases h1 : (k : ℕ) + 1 < 3 * d
  · rw [val_cyclicSucc, ite_eq_left (show (k : ℕ) + 1 < Side.b.size d from h1)]
    by_cases h2 : (k : ℕ) + 1 < d
    · rw [lastReward_b_of_lt h2, lastReward_b_of_lt h2]
    · by_cases h3 : (k : ℕ) + 1 < 2 * d
      · rw [decide_tail_eq_true (Or.inl h3), lastReward_b_true_of_lt h3]
        obtain ⟨i, hi⟩ : ∃ i, (k : ℕ) + 1 = d + i := ⟨(k : ℕ) + 1 - d, by omega⟩
        rw [hi, lastReward_b_middle (by omega)]
        cases q <;> norm_num
      · rw [decide_tail_eq_false (k := (k : ℕ)) (by omega) (by omega),
          lastReward_b_false_of_le (m := (k : ℕ) + 1) (by omega)]
        have hf := bitWeight_le_one (d := d) (show (k : ℕ) + 1 - 2 * d < d by omega)
        cases q
        · exact (lastReward_b_false_of_le (by omega)).le
        · simp only [lastReward, h2, h3, ite_true, ite_false]
          linarith
  · rw [val_cyclicSucc, ite_eq_right (show ¬((k : ℕ) + 1 < Side.b.size d) from h1),
      lastReward_b_of_lt (Nat.pos_of_ne_zero hd), lastReward_b_of_lt (Nat.pos_of_ne_zero hd)]

/-- The heads of `B` entering lane zero at the end of the run beat the entry into lane one
strictly: lane zero has the larger last weight in the last group. -/
theorem lastReward_tail_lt (k : Fin (Side.b.size d))
    (hc : decide ((k : ℕ) + 1 < 2 * d ∨ (k : ℕ) + 1 = 3 * d) = false) :
    lastReward d .b (cyclicSucc k) true < lastReward d .b (cyclicSucc k) false := by
  have hk : (k : ℕ) < 3 * d := k.isLt
  simp only [decide_eq_false_iff_not, not_or, not_lt] at hc
  have h1 : (k : ℕ) + 1 < 3 * d := by omega
  rw [val_cyclicSucc, ite_eq_left (show (k : ℕ) + 1 < Side.b.size d from h1),
    lastReward_b_false_of_le hc.1]
  have hf := bitWeight_le_one (d := d) (show (k : ℕ) + 1 - 2 * d < d by omega)
  have e1 : ¬(k : ℕ) + 1 < d := by omega
  have e2 : ¬(k : ℕ) + 1 < 2 * d := by omega
  simp only [lastReward, e1, e2, ite_true, ite_false]
  linarith

/-- **The heads of `B` at the end of the run keep their moves, with their ties**: a head entering
lane one may tie only with the entry into lane zero, an entry tie, and a head entering lane zero
beats the other entry strictly. -/
theorem biasChoiceTie_tail_head_b (hd : d ≠ 0) (he8 : e ≤ 6 * d + 8) {σ' : Shape d}
    (hσ' : σ'.ring .b = tailRingB d) (k : Fin (Side.b.size d)) :
    BiasChoiceTie (EntryTie (tailShape a s g).strategy) (tailMean d)
      (tailBias d a s g (tailLast d e)) (tailShape a s g) σ' (.head .b k) := by
  have hk : (k : ℕ) < 3 * d := k.isLt
  have hk' : (k : ℝ) + 1 ≤ 3 * d := by exact_mod_cast hk
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hρ0 := tailMean_pos (d := d)
  have hρ1 := tailMean_lt_one (d := d)
  have henter : ∀ q, constAppraisal d (tailMean d) (tailBias d a s g (tailLast d e))
      (.enter .b k q) = tailHead d k -
        lastReward d .b (cyclicSucc k) (decide ((k : ℕ) + 1 < 2 * d ∨ (k : ℕ) + 1 = 3 * d)) +
        lastReward d .b (cyclicSucc k) q := by
    intro q
    rw [constAppraisal_enter, tailHead_eq_enter k]
    simp only [tailBias, tailLane, Fin.val_zero, Nat.cast_zero]
    ring
  have hentry : decide ((k : ℕ) + 1 < 2 * d ∨ (k : ℕ) + 1 = 3 * d) = true →
      EntryTie (tailShape a s g).strategy (.enter .b k false) := fun hc =>
    ⟨.b, k, rfl, by rw [Shape.strategy_apply, Shape.move_head_of_tailRingB rfl, hc],
      fun q j => by rw [Shape.strategy_apply, Shape.move_lane_of_tailRingB rfl]⟩
  refine biasChoiceTie_head_keep (Shape.move_head_of_tailRingB hσ' k)
    (Shape.move_head_of_tailRingB rfl k) (fun hne => ?_) (fun hne => Or.inl ?_)
    (fun _ => Or.inl ?_)
  · have hc : decide ((k : ℕ) + 1 < 2 * d ∨ (k : ℕ) + 1 = 3 * d) = true := by
      revert hne
      cases decide ((k : ℕ) + 1 < 2 * d ∨ (k : ℕ) + 1 = 3 * d) <;> simp
    rw [henter, henter]
    exact (show _ ≤ _ by linarith [lastReward_tail_le hd k false]).lt_or_eq.imp_right
      fun h => ⟨h, hentry hc⟩
  · have hc : decide ((k : ℕ) + 1 < 2 * d ∨ (k : ℕ) + 1 = 3 * d) = false := by
      revert hne
      cases decide ((k : ℕ) + 1 < 2 * d ∨ (k : ℕ) + 1 = 3 * d) <;> simp
    rw [henter, henter, hc]
    linarith [lastReward_tail_lt k hc]
  · rw [henter, constAppraisal_headExit_b]
    simp only [tailBias]
    have hpred : ((cyclicPred (bitOf k) : Fin (Side.a.size d)) : ℕ) < d :=
      (cyclicPred (bitOf k)).isLt
    have h1 := openHead_le (d := d) (r := .a) (b := a) (h := tailLast d e)
      (k := ((cyclicPred (bitOf k) : Fin (Side.a.size d)) : ℕ)) hρ1.le
    have h2 : openRoot d .a a (tailMean d) (tailLast d e)
        ((cyclicPred (bitOf k) : Fin (Side.a.size d)) : ℕ) ≤
          tailLast d e + tailMean d + 17 * d := openRoot_le hρ0.le _
    have h3 := tailLast_le hd he8
    have h4 : 0 ≤ tailRoot d ((k : ℕ) + 1) := tailRoot_nonneg (by omega)
    simp only [tailHead, exitOffset]
    linarith

/-- **The heads of `B` at the end of the run keep their moves.** -/
theorem biasChoice_tail_head_b (hd : d ≠ 0) (he8 : e ≤ 6 * d + 8) {σ' : Shape d}
    (hσ' : σ'.ring .b = tailRingB d) (k : Fin (Side.b.size d)) :
    BiasChoice (tailMean d) (tailBias d a s g (tailLast d e)) (tailShape a s g) σ'
      (.head .b k) :=
  (biasChoiceTie_tail_head_b hd he8 hσ' k).biasChoice

/-- The first move of the private gate of a lane vertex at the end of the run. -/
theorem tail_laneGateMove_false (h : ℝ) (i : Fin d) (p : Bool) (j : Fin 5) :
    constAppraisal d (tailMean d) (tailBias d a s g h) (.laneGateMove i p j false) =
      exitOffset d i + j - tailMean d + 6 * (d + (i : ℕ)) * tailMean d +
        lastReward d .b (d + i) p := by
  have hi := i.isLt
  rw [constAppraisal_laneGateMove_false]
  simp only [tailBias, val_middleBlock, Fin.val_zero]
  rw [tailLane_zero_of_lt (k := d + i) (by omega)]
  push_cast
  ring

/-- The second move of the private gate of a lane vertex at the end of the run. -/
theorem tail_laneGateMove_true (h : ℝ) (i : Fin d) (p : Bool) (j : Fin 5) :
    constAppraisal d (tailMean d) (tailBias d a s g h) (.laneGateMove i p j true) =
      exitOffset d i + j + 8 - tailMean d + 6 * (i : ℕ) * tailMean d := by
  have hi := i.isLt
  rw [constAppraisal_laneGateMove_true]
  simp only [tailBias, val_firstBlock, Fin.val_zero]
  rw [tailLane_zero_of_lt (k := i) (by omega), lastReward_b_of_lt hi]
  ring

/-- **The private gates of the lane vertices follow `GateShape.final` strictly**, with ties in any
set. -/
theorem biasChoiceTie_tail_laneGate {T : Move d → Prop} (hd : 2 ≤ d) (h : ℝ) {σ' : Shape d}
    (hσ' : σ'.gate = .final d) (i : Fin d) (p : Bool) (j : Fin 5) :
    BiasChoiceTie T (tailMean d) (tailBias d a s g h) (tailShape a s g) σ' (.laneGate i p j) :=
      by
  have hi := i.isLt
  have hu := eight_lt_tailScore hd
  have h' : σ'.move (.laneGate i p j) =
      .laneGateMove i p j (!p && decide (d ≤ 4)) := by
    simp only [Shape.move, hσ', GateShape.final]
  refine biasChoiceTie_laneGate h' ?_
  cases p
  · by_cases h4 : d ≤ 4
    · have hc : (!false && decide (d ≤ 4)) = true := by simp [h4]
      have := tailScore_lt_of_le_four h4
      rw [hc, Bool.not_true, tail_laneGateMove_false, tail_laneGateMove_true,
        lastReward_b_middle hi]
      simp only [Bool.false_eq_true, ite_false]
      linarith
    · have hc : (!false && decide (d ≤ 4)) = false := by simp [h4]
      have := lt_tailScore_of_five_le (show 5 ≤ d by omega)
      rw [hc, Bool.not_false, tail_laneGateMove_false, tail_laneGateMove_true,
        lastReward_b_middle hi]
      simp only [Bool.false_eq_true, ite_false]
      linarith
  · have hc : (!true && decide (d ≤ 4)) = false := by simp
    rw [hc, Bool.not_false, tail_laneGateMove_false, tail_laneGateMove_true,
      lastReward_b_middle hi]
    simp only [ite_true]
    linarith

/-- **The private gates of the lane vertices follow `GateShape.final` strictly** at the end of
the run, for `d ≥ 2`. -/
theorem biasChoice_tail_laneGate (hd : 2 ≤ d) (h : ℝ) {σ' : Shape d}
    (hσ' : σ'.gate = .final d) (i : Fin d) (p : Bool) (j : Fin 5) :
    BiasChoice (tailMean d) (tailBias d a s g h) (tailShape a s g) σ' (.laneGate i p j) :=
  (biasChoiceTie_tail_laneGate (T := fun _ => True) hd h hσ' i p j).biasChoice

/-- **The private gates of the heads take their first move strictly**, with ties in any set. -/
theorem biasChoiceTie_tail_headGate {T : Move d → Prop} (hd : 2 ≤ d) (h : ℝ) {σ' : Shape d}
    (hσ' : σ'.gate.head = fun _ => false) (i : Fin d) :
    BiasChoiceTie T (tailMean d) (tailBias d a s g h) (tailShape a s g) σ' (.headGate i) := by
  have hu := eight_lt_tailScore hd
  have h' : σ'.move (.headGate i) = .headGateMove i false := by
    simp only [Shape.move, hσ']
  refine biasChoiceTie_headGate h' ?_
  simp only [Bool.not_false]
  rw [constAppraisal_headGateMove_true, constAppraisal_headGateMove_false]
  simp only [tailBias]
  rw [tailHead_cyclicPred_firstBlock, tailHead_cyclicPred_middleBlock]
  linarith

/-- **The private gates of the heads take their first move strictly** at the end of the run,
for `d ≥ 2`. -/
theorem biasChoice_tail_headGate (hd : 2 ≤ d) (h : ℝ) {σ' : Shape d}
    (hσ' : σ'.gate.head = fun _ => false) (i : Fin d) :
    BiasChoice (tailMean d) (tailBias d a s g h) (tailShape a s g) σ' (.headGate i) :=
  (biasChoiceTie_tail_headGate (T := fun _ => True) hd h hσ' i).biasChoice

/-- **The lane vertices of `A` at the end of the run advance, strictly**, with ties in any set,
since the mean `ρ` is positive. -/
theorem biasChoiceTie_tail_lane_a {T : Move d → Prop}
    (hs : 4 ≤ s) (hle : ∀ i p, laneScore d g i p ≤ e)
    {σ' : Shape d}
    (hσ' : ∀ (k : Fin (Side.a.size d)) p (j : Fin 5), σ'.move (.lane .a k p j) = .advance .a k p j)
    (k : Fin (Side.a.size d)) (p : Bool) (j : Fin 5) :
    BiasChoiceTie T (tailMean d) (tailBias d a s g (tailLast d e)) (tailShape a s g) σ'
      (.lane .a k p j) := by
  have hk : (k : ℕ) < d := k.isLt
  have hρ0 := tailMean_pos (d := d)
  have hρ1 := tailMean_lt_one (d := d)
  have hj : (j : ℝ) ≤ 4 := by exact_mod_cast (show (j : ℕ) ≤ 4 by omega)
  have hj0 : 0 ≤ (j : ℝ) * tailMean d := mul_nonneg (Nat.cast_nonneg _) hρ0.le
  have hH := tail_openHead_ge (a := a) (e := e) k hk
  have hr := selReward_a_nonneg (d := d) (b := a) k
  have hrp := lastReward_a_nonneg (d := d) k p
  refine (biasChoiceTie_lane_of_laneBias' (b := a) (s := s) (X := openRoot d .a a (tailMean d)
    (tailLast d e)) (H := openHead d .a a (tailMean d) (tailLast d e)) j
    (Shape.move_lane_of_lap rfl k p j) ?_ (fun _ => rfl) rfl openRoot_eq hρ0.le hρ1.le
    (lastReward_ge _ _ _) (le_trans (by norm_num) hr) ?_).mono fun _ h => absurd h hρ0.ne'
  · rw [hσ' k p j, ite_eq_left (Or.inr (by omega))]
  · rw [tail_exit_a, openRoot_eq]
    have := hle k p
    split_ifs with h1 h2
    · linarith
    · linarith
    · omega

/-- **The lane vertices of `A` at the end of the run advance**, when the opposite suffix length
is at least `4` and every lane gate scores at most `e`. -/
theorem biasChoice_tail_lane_a (hs : 4 ≤ s) (hle : ∀ i p, laneScore d g i p ≤ e)
    {σ' : Shape d}
    (hσ' : ∀ (k : Fin (Side.a.size d)) p (j : Fin 5), σ'.move (.lane .a k p j) = .advance .a k p j)
    (k : Fin (Side.a.size d)) (p : Bool) (j : Fin 5) :
    BiasChoice (tailMean d) (tailBias d a s g (tailLast d e)) (tailShape a s g) σ'
      (.lane .a k p j) :=
  (biasChoiceTie_tail_lane_a (T := fun _ => True) hs hle hσ' k p j).biasChoice

/-- **The last head of `A` at the end of the run keeps its exit, strictly**, with ties in any
set. -/
theorem biasChoiceTie_tail_head_a_last {T : Move d → Prop}
    (hd : d ≠ 0) (he : ∀ i, headScore d g i = e) {σ' : Shape d}
    {a' : ℕ → Bool} {s' : ℕ} (hσ' : σ'.ring .a = .lap a' s' false) (k : Fin (Side.a.size d))
    (hk : (k : ℕ) + 1 = d) :
    BiasChoiceTie T (tailMean d) (tailBias d a s g (tailLast d e)) (tailShape a s g) σ'
      (.head .a k) := by
  have hρ0 := tailMean_pos (d := d)
  have hρ1 := tailMean_lt_one (d := d)
  have hsucc : (cyclicSucc k : ℕ) = 0 := by
    rw [val_cyclicSucc, ite_eq_right (by simp only [Side.size_a]; omega)]
  have hexit : constAppraisal d (tailMean d) (tailBias d a s g (tailLast d e)) (.headExit .a k) =
      tailLast d e := by
    rw [constAppraisal_headExit_a]
    simp only [tailBias]
    rw [tailLast_eq he k hk]
  have hclose := openRoot_zero (d := d) (r := .a) (b := a) (μ := tailMean d) (h := tailLast d e)
    (by simp only [Side.size_a]; exact hd)
  simp only [Side.size_a] at hclose
  have hmean := six_mul_lapMean_a_le hd a
  have hu := lt_tailScore hd
  have hall : ∀ q, constAppraisal d (tailMean d) (tailBias d a s g (tailLast d e))
      (.enter .a k q) < constAppraisal d (tailMean d) (tailBias d a s g (tailLast d e))
        (.headExit .a k) := by
    intro q
    rw [hexit, constAppraisal_enter]
    simp only [tailBias, Fin.val_zero]
    have := openLane_a_zero_le (d := d) (a := a) (s := s) (h := tailLast d e)
      (k := ((cyclicSucc k : Fin (Side.a.size d)) : ℕ)) (cyclicSucc k).isLt q hρ1.le
    rw [hsucc] at this ⊢
    rw [hclose] at this
    linarith
  refine biasChoiceTie_head_exit ?_ (hall false) (hall true)
  rw [Shape.move_head_of_lap hσ',
    ite_eq_right (by simp only [Bool.false_eq_true, false_or, Side.size_a, not_lt]; omega)]

/-- **The last head of `A` at the end of the run keeps its exit**: closing the lap at either root
of `A_0` would gain at most `6dμ_A + 1 - 6dρ < 0`. -/
theorem biasChoice_tail_head_a_last (hd : d ≠ 0) (he : ∀ i, headScore d g i = e) {σ' : Shape d}
    {a' : ℕ → Bool} {s' : ℕ} (hσ' : σ'.ring .a = .lap a' s' false) (k : Fin (Side.a.size d))
    (hk : (k : ℕ) + 1 = d) :
    BiasChoice (tailMean d) (tailBias d a s g (tailLast d e)) (tailShape a s g) σ'
      (.head .a k) :=
  (biasChoiceTie_tail_head_a_last (T := fun _ => True) hd he hσ' k hk).biasChoice

/-- **The heads of `A` but the last keep their entries, strictly**, with ties in any set. -/
theorem biasChoiceTie_tail_head_a_keep {T : Move d → Prop}
    (hs : s < 5) (he : ∀ i, headScore d g i = e)
    {σ' : Shape d} {s' : ℕ} (hσ' : σ'.ring .a = .lap a s' false) (k : Fin (Side.a.size d))
    (hk : (k : ℕ) + 1 < d) :
    BiasChoiceTie T (tailMean d) (tailBias d a s g (tailLast d e)) (tailShape a s g) σ'
      (.head .a k) := by
  have hρ1 := tailMean_lt_one (d := d)
  have hsucc : (cyclicSucc k : ℕ) = k + 1 := by
    rw [val_cyclicSucc, ite_eq_left (by simpa using hk)]
  refine biasChoiceTie_head_of_laneBias (X := openRoot d .a a (tailMean d) (tailLast d e))
    (H := openHead d .a a (tailMean d) (tailLast d e)) (s := s) hσ' (Or.inr (by simpa using hk))
    (fun _ => rfl) openRoot_eq hs hρ1.le (le_trans (by norm_num) (selReward_a_nonneg _)) ?_
  rw [tail_headExit_a, hsucc]
  have hs' := he k
  have h1 := tail_openHead_gt (a := a) (e := e) k hk
  have h2 := openHead_of_lt (d := d) (r := .a) (b := a) (μ := tailMean d) (h := tailLast d e)
    (s := s) (k := k) (by simpa using hk)
  rw [openLane, laneBias, ite_eq_left rfl] at h2
  push_cast at h2
  linarith

/-- **The heads of `A` but the last keep their entries** at the end of the run while the
opposite roots of `A` reset. -/
theorem biasChoice_tail_head_a_keep (hs : s < 5) (he : ∀ i, headScore d g i = e)
    {σ' : Shape d} {s' : ℕ} (hσ' : σ'.ring .a = .lap a s' false) (k : Fin (Side.a.size d))
    (hk : (k : ℕ) + 1 < d) :
    BiasChoice (tailMean d) (tailBias d a s g (tailLast d e)) (tailShape a s g) σ'
      (.head .a k) :=
  (biasChoiceTie_tail_head_a_keep (T := fun _ => True) hs he hσ' k hk).biasChoice

/-- **The heads of `A` but the last enter lane one, strictly**, with ties in any set. -/
theorem biasChoiceTie_tail_head_a_switch {T : Move d → Prop} (he : ∀ i, headScore d g i = e)
    {σ' : Shape d} {a' : ℕ → Bool} {s' : ℕ} (hσ' : σ'.ring .a = .lap a' s' false)
    (ha' : ∀ i, 0 < i → i < d → a' i = true) (k : Fin (Side.a.size d)) (hk : (k : ℕ) + 1 < d) :
    BiasChoiceTie T (tailMean d) (tailBias d a 5 g (tailLast d e)) (tailShape a 5 g) σ'
      (.head .a k) := by
  have hρ1 := tailMean_lt_one (d := d)
  have hsucc : (cyclicSucc k : ℕ) = k + 1 := by
    rw [val_cyclicSucc, ite_eq_left (by simpa using hk)]
  have henter : ∀ q, constAppraisal d (tailMean d) (tailBias d a 5 g (tailLast d e))
      (.enter .a k q) = openHead d .a a (tailMean d) (tailLast d e) ((k : ℕ) + 1) +
        lastReward d .a ((k : ℕ) + 1) q - 6 * tailMean d := by
    intro q
    rw [constAppraisal_enter]
    simp only [tailBias, openLane, Fin.val_zero]
    rw [hsucc, laneBias_five (X := openRoot d .a a (tailMean d) (tailLast d e))
      (H := openHead d .a a (tailMean d) (tailLast d e)) openRoot_eq]
    push_cast
    ring
  have hf : 0 < lastReward d .a ((k : ℕ) + 1) true := by
    change 0 < bitWeight d ((k : ℕ) + 1)
    unfold bitWeight
    positivity
  have h0 : lastReward d .a ((k : ℕ) + 1) false = 0 := by simp [lastReward]
  have hsel : selReward d .a a ((k : ℕ) + 1) ≤ lastReward d .a ((k : ℕ) + 1) true := by
    change lastReward d .a ((k : ℕ) + 1) (a ((k : ℕ) + 1)) ≤ _
    cases a ((k : ℕ) + 1)
    · rw [h0]
      exact hf.le
    · exact le_rfl
  refine biasChoiceTie_head_enter (q := true) ?_ ?_ ?_
  · rw [Shape.move_head_of_lap hσ', ite_eq_left (Or.inr (by simpa using hk)), bitPos_a, hsucc,
      ha' _ (by omega) hk]
  · rw [henter, henter]
    simp only [Bool.not_true]
    linarith
  · rw [henter, tail_headExit_a]
    have hs' := he k
    have h1 := tail_openHead_gt (a := a) (e := e) k hk
    have h2 := openHead_succ (d := d) (r := .a) (b := a) (μ := tailMean d) (h := tailLast d e)
      (k := k) (by simpa using hk)
    linarith

/-- **The heads of `A` but the last enter lane one** at the end of the run once the lanes of `A`
are complete, since lane one earns `f_(k+1) > 0` more. -/
theorem biasChoice_tail_head_a_switch (he : ∀ i, headScore d g i = e)
    {σ' : Shape d} {a' : ℕ → Bool} {s' : ℕ} (hσ' : σ'.ring .a = .lap a' s' false)
    (ha' : ∀ i, 0 < i → i < d → a' i = true) (k : Fin (Side.a.size d)) (hk : (k : ℕ) + 1 < d) :
    BiasChoice (tailMean d) (tailBias d a 5 g (tailLast d e)) (tailShape a 5 g) σ'
      (.head .a k) :=
  (biasChoiceTie_tail_head_a_switch (T := fun _ => True) he hσ' ha' k hk).biasChoice

end Comparisons

end Maths.HowardGated
