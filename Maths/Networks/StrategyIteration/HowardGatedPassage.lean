/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.StrategyIteration.HowardGatedBase
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.Bound

/-!
# The gated two-ring instance: the strategies inside a passage

Between the strategies after `3n` and `3n + 3` steps of the run on the gated two-ring instance
(`Maths.HowardGated.runStrategy`), `n < 2^(d+1) - 1`, the run passes through two strategies that
hold a lap on each ring (`Maths.HowardGated.pairShape`): the old ring keeps the closed lap of
`word n`, and the other ring holds the lap of `word (n + 1)`, open after `3n + 1` steps and closed
after `3n + 2` (`Maths.HowardGated.passageShape_one_of_even` and its three companions).  This
file gives their mean–bias pairs and their closed walks.

**Open laps.**  On an open lap of the word `b` on a ring of `N` blocks whose last head has bias
`h`, the selected root and the head of block `k` have biases (`Maths.HowardGated.openRoot`,
`Maths.HowardGated.openHead`)
`X'_k = h + μ + ∑_(k ≤ m < N) (r_m - 6μ)` and `H'_k = X'_k - r_k + 5μ`,
so that `H'_k = X'_(k+1) - μ` below the last block and `H'_(N-1) = h`.  The lanes follow
`Maths.HowardGated.laneBias`.  Closing the lap at the selected root of block `0` would have
appraisal `X'_0 - μ = h + 6N (μ' - μ)`, where `μ'` is the mean of the closed lap
(`Maths.HowardGated.openRoot_zero`).

**After `3n + 1` steps** the open lap leads into the closed lap of the old ring, so the strategy
has one basin, of the old mean `μ_n`, and its only closed walk is the old encoded one.  Its bias
is `Maths.HowardGated.openBiasB` when ring `B` is built and `Maths.HowardGated.openBiasA` when
ring `A` is built (`Maths.HowardGated.isMeanBias_runStrategy_three_mul_add_one`).

**After `3n + 2` steps** both laps are closed and no vertex of a ring exits, so the strategy has
two basins: the vertices of ring `A`, and those of ring `B` together with the private gates
(`Maths.HowardGated.twoLapMean`, `Maths.HowardGated.twoLapBias`,
`Maths.HowardGated.isMeanBias_runStrategy_three_mul_add_two`).  Its closed walks are the two
encoded closed walks `C_n` and `C_(n+1)`, of the distinct means `μ_n < μ_(n+1)`
(`Maths.HowardGated.baseMean_lt_succ`).

## Main definitions

* `Maths.HowardGated.pairShape`: the strategies with a lap on each ring.
* `Maths.HowardGated.openRoot`, `Maths.HowardGated.openHead`, `Maths.HowardGated.openLane`: the
  biases along an open lap.
* `Maths.HowardGated.openBiasB`, `Maths.HowardGated.openBiasA`: the biases with one closed and
  one open lap.
* `Maths.HowardGated.twoLapMean`, `Maths.HowardGated.twoLapBias`: the mean–bias pair with two
  closed laps.
* `Maths.HowardGated.passBias`, `Maths.HowardGated.passMean`, `Maths.HowardGated.passBias'`: the
  mean–bias pairs after `3n + 1` and `3n + 2` steps of the run.

## Main results

* `Maths.HowardGated.isMeanBias_openBiasB`, `Maths.HowardGated.isMeanBias_openBiasA`,
  `Maths.HowardGated.isMeanBias_twoLap`: the mean–bias pairs of the shapes with a lap on each
  ring.
* `Maths.HowardGated.isMeanBias_runStrategy_three_mul_add_one`,
  `Maths.HowardGated.isMeanBias_runStrategy_three_mul_add_two`: **the mean–bias pairs inside a
  passage**.
* `Maths.HowardGated.mem_periodicPts_runStrategy_three_mul_add_one_iff`,
  `Maths.HowardGated.mem_periodicPts_runStrategy_three_mul_add_two_iff`: their closed walks.
* `Maths.HowardGated.hasDistinctCycleMeans_runStrategy_three_mul_add_one`,
  `Maths.HowardGated.hasDistinctCycleMeans_runStrategy_three_mul_add_two`: distinct cycle means.

## Tags

Howard's algorithm, policy iteration, max-plus, cycle mean, bias, binary counter
-/

@[expose] public section

noncomputable section

namespace Maths.HowardGated

open Finset Function EdgeGraph EdgeGraph.PositionalStrategy HowardIteration

variable {d : ℕ}

/-! ### Moves of shapes -/

/-- Block `B_i` has index `i`. -/
@[simp]
theorem val_firstBlock (i : Fin d) : (firstBlock i : ℕ) = i := rfl

/-- Block `B_(d+i)` has index `d + i`. -/
@[simp]
theorem val_middleBlock (i : Fin d) : (middleBlock i : ℕ) = d + i := rfl

/-- The move of a lane vertex under a lap: it advances on the selected lane and within the
opposite suffix, and resets otherwise. -/
theorem Shape.move_lane_of_lap {σ : Shape d} {r : Side} {b : ℕ → Bool} {s : ℕ} {c : Bool}
    (hσ : σ.ring r = .lap b s c) (k : Fin (r.size d)) (p : Bool) (j : Fin 5) :
    σ.move (.lane r k p j) =
      if p = b (bitPos d r k) ∨ 5 ≤ (j : ℕ) + s then .advance r k p j else .reset r k p j := by
  by_cases hp : p = b (bitPos d r k)
  · simp [Shape.move, hσ, RingShape.lap, hp]
  · by_cases hs : 5 ≤ (j : ℕ) + s
    · simp [Shape.move, hσ, RingShape.lap, hp, hs]
    · simp [Shape.move, hσ, RingShape.lap, hp, hs]

/-- The move of a head under a lap: it enters the selected root of the next block, except that
the last head of an open lap exits. -/
theorem Shape.move_head_of_lap {σ : Shape d} {r : Side} {b : ℕ → Bool} {s : ℕ} {c : Bool}
    (hσ : σ.ring r = .lap b s c) (k : Fin (r.size d)) :
    σ.move (.head r k) = if c = true ∨ (k : ℕ) + 1 < r.size d then
      .enter r k (b (bitPos d r (cyclicSucc k))) else .headExit r k := by
  simp only [Shape.move, hσ, RingShape.lap]
  split_ifs <;> rfl

/-- The move of a lane vertex of an exiting ring. -/
theorem Shape.move_lane_of_exits {σ : Shape d} {r : Side} (hσ : σ.ring r = .exits)
    (k : Fin (r.size d)) (p : Bool) (j : Fin 5) : σ.move (.lane r k p j) = .exit r k p j := by
  simp [Shape.move, hσ, RingShape.exits]

/-- The move of a head of an exiting ring. -/
theorem Shape.move_head_of_exits {σ : Shape d} {r : Side} (hσ : σ.ring r = .exits)
    (k : Fin (r.size d)) : σ.move (.head r k) = .headExit r k := by
  simp [Shape.move, hσ, RingShape.exits]

/-- Two shapes with the same shape on a ring make the same moves at its lane vertices. -/
theorem Shape.move_lane_congr {σ τ : Shape d} {r : Side} (h : σ.ring r = τ.ring r)
    (k : Fin (r.size d)) (p : Bool) (j : Fin 5) :
    σ.move (.lane r k p j) = τ.move (.lane r k p j) := by
  simp only [Shape.move, h]

/-- Two shapes with the same shape on a ring make the same moves at its heads. -/
theorem Shape.move_head_congr {σ τ : Shape d} {r : Side} (h : σ.ring r = τ.ring r)
    (k : Fin (r.size d)) : σ.move (.head r k) = τ.move (.head r k) := by
  simp only [Shape.move, h]

/-! ### Shapes with a lap on each ring -/

/-- The shape with a lap on each ring: on ring `A` the lap of `bA` with opposite suffix length
`sA`, closed when `cA`; on ring `B` the lap of `bB` with opposite suffix length `sB`, closed when
`cB`; and the private gates `g`. -/
def pairShape (bA : ℕ → Bool) (sA : ℕ) (cA : Bool) (bB : ℕ → Bool) (sB : ℕ) (cB : Bool)
    (g : GateShape d) : Shape d where
  ring
    | .a => .lap bA sA cA
    | .b => .lap bB sB cB
  gate := g

/-- For even `n` the next word is the same. -/
theorem word_succ_of_even {n : ℕ} (hn : n % 2 = 0) : word (n + 1) = word n := by
  unfold word
  rw [show (n + 1) / 2 = n / 2 by omega]

/-- For odd `n` the private gates after `3n` steps are those of `word n`. -/
theorem baseGate_of_odd {n : ℕ} (hn : n % 2 = 1) : baseGate d n = .ofWord (word n) := by
  unfold baseGate word
  rw [ite_eq_right (by omega), show (n - 1) / 2 = n / 2 by omega]

/-- After `3n + 3` steps, `n` any, the private gates are those of `word n`. -/
theorem baseGate_succ (n : ℕ) : baseGate d (n + 1) = .ofWord (word n) := by
  unfold baseGate word
  rw [ite_eq_right (by omega), Nat.add_sub_cancel]

/-- After `3n + φ` steps, `n` even, ring `A` keeps the closed lap of `word n` and ring `B` holds
the lap of the same word. -/
theorem passageShape_of_even {n : ℕ} (hn : n % 2 = 0) (φ : ℕ) :
    passageShape d n φ = pairShape (word n) (baseSuffix n + φ) true (word n) φ (decide (φ = 2))
      (if φ = 1 then .opening else .ofWord (word n)) := by
  refine Shape.ext (funext fun r => ?_) ?_
  · cases r <;> simp [passageShape, pairShape, activeSide, hn, word_succ_of_even hn]
  · simp [passageShape, pairShape, hn]

/-- After `3n + φ` steps, `n` odd, ring `B` keeps the closed lap of `word n` and ring `A` holds
the lap of `word (n + 1)`. -/
theorem passageShape_of_odd {n : ℕ} (hn : n % 2 = 1) (φ : ℕ) :
    passageShape d n φ = pairShape (word (n + 1)) φ (decide (φ = 2)) (word n) (2 + φ) true
      (.ofWord (word n)) := by
  have hs : baseSuffix n = 2 := ite_eq_right (by omega)
  refine Shape.ext (funext fun r => ?_) ?_
  · cases r <;> simp [passageShape, pairShape, activeSide, hn, hs]
  · simp [passageShape, pairShape, hn, baseGate_of_odd hn]

/-- After `3n + 1` steps, `n` even: ring `B` holds the open lap of `word n`. -/
theorem passageShape_one_of_even {n : ℕ} (hn : n % 2 = 0) :
    passageShape d n 1 =
      pairShape (word n) (baseSuffix n + 1) true (word n) 1 false .opening := by
  rw [passageShape_of_even hn]
  rfl

/-- After `3n + 2` steps, `n` even: ring `B` holds the closed lap of `word n`. -/
theorem passageShape_two_of_even {n : ℕ} (hn : n % 2 = 0) :
    passageShape d n 2 =
      pairShape (word n) (baseSuffix n + 2) true (word n) 2 true (.ofWord (word n)) := by
  rw [passageShape_of_even hn]
  rfl

/-- After `3n + 1` steps, `n` odd: ring `A` holds the open lap of `word (n + 1)`. -/
theorem passageShape_one_of_odd {n : ℕ} (hn : n % 2 = 1) :
    passageShape d n 1 = pairShape (word (n + 1)) 1 false (word n) 3 true (.ofWord (word n)) := by
  rw [passageShape_of_odd hn]
  rfl

/-- After `3n + 2` steps, `n` odd: ring `A` holds the closed lap of `word (n + 1)`. -/
theorem passageShape_two_of_odd {n : ℕ} (hn : n % 2 = 1) :
    passageShape d n 2 = pairShape (word (n + 1)) 2 true (word n) 4 true (.ofWord (word n)) := by
  rw [passageShape_of_odd hn]
  rfl

/-! ### Biases along an open lap -/

variable (d) in
/-- The bias `X'_k = h + μ + ∑_(k ≤ m < N) (r_m - 6μ)` of the selected root of block `k` of an
open lap of the word `b` on a ring of `N` blocks, for the mean `μ` and the bias `h` of its last
head. -/
def openRoot (r : Side) (b : ℕ → Bool) (μ h : ℝ) (k : ℕ) : ℝ :=
  h + μ + ∑ m ∈ Ico k (r.size d), (selReward d r b m - 6 * μ)

variable (d) in
/-- The bias `H'_k = X'_k - r_k + 5μ` of the head of block `k` of an open lap. -/
def openHead (r : Side) (b : ℕ → Bool) (μ h : ℝ) (k : ℕ) : ℝ :=
  openRoot d r b μ h k - selReward d r b k + 5 * μ

variable (d) in
/-- The lane biases of an open lap with opposite suffix length `s`. -/
def openLane (r : Side) (b : ℕ → Bool) (s : ℕ) (μ h : ℝ) : ℕ → Bool → ℕ → ℝ :=
  laneBias d μ (openRoot d r b μ h) (openHead d r b μ h) r b s

section OpenLap

variable {r : Side} {b : ℕ → Bool} {s k : ℕ} {μ h : ℝ}

/-- The selected root of an open lap: `X'_k = H'_k + r_k - 5μ`. -/
theorem openRoot_eq :
    openRoot d r b μ h k = openHead d r b μ h k + selReward d r b k - 5 * μ := by
  unfold openHead
  ring

/-- Consecutive selected roots of an open lap: `X'_k = X'_(k+1) + r_k - 6μ`. -/
theorem openRoot_of_lt (hk : k < r.size d) :
    openRoot d r b μ h k = openRoot d r b μ h (k + 1) + selReward d r b k - 6 * μ := by
  unfold openRoot
  rw [sum_eq_sum_Ico_succ_bot hk]
  ring

/-- A head of an open lap below the last enters the selected root of the next block:
`H'_k = X'_(k+1) - μ`. -/
theorem openHead_of_lt (hk : k + 1 < r.size d) :
    openHead d r b μ h k = -μ + openLane d r b s μ h (k + 1) (b (bitPos d r (k + 1))) 0 := by
  unfold openLane laneBias openHead
  rw [ite_eq_left rfl, openRoot_of_lt (by omega)]
  push_cast
  ring

/-- The last head of an open lap has bias `h`. -/
theorem openHead_last (hk : k + 1 = r.size d) : openHead d r b μ h k = h := by
  unfold openHead openRoot
  rw [← hk, Nat.Ico_succ_singleton, sum_singleton]
  ring

/-- **The closing appraisal.**  The selected root of block `0` of an open lap has bias
`X'_0 = h + μ + 6N (μ' - μ)`, where `μ'` is the mean of the closed lap: closing the lap there
beats the exit of the last head by `6N (μ' - μ)`. -/
theorem openRoot_zero (hN : r.size d ≠ 0) :
    openRoot d r b μ h 0 = h + μ + 6 * r.size d * (lapMean d r b - μ) := by
  have hN' : (6 * (r.size d : ℝ)) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast hN)
  unfold openRoot lapMean
  rw [← range_eq_Ico, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_sub,
    mul_div_cancel₀ _ hN']
  ring

/-- **The head equations of an open lap.**  If a shape holds the open lap of `b` with opposite
suffix length `s` on ring `r`, a family agreeing with `openLane` and `openHead` on that ring
satisfies the bias equations of the mean `μ` at its heads, provided `h` is the weight of the exit
of the last head minus `μ` plus the bias of its target. -/
theorem open_head_bias_eq {σ : Shape d} (hσ : σ.ring r = .lap b s false)
    {bias : Vertex d → ℝ}
    (hlane : ∀ k p (j : Fin 5), bias (.lane r k p j) = openLane d r b s μ h k p j)
    (hhead : ∀ k, bias (.head r k) = openHead d r b μ h k)
    (hlast : ∀ k : Fin (r.size d), (k : ℕ) + 1 = r.size d →
      h = weight d (.headExit r k) - μ + bias (Move.headExit r k).target)
    (k : Fin (r.size d)) :
    bias (.head r k) = weight d (σ.move (.head r k)) - μ + bias (σ.move (.head r k)).target := by
  have hk := k.isLt
  rw [Shape.move_head_of_lap hσ]
  by_cases hlt : (k : ℕ) + 1 < r.size d
  · have hsucc : (cyclicSucc k : ℕ) = k + 1 := by rw [val_cyclicSucc, ite_eq_left hlt]
    rw [ite_eq_left (Or.inr hlt), hhead]
    simp only [weight, Move.target, hlane, hsucc, Fin.val_zero]
    rw [openHead_of_lt (s := s) hlt]
    ring
  · rw [ite_eq_right (by simp [hlt]), hhead, openHead_last (by omega)]
    exact hlast k (by omega)

end OpenLap

/-- The head before block `k` of a closed lap has bias `X_k - μ`. -/
theorem lapHead_cyclicPred {r : Side} {b : ℕ → Bool} {n : ℕ} (hn : n = r.size d) (k : Fin n) :
    lapHead d r b (cyclicPred k) = lapRoot d r b k - lapMean d r b := by
  subst hn
  have hk := k.isLt
  rw [val_cyclicPred]
  split_ifs with h0
  · rw [lapHead_last (s := 0) (by omega), h0]
    simp [lapLane, laneBias, lapRoot]
  · have e : (k : ℕ) - 1 + 1 = k := by omega
    rw [lapHead_of_lt (s := 0), e]
    simp only [lapLane, laneBias, ↓reduceIte, CharP.cast_eq_zero, zero_mul, add_zero]
    ring

/-! ### The mean–bias pairs with one open lap -/

variable (d) in
/-- The bias of the strategy `pairShape bA sA true bB sB false g`, where ring `A` holds a closed
lap and ring `B` an open lap whose last head has bias `h`, normalized to `0` at the selected root
of `A_0`. -/
def openBiasB (bA : ℕ → Bool) (sA : ℕ) (bB : ℕ → Bool) (sB : ℕ) (g : GateShape d) (h : ℝ) :
    Vertex d → ℝ
  | .lane .a k p j => lapLane d .a bA sA k p j
  | .head .a k => lapHead d .a bA k
  | .lane .b k p j => openLane d .b bB sB (lapMean d .a bA) h k p j
  | .head .b k => openHead d .b bB (lapMean d .a bA) h k
  | .laneGate i p j =>
    if g.lane i p then
      exitOffset d i + j + 8 - lapMean d .a bA + openLane d .b bB sB (lapMean d .a bA) h i (!p) 0
    else exitOffset d i + j - lapMean d .a bA +
      openLane d .b bB sB (lapMean d .a bA) h (d + i) p 0
  | .headGate i =>
    if g.head i then exitOffset d i + 32 - lapMean d .a bA +
      openHead d .b bB (lapMean d .a bA) h (cyclicPred (firstBlock i))
    else exitOffset d i + 24 - lapMean d .a bA +
      openHead d .b bB (lapMean d .a bA) h (cyclicPred (middleBlock i))

variable (d) in
/-- The bias of the strategy `pairShape bA sA false bB sB true g`, where ring `B` holds a closed
lap and ring `A` an open lap whose last head has bias `h`, normalized to `0` at the selected root
of `B_0`. -/
def openBiasA (bA : ℕ → Bool) (sA : ℕ) (bB : ℕ → Bool) (sB : ℕ) (g : GateShape d) (h : ℝ) :
    Vertex d → ℝ
  | .lane .a k p j => openLane d .a bA sA (lapMean d .b bB) h k p j
  | .head .a k => openHead d .a bA (lapMean d .b bB) h k
  | .lane .b k p j => lapLane d .b bB sB k p j
  | .head .b k => lapHead d .b bB k
  | .laneGate i p j => gateLaneBias d bB sB g i p j
  | .headGate i => gateHeadBias d bB g i

/-- **The mean–bias pair with ring `B` open**: the mean is that of the closed lap of ring `A` at
every vertex, and the bias is `openBiasB`, when `h` is the appraisal of the exit of the last head
of `B`. -/
theorem isMeanBias_openBiasB (bA : ℕ → Bool) (sA : ℕ) (bB : ℕ → Bool) (sB : ℕ)
    (g : GateShape d) (h : ℝ)
    (hh : ∀ k : Fin (Side.b.size d), (k : ℕ) + 1 = Side.b.size d →
      h = exitOffset d k + 24 - lapMean d .a bA + lapHead d .a bA (cyclicPred (bitOf k))) :
    IsMeanBias (weight d) (pairShape bA sA true bB sB false g).strategy
      (fun _ => lapMean d .a bA) (openBiasB d bA sA bB sB g h) := by
  refine ⟨fun _ => rfl, fun vertex => ?_⟩
  rw [Shape.strategy_apply, Shape.next_strategy]
  have hA : (pairShape bA sA true bB sB false g).ring .a = .lap bA sA true := rfl
  have hB : (pairShape bA sA true bB sB false g).ring .b = .lap bB sB false := rfl
  obtain ⟨hlane, hhead⟩ := lap_bias_eq (bias := openBiasB d bA sA bB sB g h) hA
    (fun _ _ _ => rfl) (fun _ => rfl)
  cases vertex with
  | lane r k p j =>
    cases r with
    | a => exact hlane k p j
    | b =>
      exact lane_bias_eq (fun _ _ => by rw [hB]; rfl)
        (X := openRoot d .b bB (lapMean d .a bA) h) (H := openHead d .b bB (lapMean d .a bA) h)
        (fun _ => openRoot_eq) (bias := openBiasB d bA sA bB sB g h)
        (fun _ _ _ => rfl) (fun _ => rfl) k p j
  | head r k =>
    cases r with
    | a => exact hhead k
    | b =>
      refine open_head_bias_eq hB (fun _ _ _ => rfl) (fun _ => rfl) (fun k hk => ?_) k
      rw [hh k hk]
      simp [weight, Move.target, openBiasB]
  | laneGate i p j =>
    cases hg : g.lane i p <;> simp [openBiasB, Shape.move, pairShape, weight, Move.target, hg]
  | headGate i =>
    cases hg : g.head i <;> simp [openBiasB, Shape.move, pairShape, weight, Move.target, hg]

/-- **The mean–bias pair with ring `A` open**: the mean is that of the closed lap of ring `B` at
every vertex, and the bias is `openBiasA`, when `h` is the appraisal of the exit of the last head
of `A`. -/
theorem isMeanBias_openBiasA (bA : ℕ → Bool) (sA : ℕ) (bB : ℕ → Bool) (sB : ℕ)
    (g : GateShape d) (h : ℝ)
    (hh : ∀ k : Fin (Side.a.size d), (k : ℕ) + 1 = Side.a.size d →
      h = -lapMean d .b bB + gateHeadBias d bB g k) :
    IsMeanBias (weight d) (pairShape bA sA false bB sB true g).strategy
      (fun _ => lapMean d .b bB) (openBiasA d bA sA bB sB g h) := by
  refine ⟨fun _ => rfl, fun vertex => ?_⟩
  rw [Shape.strategy_apply, Shape.next_strategy]
  have hA : (pairShape bA sA false bB sB true g).ring .a = .lap bA sA false := rfl
  have hB : (pairShape bA sA false bB sB true g).ring .b = .lap bB sB true := rfl
  obtain ⟨hlane, hhead⟩ := lap_bias_eq (bias := openBiasA d bA sA bB sB g h) hB
    (fun _ _ _ => rfl) (fun _ => rfl)
  cases vertex with
  | lane r k p j =>
    cases r with
    | a =>
      exact lane_bias_eq (fun _ _ => by rw [hA]; rfl)
        (X := openRoot d .a bA (lapMean d .b bB) h) (H := openHead d .a bA (lapMean d .b bB) h)
        (fun _ => openRoot_eq) (bias := openBiasA d bA sA bB sB g h)
        (fun _ _ _ => rfl) (fun _ => rfl) k p j
    | b => exact hlane k p j
  | head r k =>
    cases r with
    | a =>
      refine open_head_bias_eq hA (fun _ _ _ => rfl) (fun _ => rfl) (fun k hk => ?_) k
      rw [hh k hk]
      simp [weight, Move.target, openBiasA]
    | b => exact hhead k
  | laneGate i p j =>
    cases hg : g.lane i p <;>
      simp [openBiasA, gateLaneBias, Shape.move, pairShape, weight, Move.target, hg]
  | headGate i =>
    cases hg : g.head i <;>
      simp [openBiasA, gateHeadBias, Shape.move, pairShape, weight, Move.target, hg]

/-! ### The mean–bias pair with two closed laps -/

variable (d) in
/-- The mean with a closed lap on each ring: the mean of the lap of `bA` on ring `A`, and the
mean of the lap of `bB` on ring `B` and at the private gates. -/
def twoLapMean (bA bB : ℕ → Bool) : Vertex d → ℝ
  | .lane .a .. => lapMean d .a bA
  | .head .a _ => lapMean d .a bA
  | .lane .b .. => lapMean d .b bB
  | .head .b _ => lapMean d .b bB
  | .laneGate .. => lapMean d .b bB
  | .headGate _ => lapMean d .b bB

variable (d) in
/-- The bias with a closed lap on each ring, normalized to `0` at the selected roots of `A_0`
and `B_0`. -/
def twoLapBias (bA : ℕ → Bool) (sA : ℕ) (bB : ℕ → Bool) (sB : ℕ) (g : GateShape d) :
    Vertex d → ℝ
  | .lane .a k p j => lapLane d .a bA sA k p j
  | .head .a k => lapHead d .a bA k
  | .lane .b k p j => lapLane d .b bB sB k p j
  | .head .b k => lapHead d .b bB k
  | .laneGate i p j => gateLaneBias d bB sB g i p j
  | .headGate i => gateHeadBias d bB g i

/-- **The mean–bias pair with two closed laps.** -/
theorem isMeanBias_twoLap (bA : ℕ → Bool) (sA : ℕ) (bB : ℕ → Bool) (sB : ℕ) (g : GateShape d) :
    IsMeanBias (weight d) (pairShape bA sA true bB sB true g).strategy (twoLapMean d bA bB)
      (twoLapBias d bA sA bB sB g) := by
  have hA : (pairShape bA sA true bB sB true g).ring .a = .lap bA sA true := rfl
  have hB : (pairShape bA sA true bB sB true g).ring .b = .lap bB sB true := rfl
  refine ⟨fun vertex => ?_, fun vertex => ?_⟩
  · rw [Shape.next_strategy]
    cases vertex with
    | lane r k p j =>
      cases r with
      | a =>
        rw [Shape.move_lane_of_lap hA]
        split_ifs
        · simp only [Move.target, advanceTarget]
          split_ifs <;> rfl
        · rfl
      | b =>
        rw [Shape.move_lane_of_lap hB]
        split_ifs
        · simp only [Move.target, advanceTarget]
          split_ifs <;> rfl
        · rfl
    | head r k =>
      cases r with
      | a => rw [Shape.move_head_of_lap hA, ite_eq_left (Or.inl rfl)]; rfl
      | b => rw [Shape.move_head_of_lap hB, ite_eq_left (Or.inl rfl)]; rfl
    | laneGate i p j =>
      simp only [Shape.move, pairShape]
      cases g.lane i p <;> rfl
    | headGate i =>
      simp only [Shape.move, pairShape]
      cases g.head i <;> rfl
  · rw [Shape.strategy_apply, Shape.next_strategy]
    obtain ⟨hlaneA, hheadA⟩ := lap_bias_eq (bias := twoLapBias d bA sA bB sB g) hA
      (fun _ _ _ => rfl) (fun _ => rfl)
    obtain ⟨hlaneB, hheadB⟩ := lap_bias_eq (bias := twoLapBias d bA sA bB sB g) hB
      (fun _ _ _ => rfl) (fun _ => rfl)
    cases vertex with
    | lane r k p j =>
      cases r with
      | a => exact hlaneA k p j
      | b => exact hlaneB k p j
    | head r k =>
      cases r with
      | a => exact hheadA k
      | b => exact hheadB k
    | laneGate i p j =>
      cases hg : g.lane i p <;>
        simp [twoLapBias, twoLapMean, gateLaneBias, Shape.move, pairShape, weight, Move.target,
          hg]
    | headGate i =>
      cases hg : g.head i <;>
        simp [twoLapBias, twoLapMean, gateHeadBias, Shape.move, pairShape, weight, Move.target,
          hg]

/-! ### Closed walks -/

section ClosedWalk

variable {σ : Shape d} {R : Side} {b : ℕ → Bool} {s : ℕ}

/-- Under a closed lap the strategy moves along its encoded closed walk. -/
theorem next_lapVertex_of (hσ : σ.ring R = .lap b s true) (c : Fin (6 * R.size d)) :
    σ.strategy.next (lapVertex d R b c) = lapVertex d R b (cyclicSucc c) := by
  have hring : σ.ring R = (lapShape R b s σ.gate).ring R := by simp [lapShape, hσ]
  have hmove : σ.move (lapVertex d R b c) = (lapShape R b s σ.gate).move (lapVertex d R b c) := by
    unfold lapVertex
    split
    · exact Shape.move_lane_congr hring _ _ _
    · exact Shape.move_head_congr hring _
  rw [Shape.next_strategy, hmove, ← Shape.next_strategy, next_lapVertex]

/-- Iterating a strategy with a closed lap moves along its encoded closed walk. -/
theorem iterate_next_lapVertex_of (hσ : σ.ring R = .lap b s true) (c : Fin (6 * R.size d))
    (m : ℕ) : σ.strategy.next^[m] (lapVertex d R b c) = lapVertex d R b (cyclicSucc^[m] c) := by
  induction m generalizing c with
  | zero => rfl
  | succ m ih => rw [iterate_succ_apply, next_lapVertex_of hσ, ih, iterate_succ_apply]

/-- The encoded closed walk of a closed lap is closed under the strategy. -/
theorem onLap_next_of (hσ : σ.ring R = .lap b s true) {vertex : Vertex d}
    (hvertex : OnLap d R b vertex) : OnLap d R b (σ.strategy.next vertex) := by
  obtain ⟨c, rfl⟩ := exists_lapVertex_eq hvertex
  rw [next_lapVertex_of hσ]
  exact onLap_lapVertex _

/-- Any two vertices of the encoded closed walk of a closed lap lie on one closed walk. -/
theorem exists_iterate_next_eq_of (hσ : σ.ring R = .lap b s true) {vertex vertex' : Vertex d}
    (hvertex : OnLap d R b vertex) (hvertex' : OnLap d R b vertex') :
    ∃ m, σ.strategy.next^[m] vertex = vertex' := by
  obtain ⟨c, rfl⟩ := exists_lapVertex_eq hvertex
  obtain ⟨c', rfl⟩ := exists_lapVertex_eq hvertex'
  obtain ⟨m, hm⟩ := exists_iterate_cyclicSucc_eq c c'
  exact ⟨m, by rw [iterate_next_lapVertex_of hσ, hm]⟩

/-- The vertices of the encoded closed walk of a closed lap are periodic points. -/
theorem mem_periodicPts_of_onLap (hσ : σ.ring R = .lap b s true) {vertex : Vertex d}
    (hvertex : OnLap d R b vertex) : vertex ∈ periodicPts σ.strategy.next := by
  obtain ⟨c, rfl⟩ := exists_lapVertex_eq hvertex
  refine ⟨6 * R.size d, c.pos, ?_⟩
  change σ.strategy.next^[6 * R.size d] (lapVertex d R b c) = lapVertex d R b c
  rw [iterate_next_lapVertex_of hσ, iterate_cyclicSucc_self]

end ClosedWalk

section Ranks

variable {bA bB : ℕ → Bool} {sA sB : ℕ} {g : GateShape d}

variable (d) in
/-- A rank decreasing off the encoded closed walk of `A` while ring `B` holds an open lap:
`5 - j` on the opposite lanes of `A`, `6 (3d - 1 - k) + 6 - j` and `6 (3d - 1 - k) + 1` on the
lane vertices and heads of block `k` of `B`, and `18d + 1` at the private gates. -/
def openRankB (bA : ℕ → Bool) : Vertex d → ℕ
  | .lane .a k p j => if p = bA (bitPos d .a k) then 0 else 5 - j
  | .head .a _ => 0
  | .lane .b k _ j => 6 * (3 * d - 1 - k) + 6 - j
  | .head .b k => 6 * (3 * d - 1 - k) + 1
  | .laneGate .. => 18 * d + 1
  | .headGate _ => 18 * d + 1

variable (d) in
/-- A rank decreasing off the encoded closed walk of `B` while ring `A` holds an open lap:
`5 - j` on the opposite lanes of `B`, `6` at the private gates, and `6 (d - 1 - k) + 13 - j` and
`6 (d - 1 - k) + 8` on the lane vertices and heads of block `k` of `A`. -/
def openRankA (bB : ℕ → Bool) : Vertex d → ℕ
  | .lane .b k p j => if p = bB (bitPos d .b k) then 0 else 5 - j
  | .head .b _ => 0
  | .lane .a k _ j => 6 * (d - 1 - k) + 13 - j
  | .head .a k => 6 * (d - 1 - k) + 8
  | .laneGate .. => 6
  | .headGate _ => 6

variable (d) in
/-- A rank decreasing off the two encoded closed walks: `5 - j` on the opposite lanes and `6` at
the private gates. -/
def twoLapRank (bA bB : ℕ → Bool) : Vertex d → ℕ
  | .lane .a k p j => if p = bA (bitPos d .a k) then 0 else 5 - j
  | .lane .b k p j => if p = bB (bitPos d .b k) then 0 else 5 - j
  | .head _ _ => 0
  | .laneGate .. => 6
  | .headGate _ => 6

/-- Off the encoded closed walk of a closed lap, the opposite lanes of its ring descend to the
heads. -/
theorem rank_lane_of_lap {σ : Shape d} {R : Side} {b : ℕ → Bool} {s : ℕ}
    (hσ : σ.ring R = .lap b s true) (rank : Vertex d → ℕ)
    (hrank : ∀ (k : Fin (R.size d)) (p : Bool) (j : Fin 5), p ≠ b (bitPos d R k) →
      rank (.lane R k p j) = 5 - j)
    (hhead : ∀ k : Fin (R.size d), rank (.head R k) = 0) {k : Fin (R.size d)} {p : Bool} (j : Fin 5)
    (hp : p ≠ b (bitPos d R k)) :
    rank (σ.strategy.next (.lane R k p j)) < rank (.lane R k p j) := by
  have hj := j.isLt
  rw [Shape.next_strategy, Shape.move_lane_of_lap hσ, hrank k p j hp]
  split_ifs
  · simp only [Move.target, advanceTarget]
    split_ifs with h4
    · rw [hrank k p _ hp]
      simp only
      omega
    · rw [hhead]
      omega
  · simp only [Move.target]
    rw [hhead]
    omega

/-- Off the encoded closed walk of `A` the rank `openRankB` decreases. -/
theorem openRankB_next_lt {vertex : Vertex d} (hvertex : ¬OnLap d .a bA vertex) :
    openRankB d bA ((pairShape bA sA true bB sB false g).strategy.next vertex) <
      openRankB d bA vertex := by
  have hA : (pairShape bA sA true bB sB false g).ring .a = .lap bA sA true := rfl
  have hB : (pairShape bA sA true bB sB false g).ring .b = .lap bB sB false := rfl
  cases vertex with
  | lane r k p j =>
    have hj := j.isLt
    have hk := k.isLt
    cases r with
    | a =>
      refine rank_lane_of_lap hA _ (fun k p j hp => by simp [openRankB, hp])
        (fun _ => rfl) j (fun hp => hvertex ⟨rfl, hp⟩)
    | b =>
      rw [Shape.next_strategy, Shape.move_lane_of_lap hB]
      simp only [Side.size_b] at hk
      split_ifs
      · simp only [Move.target, advanceTarget]
        split_ifs <;> simp only [openRankB] <;> omega
      · simp only [Move.target, openRankB]
        omega
  | head r k =>
    have hk := k.isLt
    cases r with
    | a => exact absurd rfl hvertex
    | b =>
      rw [Shape.next_strategy, Shape.move_head_of_lap hB]
      simp only [Side.size_b] at hk
      by_cases hlt : (k : ℕ) + 1 < 3 * d
      · have hsucc : (cyclicSucc k : ℕ) = k + 1 := by
          rw [val_cyclicSucc, ite_eq_left (by simpa using hlt)]
        rw [ite_eq_left (Or.inr (by simpa using hlt))]
        simp only [Move.target, openRankB, hsucc, Fin.val_zero]
        omega
      · rw [ite_eq_right (by simpa using hlt)]
        simp only [Move.target, openRankB]
        omega
  | laneGate i p j =>
    have hi := i.isLt
    simp only [Shape.next_strategy, Shape.move, pairShape]
    cases g.lane i p <;> simp only [Move.target, openRankB, val_firstBlock, val_middleBlock,
      Fin.val_zero] <;> omega
  | headGate i =>
    have hi := i.isLt
    simp only [Shape.next_strategy, Shape.move, pairShape]
    cases g.head i <;> simp only [Move.target, openRankB] <;> omega

/-- Off the encoded closed walk of `B` the rank `openRankA` decreases. -/
theorem openRankA_next_lt {vertex : Vertex d} (hvertex : ¬OnLap d .b bB vertex) :
    openRankA d bB ((pairShape bA sA false bB sB true g).strategy.next vertex) <
      openRankA d bB vertex := by
  have hA : (pairShape bA sA false bB sB true g).ring .a = .lap bA sA false := rfl
  have hB : (pairShape bA sA false bB sB true g).ring .b = .lap bB sB true := rfl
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
        split_ifs <;> simp only [openRankA] <;> omega
      · simp only [Move.target, openRankA]
        omega
    | b =>
      refine rank_lane_of_lap hB _ (fun k p j hp => by simp [openRankA, hp])
        (fun _ => rfl) j (fun hp => hvertex ⟨rfl, hp⟩)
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
        simp only [Move.target, openRankA, hsucc, Fin.val_zero]
        omega
      · rw [ite_eq_right (by simpa using hlt)]
        simp only [Move.target, openRankA]
        omega
    | b => exact absurd rfl hvertex
  | laneGate i p j =>
    cases hg : g.lane i p <;> simp [Shape.next_strategy, Shape.move, pairShape, Move.target,
      openRankA, hg] <;> split_ifs <;> omega
  | headGate i =>
    cases hg : g.head i <;>
      simp [Shape.next_strategy, Shape.move, pairShape, Move.target, openRankA, hg]

/-- Off the two encoded closed walks the rank `twoLapRank` decreases. -/
theorem twoLapRank_next_lt {vertex : Vertex d}
    (hvertex : ¬(OnLap d .a bA vertex ∨ OnLap d .b bB vertex)) :
    twoLapRank d bA bB ((pairShape bA sA true bB sB true g).strategy.next vertex) <
      twoLapRank d bA bB vertex := by
  have hA : (pairShape bA sA true bB sB true g).ring .a = .lap bA sA true := rfl
  have hB : (pairShape bA sA true bB sB true g).ring .b = .lap bB sB true := rfl
  cases vertex with
  | lane r k p j =>
    cases r with
    | a =>
      exact rank_lane_of_lap hA _ (fun k p j hp => by simp [twoLapRank, hp])
        (fun _ => rfl) j (fun hp => hvertex (Or.inl ⟨rfl, hp⟩))
    | b =>
      exact rank_lane_of_lap hB _ (fun k p j hp => by simp [twoLapRank, hp])
        (fun _ => rfl) j (fun hp => hvertex (Or.inr ⟨rfl, hp⟩))
  | head r k =>
    cases r with
    | a => exact absurd (Or.inl rfl) hvertex
    | b => exact absurd (Or.inr rfl) hvertex
  | laneGate i p j =>
    cases hg : g.lane i p <;> simp [Shape.next_strategy, Shape.move, pairShape, Move.target,
      twoLapRank, hg] <;> split_ifs <;> omega
  | headGate i =>
    cases hg : g.head i <;>
      simp [Shape.next_strategy, Shape.move, pairShape, Move.target, twoLapRank, hg]

/-- **With ring `B` open, the only closed walk is the encoded one of `A`.** -/
theorem mem_periodicPts_openB_iff {vertex : Vertex d} :
    vertex ∈ periodicPts (pairShape bA sA true bB sB false g).strategy.next ↔
      OnLap d .a bA vertex :=
  ⟨mem_of_mem_periodicPts_of_rank (fun _ => onLap_next_of rfl) (openRankB d bA)
    (fun _ => openRankB_next_lt), mem_periodicPts_of_onLap rfl⟩

/-- **With ring `A` open, the only closed walk is the encoded one of `B`.** -/
theorem mem_periodicPts_openA_iff {vertex : Vertex d} :
    vertex ∈ periodicPts (pairShape bA sA false bB sB true g).strategy.next ↔
      OnLap d .b bB vertex :=
  ⟨mem_of_mem_periodicPts_of_rank (fun _ => onLap_next_of rfl) (openRankA d bB)
    (fun _ => openRankA_next_lt), mem_periodicPts_of_onLap rfl⟩

/-- **With two closed laps, the closed walks are the two encoded ones.** -/
theorem mem_periodicPts_twoLap_iff {vertex : Vertex d} :
    vertex ∈ periodicPts (pairShape bA sA true bB sB true g).strategy.next ↔
      OnLap d .a bA vertex ∨ OnLap d .b bB vertex :=
  ⟨mem_of_mem_periodicPts_of_rank
    (fun _ h => h.imp (onLap_next_of rfl) (onLap_next_of rfl)) (twoLapRank d bA bB)
    (fun _ => twoLapRank_next_lt),
    fun h => h.elim (mem_periodicPts_of_onLap rfl) (mem_periodicPts_of_onLap rfl)⟩

/-- With ring `B` open the closed walks have distinct means. -/
theorem hasDistinctCycleMeans_openB :
    HasDistinctCycleMeans (weight d) (pairShape bA sA true bB sB false g).strategy :=
  hasDistinctCycleMeans_of_forall_exists_iterate fun _ hvertex _ hvertex' =>
    exists_iterate_next_eq_of rfl (mem_periodicPts_openB_iff.1 hvertex)
      (mem_periodicPts_openB_iff.1 hvertex')

/-- With ring `A` open the closed walks have distinct means. -/
theorem hasDistinctCycleMeans_openA :
    HasDistinctCycleMeans (weight d) (pairShape bA sA false bB sB true g).strategy :=
  hasDistinctCycleMeans_of_forall_exists_iterate fun _ hvertex _ hvertex' =>
    exists_iterate_next_eq_of rfl (mem_periodicPts_openA_iff.1 hvertex)
      (mem_periodicPts_openA_iff.1 hvertex')

/-- On the encoded closed walk of `A` the mean with two closed laps is that of `A`. -/
theorem twoLapMean_of_onLap_a {vertex : Vertex d} (hvertex : OnLap d .a bA vertex) :
    twoLapMean d bA bB vertex = lapMean d .a bA := by
  cases vertex with
  | lane r k p j => obtain ⟨rfl, _⟩ := hvertex; rfl
  | head r k => cases hvertex; rfl
  | laneGate => exact hvertex.elim
  | headGate => exact hvertex.elim

/-- On the encoded closed walk of `B` the mean with two closed laps is that of `B`. -/
theorem twoLapMean_of_onLap_b {vertex : Vertex d} (hvertex : OnLap d .b bB vertex) :
    twoLapMean d bA bB vertex = lapMean d .b bB := by
  cases vertex with
  | lane r k p j => obtain ⟨rfl, _⟩ := hvertex; rfl
  | head r k => cases hvertex; rfl
  | laneGate => exact hvertex.elim
  | headGate => exact hvertex.elim

/-- With two closed laps of distinct means the closed walks have distinct means. -/
theorem hasDistinctCycleMeans_twoLap (hne : lapMean d .a bA ≠ lapMean d .b bB) :
    HasDistinctCycleMeans (weight d) (pairShape bA sA true bB sB true g).strategy := by
  intro vertex hvertex vertex' hvertex' hmean
  have h := isMeanBias_twoLap (d := d) bA sA bB sB g
  rw [← h.mean_eq_cycleMean, ← h.mean_eq_cycleMean] at hmean
  rcases mem_periodicPts_twoLap_iff.1 hvertex with hA | hB <;>
    rcases mem_periodicPts_twoLap_iff.1 hvertex' with hA' | hB'
  · exact exists_iterate_next_eq_of rfl hA hA'
  · rw [twoLapMean_of_onLap_a hA, twoLapMean_of_onLap_b hB'] at hmean
    exact absurd hmean hne
  · rw [twoLapMean_of_onLap_b hB, twoLapMean_of_onLap_a hA'] at hmean
    exact absurd hmean.symm hne
  · exact exists_iterate_next_eq_of rfl hB hB'

end Ranks

/-! ### The strategies of the run after `3n + 1` and `3n + 2` steps -/

variable (d) in
/-- The bias of the last head of `B` while it builds the open lap and ring `A` holds the closed
lap of `b`: the weight `K_(3d-1) + 24` of its exit, minus the mean, plus the bias `X_(d-1) - μ`
of the head of `A_(d-2)`. -/
def lastHeadB (b : ℕ → Bool) : ℝ :=
  exitOffset d (3 * d - 1) + 24 - 2 * lapMean d .a b + lapRoot d .a b (d - 1)

variable (d) in
/-- The bias of the last head of `A` while it builds the open lap and ring `B` holds the closed
lap of `b` with the private gates of `b`: its exit enters its private gate, which moves to the
head of `B_(d-2)` when no bit of `b` below `d - 1` is zero and to the head of `B_(2d-2)`
otherwise. -/
def lastHeadA (b : ℕ → Bool) : ℝ :=
  exitOffset d (d - 1) - 3 * lapMean d .b b +
    if zerosBelow b (d - 1) = 0 then 32 + lapRoot d .b b (d - 1)
    else 24 + lapRoot d .b b (2 * d - 1)

/-- `lastHeadB` is the appraisal of the exit of the last head of `B`. -/
theorem lastHeadB_eq (b : ℕ → Bool) (k : Fin (Side.b.size d))
    (hk : (k : ℕ) + 1 = Side.b.size d) :
    lastHeadB d b =
      exitOffset d k + 24 - lapMean d .a b + lapHead d .a b (cyclicPred (bitOf k)) := by
  simp only [Side.size_b] at hk
  have hbit : (bitOf k : ℕ) = d - 1 := by
    simp only [bitOf, bitPos]
    split_ifs <;> omega
  rw [lapHead_cyclicPred (r := .a) (n := d) rfl, hbit, lastHeadB, show (k : ℕ) = 3 * d - 1 by omega]
  ring

/-- `lastHeadA` is the appraisal of the exit of the last head of `A`. -/
theorem lastHeadA_eq (b : ℕ → Bool) (k : Fin d) (hk : (k : ℕ) + 1 = d) :
    lastHeadA d b = -lapMean d .b b + gateHeadBias d b (.ofWord b) k := by
  have hk' : (k : ℕ) = d - 1 := by omega
  have e1 := lapHead_cyclicPred (d := d) (r := .b) (b := b) rfl (firstBlock k)
  have e2 := lapHead_cyclicPred (d := d) (r := .b) (b := b) rfl (middleBlock k)
  simp only [val_firstBlock, val_middleBlock] at e1 e2
  rw [show d + (k : ℕ) = 2 * d - 1 by omega] at e2
  rw [hk'] at e1
  simp only [gateHeadBias, GateShape.ofWord, decide_eq_true_eq, lastHeadA, hk']
  split_ifs
  · rw [e1]
    ring
  · rw [e2]
    ring

variable (d) in
/-- The bias after `3n + 1` steps: `openBiasB` while ring `B` is built (`n` even) and
`openBiasA` while ring `A` is built (`n` odd). -/
def passBias (n : ℕ) : Vertex d → ℝ :=
  if n % 2 = 0 then
    openBiasB d (word n) (baseSuffix n + 1) (word n) 1 .opening (lastHeadB d (word n))
  else openBiasA d (word (n + 1)) 1 (word n) 3 (.ofWord (word n)) (lastHeadA d (word n))

variable (d) in
/-- The mean after `3n + 2` steps: that of the closed lap of each ring on its vertices, and that
of ring `B` at the private gates. -/
def passMean (n : ℕ) : Vertex d → ℝ :=
  if n % 2 = 0 then twoLapMean d (word n) (word n) else twoLapMean d (word (n + 1)) (word n)

variable (d) in
/-- The bias after `3n + 2` steps. -/
def passBias' (n : ℕ) : Vertex d → ℝ :=
  if n % 2 = 0 then twoLapBias d (word n) (baseSuffix n + 2) (word n) 2 (.ofWord (word n))
  else twoLapBias d (word (n + 1)) 2 (word n) 4 (.ofWord (word n))

/-- After `3n + 1` steps, `n` even, the run is at a shape with ring `B` open. -/
theorem runStrategy_three_mul_add_one_of_even {n : ℕ} (hn : n < passages d) (he : n % 2 = 0) :
    runStrategy d (3 * n + 1) =
      (pairShape (word n) (baseSuffix n + 1) true (word n) 1 false .opening).strategy := by
  rw [runStrategy, runShape_three_mul_add_one hn, passageShape_one_of_even he]

/-- After `3n + 1` steps, `n` odd, the run is at a shape with ring `A` open. -/
theorem runStrategy_three_mul_add_one_of_odd {n : ℕ} (hn : n < passages d) (ho : n % 2 = 1) :
    runStrategy d (3 * n + 1) =
      (pairShape (word (n + 1)) 1 false (word n) 3 true (.ofWord (word n))).strategy := by
  rw [runStrategy, runShape_three_mul_add_one hn, passageShape_one_of_odd ho]

/-- After `3n + 2` steps, `n` even, the run is at a shape with two closed laps. -/
theorem runStrategy_three_mul_add_two_of_even {n : ℕ} (hn : n < passages d) (he : n % 2 = 0) :
    runStrategy d (3 * n + 2) =
      (pairShape (word n) (baseSuffix n + 2) true (word n) 2 true (.ofWord (word n))).strategy := by
  rw [runStrategy, runShape_three_mul_add_two hn, passageShape_two_of_even he]

/-- After `3n + 2` steps, `n` odd, the run is at a shape with two closed laps. -/
theorem runStrategy_three_mul_add_two_of_odd {n : ℕ} (hn : n < passages d) (ho : n % 2 = 1) :
    runStrategy d (3 * n + 2) =
      (pairShape (word (n + 1)) 2 true (word n) 4 true (.ofWord (word n))).strategy := by
  rw [runStrategy, runShape_three_mul_add_two hn, passageShape_two_of_odd ho]

/-- **The mean–bias pair after `3n + 1` steps**: one basin, of the mean `μ_n` of `C_n`. -/
theorem isMeanBias_runStrategy_three_mul_add_one {n : ℕ} (hn : n < passages d) :
    IsMeanBias (weight d) (runStrategy d (3 * n + 1)) (fun _ => baseMean d n) (passBias d n) := by
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · rw [runStrategy_three_mul_add_one_of_even hn he, passBias, ite_eq_left he, baseMean,
      activeSide, ite_eq_left he]
    exact isMeanBias_openBiasB _ _ _ _ _ _ (lastHeadB_eq _)
  · rw [runStrategy_three_mul_add_one_of_odd hn ho, passBias, ite_eq_right (by omega), baseMean,
      activeSide, ite_eq_right (by omega)]
    exact isMeanBias_openBiasA _ _ _ _ _ _ (lastHeadA_eq _)

/-- **The mean–bias pair after `3n + 2` steps**: two basins, ring `A` with the mean of its
closed lap, and ring `B` with the private gates with the mean of its closed lap. -/
theorem isMeanBias_runStrategy_three_mul_add_two {n : ℕ} (hn : n < passages d) :
    IsMeanBias (weight d) (runStrategy d (3 * n + 2)) (passMean d n) (passBias' d n) := by
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · rw [runStrategy_three_mul_add_two_of_even hn he, passMean, passBias', ite_eq_left he,
      ite_eq_left he]
    exact isMeanBias_twoLap _ _ _ _ _
  · rw [runStrategy_three_mul_add_two_of_odd hn ho, passMean, passBias', ite_eq_right (by omega),
      ite_eq_right (by omega)]
    exact isMeanBias_twoLap _ _ _ _ _

/-- After `3n + 1` steps the only closed walk is the old encoded one `C_n`. -/
theorem mem_periodicPts_runStrategy_three_mul_add_one_iff {n : ℕ} (hn : n < passages d)
    {vertex : Vertex d} :
    vertex ∈ periodicPts (runStrategy d (3 * n + 1)).next ↔
      OnLap d (activeSide n) (word n) vertex := by
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · rw [runStrategy_three_mul_add_one_of_even hn he, activeSide, ite_eq_left he]
    exact mem_periodicPts_openB_iff
  · rw [runStrategy_three_mul_add_one_of_odd hn ho, activeSide, ite_eq_right (by omega)]
    exact mem_periodicPts_openA_iff

/-- After `3n + 1` steps the closed walks have distinct means. -/
theorem hasDistinctCycleMeans_runStrategy_three_mul_add_one {n : ℕ} (hn : n < passages d) :
    HasDistinctCycleMeans (weight d) (runStrategy d (3 * n + 1)) := by
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · rw [runStrategy_three_mul_add_one_of_even hn he]
    exact hasDistinctCycleMeans_openB
  · rw [runStrategy_three_mul_add_one_of_odd hn ho]
    exact hasDistinctCycleMeans_openA

/-- The means of the encoded closed walks increase along the run: `μ_n < μ_(n+1)`. -/
theorem baseMean_lt_succ (hd : d ≠ 0) {n : ℕ} (hn : n < passages d) :
    baseMean d n < baseMean d (n + 1) := by
  rw [baseMean_eq hd hn.le, baseMean_eq hd (by omega)]
  have hpos : (0 : ℝ) < 6 * d * 2 ^ (d + 1) := by
    have : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
    positivity
  rw [div_lt_div_iff_of_pos_right hpos]
  push_cast
  linarith

/-- After `3n + 2` steps, ring `A` has the mean of `C_n` and ring `B` that of `C_(n+1)` when `n`
is even. -/
theorem lapMean_of_even {n : ℕ} (he : n % 2 = 0) :
    lapMean d .a (word n) = baseMean d n ∧ lapMean d .b (word n) = baseMean d (n + 1) := by
  refine ⟨by rw [baseMean, activeSide, ite_eq_left he], ?_⟩
  rw [baseMean, activeSide, ite_eq_right (by omega), word_succ_of_even he]

/-- After `3n + 2` steps, ring `B` has the mean of `C_n` and ring `A` that of `C_(n+1)` when `n`
is odd. -/
theorem lapMean_of_odd {n : ℕ} (ho : n % 2 = 1) :
    lapMean d .b (word n) = baseMean d n ∧ lapMean d .a (word (n + 1)) = baseMean d (n + 1) := by
  refine ⟨by rw [baseMean, activeSide, ite_eq_right (by omega)], ?_⟩
  rw [baseMean, activeSide, ite_eq_left (by omega)]

/-- **After `3n + 2` steps the closed walks are `C_n` and `C_(n+1)`.** -/
theorem mem_periodicPts_runStrategy_three_mul_add_two_iff {n : ℕ} (hn : n < passages d)
    {vertex : Vertex d} :
    vertex ∈ periodicPts (runStrategy d (3 * n + 2)).next ↔
      OnLap d (activeSide n) (word n) vertex ∨
        OnLap d (activeSide (n + 1)) (word (n + 1)) vertex := by
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · rw [runStrategy_three_mul_add_two_of_even hn he, activeSide, activeSide, ite_eq_left he,
      ite_eq_right (by omega), word_succ_of_even he]
    exact mem_periodicPts_twoLap_iff
  · rw [runStrategy_three_mul_add_two_of_odd hn ho, activeSide, activeSide,
      ite_eq_right (by omega), ite_eq_left (by omega), mem_periodicPts_twoLap_iff]
    exact or_comm

/-- After `3n + 2` steps the closed walks have distinct means. -/
theorem hasDistinctCycleMeans_runStrategy_three_mul_add_two (hd : d ≠ 0) {n : ℕ}
    (hn : n < passages d) : HasDistinctCycleMeans (weight d) (runStrategy d (3 * n + 2)) := by
  have hlt := baseMean_lt_succ hd hn
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · rw [runStrategy_three_mul_add_two_of_even hn he]
    obtain ⟨h1, h2⟩ := lapMean_of_even (d := d) he
    exact hasDistinctCycleMeans_twoLap (by rw [h1, h2]; exact hlt.ne)
  · rw [runStrategy_three_mul_add_two_of_odd hn ho]
    obtain ⟨h1, h2⟩ := lapMean_of_odd (d := d) ho
    exact hasDistinctCycleMeans_twoLap (by rw [h1, h2]; exact hlt.ne')

end Maths.HowardGated
