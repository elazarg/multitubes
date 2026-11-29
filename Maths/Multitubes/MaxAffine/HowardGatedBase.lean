/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.MaxAffine.HowardGated

/-!
# The gated two-ring instance: strategies with one closed lap

This file studies the positional strategies `Maths.HowardGated.lapShape R b s g` of the gated
two-ring instance (`Maths.HowardGated.graph`): the closed lap of a word `b` on ring `R` with
opposite suffix length `s`, every lane vertex and head of the other ring exiting, and arbitrary
private gates `g`.  The strategy after `3n` steps of the run, `n ≤ 2^(d+1) - 1`, is of this form
(`Maths.HowardGated.baseShape`).

**The encoded closed walk.**  The selected lanes and the heads of `R` form the only closed walk
of the strategy (`Maths.HowardGated.mem_periodicPts_lapShape_iff`): it is the orbit of the
`6N` vertices `Maths.HowardGated.lapVertex`, where `N` is the number of blocks of `R`, and every
other vertex reaches it, which a rank decreasing off the closed walk shows.  In particular the
closed walks of the strategy have distinct means
(`Maths.HowardGated.hasDistinctCycleMeans_lapShape`), so by
`Maths.HowardIteration.isStep_iff_of_hasDistinctCycleMeans` the steps from it do not depend on
the mean–bias pair.

**The mean.**  Write `r_k` for the last-advance reward of the selected lane of block `k`
(`Maths.HowardGated.selReward`).  The mean of the strategy at every vertex is
`μ = (∑_k r_k) / (6N)` (`Maths.HowardGated.lapMean`, `Maths.HowardGated.cycleMean_lapShape`).
With the word value `W = ∑_(i<d) b_i f_i` (`Maths.HowardGated.wordValue`) this is
`μ_A = W / (6d)` on ring `A` (`Maths.HowardGated.lapMean_a`) and `μ_B = (W + 2^-(d+1)) / (6d)` on
ring `B` (`Maths.HowardGated.lapMean_b`), since the three blocks of ring `B` carrying bit `i`
contribute `3 f_i b_i + ε` in total.  For the bits of `l < 2^d` the word value is `l / 2^d`
(`Maths.HowardGated.wordValue_testBit`), so the encoded closed walk after `3n` steps has mean
`n / (6d 2^(d+1))` (`Maths.HowardGated.baseMean_eq`,
`Maths.HowardGated.cycleMean_runStrategy`).

**A mean–bias pair.**  Normalize the bias to `0` at the selected root of block `0` of `R`.  Along
the closed walk, the selected root `X_k` and the head `H_k` of block `k` have biases
(`Maths.HowardGated.lapRoot`, `Maths.HowardGated.lapHead`)
`X_k = 6kμ - ∑_(m<k) r_m` and `H_k = X_k - r_k + 5μ`, so that `X_(k+1) - X_k = 6μ - r_k` and
`H_k = X_(k+1) - μ`; the lane vertex at position `j` of the selected lane has bias `X_k + jμ`,
and on the opposite lane a vertex that advances has bias `H_k + r'_k - (5 - j)μ` and one that
resets `H_k - 24 - μ` (`Maths.HowardGated.lapLane`).  A vertex that exits has the weight of its
exit minus `μ` plus the bias of its target, and the private gates likewise
(`Maths.HowardGated.lapBias`).  This is a mean–bias pair with constant mean `μ`
(`Maths.HowardGated.isMeanBias_lapShape`).

## Main definitions

* `Maths.HowardGated.selReward`, `Maths.HowardGated.lapMean`, `Maths.HowardGated.wordValue`: the
  selected rewards, the mean of a lap, and the value of a word.
* `Maths.HowardGated.lapRoot`, `Maths.HowardGated.lapHead`, `Maths.HowardGated.lapLane`: the
  biases on the active ring.
* `Maths.HowardGated.lapBias`: the bias of `lapShape R b s g`.
* `Maths.HowardGated.OnLap`, `Maths.HowardGated.lapVertex`: the vertices of the encoded closed
  walk.
* `Maths.HowardGated.baseMean`, `Maths.HowardGated.baseBias`: the mean–bias pair after `3n`
  steps of the run.

## Main results

* `Maths.HowardGated.isMeanBias_lapShape`: **the mean–bias pair of a strategy with one closed
  lap**.
* `Maths.HowardGated.mem_periodicPts_lapShape_iff`: its only closed walk is the encoded one.
* `Maths.HowardGated.hasDistinctCycleMeans_lapShape` and `Maths.HowardGated.cycleMean_lapShape`:
  distinct cycle means, and the cycle mean at every vertex.
* `Maths.HowardGated.lapMean_a`, `Maths.HowardGated.lapMean_b`,
  `Maths.HowardGated.wordValue_testBit`: the means of the encoded closed walks.
* `Maths.HowardGated.isMeanBias_runStrategy`,
  `Maths.HowardGated.mem_periodicPts_runStrategy_iff`,
  `Maths.HowardGated.hasDistinctCycleMeans_runStrategy`, `Maths.HowardGated.baseMean_eq`,
  `Maths.HowardGated.cycleMean_runStrategy`: **after `3n` steps of the run** the strategy has
  only the encoded closed walk `C_n`, of mean `n / (6d 2^(d+1))`, and an explicit mean–bias
  pair.
* `Maths.HowardGated.baseMean_lt`: these means stay below `1 / (6d)`.

## Tags

Howard's algorithm, policy iteration, max-plus, cycle mean, bias, binary counter
-/

@[expose] public section

noncomputable section

/-! ### Periodic points reached along a decreasing rank -/

namespace Maths.HowardIteration

open Function

variable {α : Type*} {f : α → α} {P : α → Prop}

/-- If a rank strictly decreases along a self-map outside a set, every point reaches the set. -/
theorem exists_iterate_of_rank (rank : α → ℕ) (hrank : ∀ x, ¬P x → rank (f x) < rank x)
    (x : α) : ∃ m, P (f^[m] x) := by
  induction hx : rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases hP : P x
    · exact ⟨0, hP⟩
    · obtain ⟨m, hm⟩ := ih _ (hx ▸ hrank x hP) (f x) rfl
      exact ⟨m + 1, by rwa [iterate_succ_apply]⟩

/-- **Periodic points along a rank.**  If a set is closed under a self-map and a rank strictly
decreases along the map outside it, every periodic point lies in the set. -/
theorem mem_of_mem_periodicPts_of_rank (hP : ∀ x, P x → P (f x)) (rank : α → ℕ)
    (hrank : ∀ x, ¬P x → rank (f x) < rank x) {x : α} (hx : x ∈ periodicPts f) : P x := by
  obtain ⟨n, hn, hper⟩ := hx
  obtain ⟨m, hm⟩ := exists_iterate_of_rank rank hrank x
  have hclosed : ∀ k, P (f^[k + m] x) := by
    intro k
    induction k with
    | zero => simpa using hm
    | succ k ih =>
      rw [show k + 1 + m = (k + m) + 1 by omega, iterate_succ_apply']
      exact hP _ ih
  have hmul : f^[n * m] x = x := (hper.mul_const m).eq
  have hle : m ≤ n * m := Nat.le_mul_of_pos_left m hn
  have := hclosed (n * m - m)
  rwa [Nat.sub_add_cancel hle, hmul] at this

/-- The closed walks of a positional strategy have distinct means when any two of its periodic
points lie on one closed walk. -/
theorem hasDistinctCycleMeans_of_forall_exists_iterate {V E : Type*} [Fintype V]
    {G : EdgeGraph V E} {weight : E → ℝ} {choice : G.PositionalStrategy}
    (h : ∀ vertex ∈ periodicPts choice.next, ∀ vertex' ∈ periodicPts choice.next,
      ∃ k, choice.next^[k] vertex = vertex') :
    HasDistinctCycleMeans weight choice :=
  fun vertex hvertex vertex' hvertex' _ => h vertex hvertex vertex' hvertex'

end Maths.HowardIteration

namespace Maths.HowardGated

open Finset Function EdgeGraph EdgeGraph.PositionalStrategy HowardIteration

/-! ### The cyclic successor -/

/-- Below the last block, iterating the cyclic successor adds. -/
theorem val_iterate_cyclicSucc {n : ℕ} (k : Fin n) {m : ℕ} (hm : (k : ℕ) + m < n) :
    ((cyclicSucc^[m] k : Fin n) : ℕ) = k + m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iterate_succ_apply', val_cyclicSucc, ih (by omega), ite_eq_left (by omega)]
    omega

/-- From block `k` the cyclic successor reaches block `0` after `n - k` iterations. -/
theorem iterate_cyclicSucc_sub {n : ℕ} (k : Fin n) :
    cyclicSucc^[n - k] k = ⟨0, k.pos⟩ := by
  have hk := k.isLt
  obtain ⟨m, hm⟩ : ∃ m, n - k = m + 1 := ⟨n - k - 1, by omega⟩
  refine Fin.ext ?_
  rw [hm, iterate_succ_apply', val_cyclicSucc, val_iterate_cyclicSucc k (by omega),
    ite_eq_right (by omega)]

/-- From block `0` the cyclic successor reaches block `k` after `k` iterations. -/
theorem iterate_cyclicSucc_zero {n : ℕ} (k : Fin n) :
    cyclicSucc^[k] (⟨0, k.pos⟩ : Fin n) = k :=
  Fin.ext (by rw [val_iterate_cyclicSucc _ (by simp)]; simp)

/-- Every block of a ring is reached from every other by the cyclic successor. -/
theorem exists_iterate_cyclicSucc_eq {n : ℕ} (k k' : Fin n) : ∃ m, cyclicSucc^[m] k = k' :=
  ⟨k' + (n - k), by
    rw [iterate_add_apply, iterate_cyclicSucc_sub]
    exact iterate_cyclicSucc_zero k'⟩

/-- The cyclic successor returns after `n` iterations. -/
theorem iterate_cyclicSucc_self {n : ℕ} (k : Fin n) : cyclicSucc^[n] k = k := by
  have hk := k.isLt
  have h : n = (k : ℕ) + (n - k) := by omega
  calc cyclicSucc^[n] k = cyclicSucc^[(k : ℕ) + (n - k)] k :=
        congrArg (fun m => cyclicSucc^[m] k) h
    _ = k := by rw [iterate_add_apply, iterate_cyclicSucc_sub, iterate_cyclicSucc_zero]

/-! ### Biases along a closed lap -/

variable (d : ℕ)

/-- The last-advance reward `r_k` of the lane of block `k` selected by the word `b`. -/
def selReward (r : Side) (b : ℕ → Bool) (k : ℕ) : ℝ :=
  lastReward d r k (b (bitPos d r k))

/-- The mean `(∑_k r_k) / (6N)` of the closed lap of the word `b` on a ring of `N` blocks: its
`6N` moves collect the selected last-advance rewards and nothing else. -/
def lapMean (r : Side) (b : ℕ → Bool) : ℝ :=
  (∑ k ∈ range (r.size d), selReward d r b k) / (6 * r.size d)

/-- The bias `X_k = 6kμ - ∑_(m<k) r_m` of the selected root of block `k` of a closed lap,
normalized to `0` at block `0`. -/
def lapRoot (r : Side) (b : ℕ → Bool) (k : ℕ) : ℝ :=
  6 * k * lapMean d r b - ∑ m ∈ range k, selReward d r b m

/-- The bias `H_k = X_k - r_k + 5μ` of the head of block `k` of a closed lap. -/
def lapHead (r : Side) (b : ℕ → Bool) (k : ℕ) : ℝ :=
  lapRoot d r b k - selReward d r b k + 5 * lapMean d r b

/-- The bias of the vertex at position `j` of lane `p` of block `k` of a lap of the word `b`
with opposite suffix length `s`, for the mean `μ`, the selected root biases `X` and the head
biases `H`: `X_k + jμ` on the selected lane; on the opposite lane `H_k + r^p - (5 - j)μ` where it
advances and `H_k - 24 - μ` where it resets. -/
def laneBias (μ : ℝ) (X H : ℕ → ℝ) (r : Side) (b : ℕ → Bool) (s k : ℕ) (p : Bool) (j : ℕ) : ℝ :=
  if p = b (bitPos d r k) then X k + j * μ
  else if 5 ≤ j + s then H k + lastReward d r k p - (5 - j) * μ
  else H k - 24 - μ

/-- The lane biases of a closed lap with opposite suffix length `s`, normalized to `0` at the
selected root of block `0`. -/
def lapLane (r : Side) (b : ℕ → Bool) (s : ℕ) : ℕ → Bool → ℕ → ℝ :=
  laneBias d (lapMean d r b) (lapRoot d r b) (lapHead d r b) r b s

variable {d}

section LapEquations

variable {μ : ℝ} {X H : ℕ → ℝ} {r : Side} {b : ℕ → Bool} {s k : ℕ} {p : Bool}

/-- An advance from position `j < 4` lowers the bias by the mean. -/
theorem laneBias_advance {j : ℕ} (h : p = b (bitPos d r k) ∨ 5 ≤ j + s) :
    laneBias d μ X H r b s k p j = -μ + laneBias d μ X H r b s k p (j + 1) := by
  unfold laneBias
  by_cases hp : p = b (bitPos d r k)
  · rw [ite_eq_left hp, ite_eq_left hp]
    push_cast
    ring
  · have hs : 5 ≤ j + s := h.resolve_left hp
    rw [ite_eq_right hp, ite_eq_right hp, ite_eq_left hs, ite_eq_left (by omega)]
    push_cast
    ring

/-- The advance from position `4` collects the last-advance reward and reaches the head, when
`X_k = H_k + r_k - 5μ`. -/
theorem laneBias_four (hX : X k = H k + selReward d r b k - 5 * μ)
    (h : p = b (bitPos d r k) ∨ 5 ≤ 4 + s) :
    laneBias d μ X H r b s k p 4 = lastReward d r k p - μ + H k := by
  unfold laneBias
  by_cases hp : p = b (bitPos d r k)
  · rw [ite_eq_left hp, hX, selReward, ← hp]
    push_cast
    ring
  · rw [ite_eq_right hp, ite_eq_left (h.resolve_left hp)]
    push_cast
    ring

/-- A reset pays `-24` and reaches the head. -/
theorem laneBias_reset {j : ℕ} (hp : p ≠ b (bitPos d r k)) (hs : ¬5 ≤ j + s) :
    laneBias d μ X H r b s k p j = -24 - μ + H k := by
  unfold laneBias
  rw [ite_eq_right hp, ite_eq_right hs]
  ring

/-- The selected root of a closed lap: `X_k = H_k + r_k - 5μ`. -/
theorem lapRoot_eq : lapRoot d r b k = lapHead d r b k + selReward d r b k - 5 * lapMean d r b := by
  unfold lapHead
  ring

/-- A head enters the selected root of the next block: `H_k = X_(k+1) - μ`. -/
theorem lapHead_of_lt :
    lapHead d r b k = -lapMean d r b + lapLane d r b s (k + 1) (b (bitPos d r (k + 1))) 0 := by
  unfold lapLane laneBias lapHead lapRoot
  rw [ite_eq_left rfl, sum_range_succ]
  push_cast
  ring

/-- The last head enters the selected root of block `0`: `H_(N-1) = X_0 - μ`, since the
selected rewards sum to `6Nμ`. -/
theorem lapHead_last (hk : k + 1 = r.size d) :
    lapHead d r b k = -lapMean d r b + lapLane d r b s 0 (b (bitPos d r 0)) 0 := by
  have hpos : (0 : ℝ) < r.size d := by exact_mod_cast (show 0 < r.size d by omega)
  have hN : (6 * (r.size d : ℝ)) * lapMean d r b = ∑ m ∈ range (r.size d), selReward d r b m := by
    unfold lapMean
    field_simp
  have hsum := sum_range_succ (selReward d r b) k
  rw [hk] at hsum
  have hNk : (r.size d : ℝ) = k + 1 := by exact_mod_cast hk.symm
  rw [hNk] at hN
  unfold lapLane laneBias lapHead lapRoot
  rw [ite_eq_left rfl]
  simp only [range_zero, sum_empty, Nat.cast_zero]
  linear_combination hN + hsum

end LapEquations

/-- **The lane equations of a lap.**  If the lanes of ring `r` under a shape are those of a lap
of `b` with opposite suffix length `s`, whatever its heads do, and a family agrees with
`laneBias d μ X H` on the lane vertices of `r` and with `H` on its heads, where
`X_k = H_k + r_k - 5μ`, it satisfies the bias equations of the mean `μ` at the lane vertices of
`r`. -/
theorem lane_bias_eq {σ : Shape d} {r : Side} {b : ℕ → Bool} {s : ℕ}
    (hσ : ∀ k p, (σ.ring r).lane k p = if p = b (bitPos d r k) then some 5 else some s)
    {μ : ℝ} {X H : ℕ → ℝ}
    (hX : ∀ k, X k = H k + selReward d r b k - 5 * μ) {bias : Vertex d → ℝ}
    (hlane : ∀ k p (j : Fin 5), bias (.lane r k p j) = laneBias d μ X H r b s k p j)
    (hhead : ∀ k, bias (.head r k) = H k) (k : Fin (r.size d)) (p : Bool) (j : Fin 5) :
    bias (.lane r k p j) = weight d (σ.move (.lane r k p j)) - μ +
      bias (σ.move (.lane r k p j)).target := by
  have hj := j.isLt
  rw [hlane]
  have hadvance : (p = b (bitPos d r k) ∨ 5 ≤ (j : ℕ) + s) →
      σ.move (.lane r k p j) = .advance r k p j →
      laneBias d μ X H r b s k p j = weight d (σ.move (.lane r k p j)) - μ +
        bias (σ.move (.lane r k p j)).target := by
    intro h hmove
    rw [hmove]
    simp only [weight, Move.target, advanceTarget]
    by_cases hj4 : (j : ℕ) + 1 < 5
    · rw [ite_eq_left hj4, dite_eq_left hj4, hlane, laneBias_advance h]
      simp
    · rw [ite_eq_right hj4, dite_eq_right hj4, hhead]
      have hj' : (j : ℕ) = 4 := by omega
      rw [hj'] at h ⊢
      exact laneBias_four (hX k) h
  by_cases hp : p = b (bitPos d r k)
  · exact hadvance (Or.inl hp) (by simp [Shape.move, hσ, hp])
  · by_cases hs : 5 ≤ (j : ℕ) + s
    · exact hadvance (Or.inr hs) (by simp [Shape.move, hσ, hp, hs])
    · have hmove : σ.move (.lane r k p j) = .reset r k p j := by
        simp [Shape.move, hσ, hp, hs]
      rw [hmove]
      simp only [weight, Move.target, hhead]
      exact laneBias_reset hp hs

/-- **The head equations of a closed lap.**  If a shape is the closed lap of `b` with opposite
suffix length `s` on ring `r`, and a family agrees with `lapLane` and `lapHead` on that ring, it
satisfies the bias equations of the mean `lapMean d r b` at the heads of `r`. -/
theorem lap_head_bias_eq {σ : Shape d} {r : Side} {b : ℕ → Bool} {s : ℕ}
    (hσ : σ.ring r = .lap b s true) {bias : Vertex d → ℝ}
    (hlane : ∀ k p (j : Fin 5), bias (.lane r k p j) = lapLane d r b s k p j)
    (hhead : ∀ k, bias (.head r k) = lapHead d r b k) (k : Fin (r.size d)) :
    bias (.head r k) = weight d (σ.move (.head r k)) - lapMean d r b +
      bias (σ.move (.head r k)).target := by
  have hk := k.isLt
  have hmove : σ.move (.head r k) = .enter r k (b (bitPos d r (cyclicSucc k))) := by
    simp [Shape.move, hσ, RingShape.lap]
  rw [hmove, hhead]
  simp only [weight, Move.target, hlane, val_cyclicSucc, Fin.val_zero]
  split_ifs with hk1
  · rw [lapHead_of_lt (s := s)]
    ring
  · rw [lapHead_last (s := s) (by omega)]
    ring

/-- **The equations of a closed lap**: the bias equations of the mean `lapMean d r b` hold at
the lane vertices and heads of a closed lap for a family agreeing with `lapLane` and
`lapHead`. -/
theorem lap_bias_eq {σ : Shape d} {r : Side} {b : ℕ → Bool} {s : ℕ}
    (hσ : σ.ring r = .lap b s true) {bias : Vertex d → ℝ}
    (hlane : ∀ k p (j : Fin 5), bias (.lane r k p j) = lapLane d r b s k p j)
    (hhead : ∀ k, bias (.head r k) = lapHead d r b k) :
    (∀ k p j, bias (.lane r k p j) = weight d (σ.move (.lane r k p j)) - lapMean d r b +
      bias (σ.move (.lane r k p j)).target) ∧
    (∀ k, bias (.head r k) = weight d (σ.move (.head r k)) - lapMean d r b +
      bias (σ.move (.head r k)).target) :=
  ⟨lane_bias_eq (fun _ _ => by rw [hσ]; rfl) (fun _ => lapRoot_eq) hlane hhead,
    lap_head_bias_eq hσ hlane hhead⟩

/-! ### The mean–bias pair of a strategy with one closed lap -/

variable (d)

/-- The bias of a lane vertex of ring `B` that exits while ring `A` holds the closed lap of `b`
with opposite suffix length `s`: the weight of its exit, minus the mean, plus the bias of the
root of `A` it exits to. -/
def exitLaneBias (b : ℕ → Bool) (s k : ℕ) (p : Bool) (j : ℕ) : ℝ :=
  exitOffset d k + j - lapMean d .a b + lapLane d .a b s (bitPos d .b k) p 0

/-- The bias of a head of ring `B` that exits while ring `A` holds the closed lap of `b`. -/
def exitHeadBias (b : ℕ → Bool) (k : Fin (Side.b.size d)) : ℝ :=
  exitOffset d k + 24 - lapMean d .a b + lapHead d .a b (cyclicPred (bitOf k))

/-- The bias of the strategy `lapShape .a b s g`, normalized to `0` at the selected root of
`A_0`. -/
def lapBiasA (b : ℕ → Bool) (s : ℕ) (g : GateShape d) : Vertex d → ℝ
  | .lane .a k p j => lapLane d .a b s k p j
  | .head .a k => lapHead d .a b k
  | .lane .b k p j => exitLaneBias d b s k p j
  | .head .b k => exitHeadBias d b k
  | .laneGate i p j =>
    if g.lane i p then exitOffset d i + j + 8 - lapMean d .a b +
      exitLaneBias d b s (firstBlock i) (!p) 0
    else exitOffset d i + j - lapMean d .a b + exitLaneBias d b s (middleBlock i) p 0
  | .headGate i =>
    if g.head i then exitOffset d i + 32 - lapMean d .a b +
      exitHeadBias d b (cyclicPred (firstBlock i))
    else exitOffset d i + 24 - lapMean d .a b + exitHeadBias d b (cyclicPred (middleBlock i))

/-- The bias of the private gate of a lane vertex while ring `B` holds the closed lap of `b`
with opposite suffix length `s`. -/
def gateLaneBias (b : ℕ → Bool) (s : ℕ) (g : GateShape d) (i : Fin d) (p : Bool) (j : ℕ) : ℝ :=
  if g.lane i p then exitOffset d i + j + 8 - lapMean d .b b +
    lapLane d .b b s (firstBlock i) (!p) 0
  else exitOffset d i + j - lapMean d .b b + lapLane d .b b s (middleBlock i) p 0

/-- The bias of the private gate of a head while ring `B` holds the closed lap of `b`. -/
def gateHeadBias (b : ℕ → Bool) (g : GateShape d) (i : Fin d) : ℝ :=
  if g.head i then exitOffset d i + 32 - lapMean d .b b +
    lapHead d .b b (cyclicPred (firstBlock i))
  else exitOffset d i + 24 - lapMean d .b b + lapHead d .b b (cyclicPred (middleBlock i))

/-- The bias of the strategy `lapShape .b b s g`, normalized to `0` at the selected root of
`B_0`. -/
def lapBiasB (b : ℕ → Bool) (s : ℕ) (g : GateShape d) : Vertex d → ℝ
  | .lane .b k p j => lapLane d .b b s k p j
  | .head .b k => lapHead d .b b k
  | .laneGate i p j => gateLaneBias d b s g i p j
  | .headGate i => gateHeadBias d b g i
  | .lane .a k p j => -lapMean d .b b + gateLaneBias d b s g k p j
  | .head .a k => -lapMean d .b b + gateHeadBias d b g k

/-- The bias of the strategy `lapShape R b s g`, normalized to `0` at the selected root of block
`0` of `R`. -/
def lapBias : Side → (ℕ → Bool) → ℕ → GateShape d → Vertex d → ℝ
  | .a => lapBiasA d
  | .b => lapBiasB d

variable {d}

/-- **The mean–bias pair of a strategy with one closed lap**: the mean is `lapMean d R b` at
every vertex and the bias is `lapBias d R b s g`. -/
theorem isMeanBias_lapShape (R : Side) (b : ℕ → Bool) (s : ℕ) (g : GateShape d) :
    IsMeanBias (weight d) (lapShape R b s g).strategy (fun _ => lapMean d R b)
      (lapBias d R b s g) := by
  refine ⟨fun _ => rfl, fun vertex => ?_⟩
  rw [Shape.strategy_apply, Shape.next_strategy]
  cases R with
  | a =>
    have hσ : (lapShape .a b s g).ring .a = .lap b s true := by simp [lapShape]
    obtain ⟨hlane, hhead⟩ := lap_bias_eq (bias := lapBias d .a b s g) hσ
      (fun _ _ _ => rfl) (fun _ => rfl)
    cases vertex with
    | lane r k p j =>
      cases r with
      | a => exact hlane k p j
      | b =>
        simp [lapBias, lapBiasA, Shape.move, lapShape, RingShape.exits, weight, Move.target,
          exitLaneBias, bitOf]
    | head r k =>
      cases r with
      | a => exact hhead k
      | b =>
        simp [lapBias, lapBiasA, Shape.move, lapShape, RingShape.exits, weight, Move.target,
          exitHeadBias]
    | laneGate i p j =>
      cases hg : g.lane i p <;>
        simp [lapBias, lapBiasA, Shape.move, lapShape, weight, Move.target, hg]
    | headGate i =>
      cases hg : g.head i <;>
        simp [lapBias, lapBiasA, Shape.move, lapShape, weight, Move.target, hg]
  | b =>
    have hσ : (lapShape .b b s g).ring .b = .lap b s true := by simp [lapShape]
    obtain ⟨hlane, hhead⟩ := lap_bias_eq (bias := lapBias d .b b s g) hσ
      (fun _ _ _ => rfl) (fun _ => rfl)
    cases vertex with
    | lane r k p j =>
      cases r with
      | a =>
        simp [lapBias, lapBiasB, Shape.move, lapShape, RingShape.exits, weight, Move.target]
      | b => exact hlane k p j
    | head r k =>
      cases r with
      | a =>
        simp [lapBias, lapBiasB, Shape.move, lapShape, RingShape.exits, weight, Move.target]
      | b => exact hhead k
    | laneGate i p j =>
      cases hg : g.lane i p <;>
        simp [lapBias, lapBiasB, gateLaneBias, Shape.move, lapShape, weight, Move.target, hg]
    | headGate i =>
      cases hg : g.head i <;>
        simp [lapBias, lapBiasB, gateHeadBias, Shape.move, lapShape, weight, Move.target, hg]

/-! ### The encoded closed walk -/

variable (d) in
/-- The vertices of the encoded closed walk of the word `b` on ring `R`: the vertices of the
selected lanes and the heads of `R`. -/
def OnLap (R : Side) (b : ℕ → Bool) : Vertex d → Prop
  | .lane r k p _ => r = R ∧ p = b (bitPos d r k)
  | .head r _ => r = R
  | .laneGate .. => False
  | .headGate _ => False

variable (d) in
/-- A rank decreasing along the strategy `lapShape R b s g` off the encoded closed walk:
`5 - j` on the opposite lanes of `R`, and constants on the other ring and the private gates. -/
def lapRank (R : Side) (b : ℕ → Bool) : Vertex d → ℕ
  | .lane r k p j =>
    if r = R then (if p = b (bitPos d r k) then 0 else 5 - j) else if R = .a then 6 else 20
  | .head r _ => if r = R then 0 else if R = .a then 6 else 20
  | .laneGate .. => if R = .a then 7 else 6
  | .headGate _ => if R = .a then 7 else 6

variable (d) in
/-- The `c`-th vertex of the encoded closed walk of `b` on ring `R`, starting from the selected
root of block `0`: position `c mod 6` of the selected lane of block `⌊c / 6⌋`, or its head for
`c mod 6 = 5`. -/
def lapVertex (R : Side) (b : ℕ → Bool) (c : Fin (6 * R.size d)) : Vertex d :=
  if h : (c : ℕ) % 6 < 5 then
    .lane R ⟨c / 6, by have := c.isLt; omega⟩ (b (bitPos d R (c / 6))) ⟨c % 6, h⟩
  else .head R ⟨c / 6, by have := c.isLt; omega⟩

section ClosedWalk

variable {R : Side} {b : ℕ → Bool} {s : ℕ} {g : GateShape d}

/-- The `lapVertex` lie on the encoded closed walk. -/
theorem onLap_lapVertex (c : Fin (6 * R.size d)) : OnLap d R b (lapVertex d R b c) := by
  unfold lapVertex
  split_ifs <;> simp [OnLap]

/-- The strategy moves along the encoded closed walk. -/
theorem next_lapVertex (c : Fin (6 * R.size d)) :
    (lapShape R b s g).strategy.next (lapVertex d R b c) = lapVertex d R b (cyclicSucc c) := by
  have hc := c.isLt
  rw [Shape.next_strategy]
  unfold lapVertex
  by_cases h : (c : ℕ) % 6 < 5
  · rw [dite_eq_left h]
    have hmove : (lapShape R b s g).move
        (.lane R ⟨c / 6, by omega⟩ (b (bitPos d R (c / 6))) ⟨c % 6, h⟩) =
        .advance R ⟨c / 6, by omega⟩ (b (bitPos d R (c / 6))) ⟨c % 6, h⟩ := by
      simp [Shape.move, lapShape, RingShape.lap]
    have hsucc : (cyclicSucc c : ℕ) = c + 1 := by
      rw [val_cyclicSucc, ite_eq_left (by omega)]
    rw [hmove]
    simp only [Move.target, advanceTarget]
    by_cases h4 : (c : ℕ) % 6 + 1 < 5
    · rw [dite_eq_left h4, dite_eq_left (by rw [hsucc]; omega)]
      have e1 : ((c : ℕ) + 1) / 6 = c / 6 := by omega
      simp only [Vertex.lane.injEq, heq_eq_eq, true_and, Fin.mk.injEq, hsucc, e1]
      omega
    · rw [dite_eq_right h4, dite_eq_right (by rw [hsucc]; omega)]
      simp only [Vertex.head.injEq, heq_eq_eq, true_and, Fin.mk.injEq, hsucc]
      omega
  · rw [dite_eq_right h]
    have hmove : (lapShape R b s g).move (.head R ⟨c / 6, by omega⟩) =
        .enter R ⟨c / 6, by omega⟩ (b (bitPos d R (cyclicSucc (⟨c / 6, by omega⟩ :
          Fin (R.size d))))) := by
      simp [Shape.move, lapShape, RingShape.lap]
    have hk : (cyclicSucc (⟨c / 6, by omega⟩ : Fin (R.size d)) : ℕ) = (cyclicSucc c : ℕ) / 6 := by
      simp only [val_cyclicSucc]
      split_ifs <;> omega
    rw [hmove]
    simp only [Move.target]
    rw [dite_eq_left (by rw [val_cyclicSucc]; split_ifs <;> omega)]
    simp only [Vertex.lane.injEq, heq_eq_eq, true_and, hk]
    refine ⟨Fin.ext hk, Fin.ext ?_⟩
    simp only [Fin.val_zero]
    rw [val_cyclicSucc]
    split_ifs <;> omega

/-- Iterating the strategy moves along the encoded closed walk. -/
theorem iterate_next_lapVertex (c : Fin (6 * R.size d)) (m : ℕ) :
    (lapShape R b s g).strategy.next^[m] (lapVertex d R b c) =
      lapVertex d R b (cyclicSucc^[m] c) := by
  induction m generalizing c with
  | zero => rfl
  | succ m ih => rw [iterate_succ_apply, next_lapVertex, ih, iterate_succ_apply]

/-- Every vertex of the encoded closed walk is one of the `lapVertex`. -/
theorem exists_lapVertex_eq {vertex : Vertex d} (hvertex : OnLap d R b vertex) :
    ∃ c, lapVertex d R b c = vertex := by
  cases vertex with
  | lane r k p j =>
    obtain ⟨rfl, rfl⟩ := hvertex
    have hk := k.isLt
    have hj := j.isLt
    refine ⟨⟨6 * k + j, by omega⟩, ?_⟩
    have hdiv : (6 * (k : ℕ) + j) / 6 = k := by omega
    have hmod : (6 * (k : ℕ) + j) % 6 = j := by omega
    unfold lapVertex
    rw [dite_eq_left (by simp only; omega)]
    simp only [hdiv, hmod]
  | head r k =>
    subst hvertex
    have hk := k.isLt
    refine ⟨⟨6 * k + 5, by omega⟩, ?_⟩
    have hdiv : (6 * (k : ℕ) + 5) / 6 = k := by omega
    unfold lapVertex
    rw [dite_eq_right (by simp only; omega)]
    simp only [hdiv]
  | laneGate => exact hvertex.elim
  | headGate => exact hvertex.elim

/-- The encoded closed walk is closed under the strategy. -/
theorem onLap_next {vertex : Vertex d} (hvertex : OnLap d R b vertex) :
    OnLap d R b ((lapShape R b s g).strategy.next vertex) := by
  obtain ⟨c, rfl⟩ := exists_lapVertex_eq hvertex
  rw [next_lapVertex]
  exact onLap_lapVertex _

/-- Off the encoded closed walk the rank strictly decreases along the strategy. -/
theorem lapRank_next_lt {vertex : Vertex d} (hvertex : ¬OnLap d R b vertex) :
    lapRank d R b ((lapShape R b s g).strategy.next vertex) < lapRank d R b vertex := by
  rw [Shape.next_strategy]
  cases vertex with
  | lane r k p j =>
    have hj := j.isLt
    by_cases hr : r = R
    · subst hr
      have hp : p ≠ b (bitPos d r k) := fun hp => hvertex ⟨rfl, hp⟩
      by_cases hs : 5 ≤ (j : ℕ) + s
      · have hmove : (lapShape r b s g).move (.lane r k p j) = .advance r k p j := by
          simp [Shape.move, lapShape, RingShape.lap, hp, hs]
        rw [hmove]
        simp only [Move.target, advanceTarget]
        split_ifs with hj4
        · simp only [lapRank, ite_true, hp, ite_false]
          omega
        · simp only [lapRank, ite_true, hp, ite_false]
          omega
      · have hmove : (lapShape r b s g).move (.lane r k p j) = .reset r k p j := by
          simp [Shape.move, lapShape, RingShape.lap, hp, hs]
        rw [hmove]
        simp only [Move.target, lapRank, ite_true, hp, ite_false]
        omega
    · cases R <;> cases r
      · exact absurd rfl hr
      · simp only [Shape.move, lapShape, RingShape.exits, Move.target, lapRank]
        simp only [reduceCtorEq, ite_false, ite_true]
        split_ifs <;> omega
      · simp [Shape.move, lapShape, RingShape.exits, Move.target, lapRank]
      · exact absurd rfl hr
  | head r k =>
    by_cases hr : r = R
    · exact absurd hr hvertex
    · cases R <;> cases r
      · exact absurd rfl hr
      · simp [Shape.move, lapShape, RingShape.exits, Move.target, lapRank]
      · simp [Shape.move, lapShape, RingShape.exits, Move.target, lapRank]
      · exact absurd rfl hr
  | laneGate i p j =>
    cases R <;> cases hg : g.lane i p <;>
      simp only [Shape.move, lapShape, hg, Move.target, lapRank, reduceCtorEq, ite_false,
        ite_true, Bool.not_eq_eq_eq_not] <;> (try split_ifs) <;> omega
  | headGate i =>
    cases R <;> cases hg : g.head i <;>
      simp [Shape.move, lapShape, hg, Move.target, lapRank]

/-- Every closed walk of the strategy lies on the encoded closed walk. -/
theorem onLap_of_mem_periodicPts {vertex : Vertex d}
    (hvertex : vertex ∈ periodicPts (lapShape R b s g).strategy.next) : OnLap d R b vertex :=
  mem_of_mem_periodicPts_of_rank (fun _ => onLap_next) (lapRank d R b)
    (fun _ => lapRank_next_lt) hvertex

/-- Any two vertices of the encoded closed walk lie on one closed walk of the strategy. -/
theorem exists_iterate_next_eq {vertex vertex' : Vertex d} (hvertex : OnLap d R b vertex)
    (hvertex' : OnLap d R b vertex') :
    ∃ m, (lapShape R b s g).strategy.next^[m] vertex = vertex' := by
  obtain ⟨c, rfl⟩ := exists_lapVertex_eq hvertex
  obtain ⟨c', rfl⟩ := exists_lapVertex_eq hvertex'
  obtain ⟨m, hm⟩ := exists_iterate_cyclicSucc_eq c c'
  exact ⟨m, by rw [iterate_next_lapVertex, hm]⟩

/-- **The only closed walk is the encoded one**: the periodic points of the strategy are the
vertices of the selected lanes and the heads of `R`. -/
theorem mem_periodicPts_lapShape_iff {vertex : Vertex d} :
    vertex ∈ periodicPts (lapShape R b s g).strategy.next ↔ OnLap d R b vertex := by
  refine ⟨onLap_of_mem_periodicPts, fun hvertex => ?_⟩
  obtain ⟨c, rfl⟩ := exists_lapVertex_eq hvertex
  refine ⟨6 * R.size d, c.pos, ?_⟩
  change (lapShape R b s g).strategy.next^[6 * R.size d] (lapVertex d R b c) = lapVertex d R b c
  rw [iterate_next_lapVertex, iterate_cyclicSucc_self]

/-- The closed walks of a strategy with one closed lap have distinct means. -/
theorem hasDistinctCycleMeans_lapShape :
    HasDistinctCycleMeans (weight d) (lapShape R b s g).strategy :=
  hasDistinctCycleMeans_of_forall_exists_iterate fun _ hvertex _ hvertex' =>
    exists_iterate_next_eq (onLap_of_mem_periodicPts hvertex) (onLap_of_mem_periodicPts hvertex')

/-- The cycle mean of a strategy with one closed lap is `lapMean d R b` at every vertex. -/
theorem cycleMean_lapShape (vertex : Vertex d) :
    (lapShape R b s g).strategy.cycleMean (weight d) vertex = lapMean d R b :=
  ((isMeanBias_lapShape R b s g).mean_eq_cycleMean vertex).symm

end ClosedWalk

/-! ### The means of the encoded closed walks -/

variable (d) in
/-- The value `∑_(i<d) b_i 2^(i-d)` of a word. -/
def wordValue (b : ℕ → Bool) : ℝ :=
  ∑ i ∈ range d, if b i then bitWeight d i else 0

/-- On ring `A` the mean of the closed lap of `b` is `W / (6d)` for the word value `W`. -/
theorem lapMean_a (b : ℕ → Bool) : lapMean d .a b = wordValue d b / (6 * d) :=
  rfl

/-- On ring `B` the mean of the closed lap of `b` is `(W + 2^-(d+1)) / (6d)` for the word value
`W`: the three blocks carrying bit `i` contribute `3 b_i f_i + ε`. -/
theorem lapMean_b (hd : d ≠ 0) (b : ℕ → Bool) :
    lapMean d .b b = (wordValue d b + 1 / 2 ^ (d + 1)) / (6 * d) := by
  have hsum : ∑ k ∈ range (3 * d), selReward d .b b k =
      3 * wordValue d b + d * perturbation d := by
    rw [show 3 * d = d + d + d by ring, sum_range_add, sum_range_add]
    have h1 : ∑ k ∈ range d, selReward d .b b k = 0 :=
      sum_eq_zero fun k hk => by
        have := mem_range.1 hk
        simp [selReward, lastReward, this]
    have h2 : ∀ k ∈ range d, selReward d .b b (d + k) + selReward d .b b (d + d + k) =
        3 * (if b k then bitWeight d k else 0) + perturbation d := by
      intro k hk
      have hk := mem_range.1 hk
      have e1 : ¬d + k < d := by omega
      have e2 : d + k < 2 * d := by omega
      have e3 : ¬d + d + k < d := by omega
      have e4 : ¬d + d + k < 2 * d := by omega
      have e5 : d + d + k - 2 * d = k := by omega
      simp only [selReward, lastReward, bitPos, e1, e2, e3, e4, e5, ite_true, ite_false,
        add_tsub_cancel_left]
      cases b k <;> simp
    rw [h1, zero_add, ← sum_add_distrib, sum_congr rfl h2, sum_add_distrib, ← mul_sum,
      sum_const, card_range, nsmul_eq_mul, wordValue]
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  rw [lapMean, Side.size_b, hsum, perturbation]
  push_cast
  field_simp

/-- The bits of `l < 2^d`, weighted by `2^i`, sum to `l`. -/
theorem sum_testBit_mul_two_pow {l : ℕ} (hl : l < 2 ^ d) :
    ∑ i ∈ range d, (if l.testBit i then (2 : ℝ) ^ i else 0) = l := by
  induction d generalizing l with
  | zero =>
    have : l = 0 := by simpa using hl
    simp [this]
  | succ d ih =>
    rw [sum_range_succ']
    have hhalf : l / 2 < 2 ^ d := by rw [pow_succ] at hl; omega
    have hshift : ∀ i ∈ range d, (if l.testBit (i + 1) then (2 : ℝ) ^ (i + 1) else 0) =
        2 * (if (l / 2).testBit i then (2 : ℝ) ^ i else 0) := by
      intro i _
      rw [Nat.testBit_succ]
      split_ifs <;> ring
    rw [sum_congr rfl hshift, ← mul_sum, ih hhalf, Nat.testBit_zero]
    have key : (l : ℝ) = 2 * ((l / 2 : ℕ) : ℝ) + ((l % 2 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod l 2).symm
    rcases Nat.mod_two_eq_zero_or_one l with h | h <;> simp [h, key]

/-- The word value of the bits of `l < 2^d` is `l / 2^d`. -/
theorem wordValue_testBit {l : ℕ} (hl : l < 2 ^ d) : wordValue d l.testBit = l / 2 ^ d := by
  rw [wordValue, ← sum_testBit_mul_two_pow hl, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp [bitWeight, div_eq_mul_inv]

/-! ### The strategies of the run after `3n` steps -/

variable (d) in
/-- The mean of the strategy after `3n` steps. -/
def baseMean (n : ℕ) : ℝ :=
  lapMean d (activeSide n) (word n)

variable (d) in
/-- The bias of the strategy after `3n` steps. -/
def baseBias (n : ℕ) : Vertex d → ℝ :=
  lapBias d (activeSide n) (word n) (baseSuffix n) (baseGate d n)

/-- After `3n` steps the run is at a strategy with one closed lap. -/
theorem runStrategy_three_mul {n : ℕ} (hn : n ≤ passages d) :
    runStrategy d (3 * n) =
      (lapShape (activeSide n) (word n) (baseSuffix n) (baseGate d n)).strategy := by
  rw [runStrategy, runShape_three_mul hn, baseShape]

/-- **The mean–bias pair after `3n` steps.** -/
theorem isMeanBias_runStrategy {n : ℕ} (hn : n ≤ passages d) :
    IsMeanBias (weight d) (runStrategy d (3 * n)) (fun _ => baseMean d n) (baseBias d n) := by
  rw [runStrategy_three_mul hn]
  exact isMeanBias_lapShape _ _ _ _

/-- **After `3n` steps the only closed walk is the encoded one `C_n`**: the selected lanes and
the heads of the active ring. -/
theorem mem_periodicPts_runStrategy_iff {n : ℕ} (hn : n ≤ passages d) {vertex : Vertex d} :
    vertex ∈ periodicPts (runStrategy d (3 * n)).next ↔
      OnLap d (activeSide n) (word n) vertex := by
  rw [runStrategy_three_mul hn]
  exact mem_periodicPts_lapShape_iff

/-- After `3n` steps the closed walks have distinct means. -/
theorem hasDistinctCycleMeans_runStrategy {n : ℕ} (hn : n ≤ passages d) :
    HasDistinctCycleMeans (weight d) (runStrategy d (3 * n)) := by
  rw [runStrategy_three_mul hn]
  exact hasDistinctCycleMeans_lapShape

/-- **The mean of `C_n` is `n / (6d 2^(d+1))`**: `l 2^-d / (6d)` on ring `A` for `n = 2l`, and
`(l + 1/2) 2^-d / (6d)` on ring `B` for `n = 2l + 1`. -/
theorem baseMean_eq (hd : d ≠ 0) {n : ℕ} (hn : n ≤ passages d) :
    baseMean d n = n / (6 * d * 2 ^ (d + 1)) := by
  have hpow : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow
  have hn' : n / 2 < 2 ^ d := by
    simp only [passages, pow_succ] at hn hpow
    omega
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  rcases Nat.even_or_odd' n with ⟨l, rfl | rfl⟩
  · have hl : 2 * l / 2 = l := by omega
    rw [baseMean, activeSide, ite_eq_left (by omega), lapMean_a, word, hl,
      wordValue_testBit (by omega)]
    push_cast
    field_simp
    ring
  · have hl : (2 * l + 1) / 2 = l := by omega
    rw [baseMean, activeSide, ite_eq_right (by omega), lapMean_b hd, word, hl,
      wordValue_testBit (by omega)]
    push_cast
    field_simp
    ring

/-- The means of the encoded closed walks stay below `1 / (6d)`. -/
theorem baseMean_lt (hd : d ≠ 0) {n : ℕ} (hn : n ≤ passages d) : baseMean d n < 1 / (6 * d) := by
  have hpow : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow
  have hn' : (n : ℝ) < 2 ^ (d + 1) := by
    exact_mod_cast (show n < 2 ^ (d + 1) by simp only [passages] at hn; omega)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  rw [baseMean_eq hd hn, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- After `3n` steps the cycle mean at every vertex is `n / (6d 2^(d+1))`. -/
theorem cycleMean_runStrategy (hd : d ≠ 0) {n : ℕ} (hn : n ≤ passages d) (vertex : Vertex d) :
    (runStrategy d (3 * n)).cycleMean (weight d) vertex = n / (6 * d * 2 ^ (d + 1)) := by
  exact ((isMeanBias_runStrategy hn).mean_eq_cycleMean vertex).symm.trans (baseMean_eq hd hn)

end Maths.HowardGated
