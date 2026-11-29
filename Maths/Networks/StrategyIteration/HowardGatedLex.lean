/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.StrategyIteration.HowardGatedClose
public import Maths.Networks.StrategyIteration.HowardLexicographic

/-!
# The gated two-ring instance under the lexicographic rule: the passages

This file follows the lexicographic rule (`Maths.HowardIteration.IsLexStep`) on the gated
two-ring instance (`Maths.HowardGated.graph`) through the passages of its binary counter: for
`n < 2^(d+1) - 1` the three steps from the strategy after `3n` steps to the strategy after
`3n + 3` steps are lexicographic steps and forced, and at every vertex the move of the next
strategy is the strict lexicographic maximizer or the current move kept at the largest key
(`Maths.HowardIteration.IsLexChoice`).

**The strategies.**  After `3n` steps (`Maths.HowardGated.lexBaseShape`) the strategy holds the
closed lap of `word n` on the active ring with opposite suffix length `3`, or `0` for `n = 0`
(`Maths.HowardGated.lexSuffix`), every other lane vertex and head exits, and the private gates
follow `Maths.HowardGated.lexGate`.  After `3n + 1` and `3n + 2` steps
(`Maths.HowardGated.lexPassageShape`) the other ring holds the lap of the next word, open with
opposite suffix length one and then closed with suffix length two, while the opposite suffixes of
the active ring grow to `4` and `5`, a complete lane, or to `1` and `2` for `n = 0`.  The private
gates follow those of the strategies of the two-case rule, except after a change of rings into
`A`, where they follow `Maths.HowardGated.GateShape.ofCompleteLap`.

**The first two steps.**  These strategies have one closed walk, so the mean is constant and the
lexicographic step is the bias step (`Maths.HowardIteration.isLexStep_const_iff`).  The bias
steps of the two-case rule use the opposite lanes of the active ring only through their roots,
which reset while the opposite suffix length is below `5`, so they apply with suffix lengths `3`
and `4` (`Maths.HowardGated.biasChoice_open_toB_of_lt_five`,
`Maths.HowardGated.biasChoice_open_toA_of_lt_five`,
`Maths.HowardGated.biasChoice_close_toB_of_lt_five`, `Maths.HowardGated.biasChoice_growA`).

**The change of rings.**  After `3n + 2` steps the closed walks are `C_n` and `C_(n+1)`, of
means `μ_n < μ_(n+1)`.  Every lane vertex and head of the old ring has exactly one move to a
target of the larger mean, its exit, and takes it whatever its appraisals.  In the new ring every
exit leads to the smaller mean, so the vertices compare their internal moves by appraisal, as in
a bias step: the opposite suffixes grow from two to three and the heads keep their lanes
(`Maths.HowardGated.isLexChoice_of_biasChoice_update`).  If the new ring is `B`, the private
gates, which move into `B`, compare by the biases of the closed walk `C_(n+1)` and keep the gates
of the word.  If the new ring is `A`, the private gates compare by the biases of the old closed
walk of `B`, whose opposite lanes are now complete: the two roots of a block of the first group
of `B` then have equal biases and those of the middle group differ by `16`, so the first move of
the gate of `(p, j)` of `A_i` minus the second is `u + 16 z_i - 8` for `p = b_i`, `u + 16 z_i + 8`
for `p ≠ b_i = 0` and `u + 16 z_i - 24` for `p ≠ b_i = 1`, where `u = 6dμ ∈ [0, 8)` and `z_i` is
the number of zero bits of `b` below `i` (`Maths.HowardGated.gateLane_sign_complete`).  None of
these vanishes, and the gates switch to `Maths.HowardGated.GateShape.ofCompleteLap`.

## Main definitions

* `Maths.HowardGated.GateShape.ofCompleteLap`: the private gates chosen against a closed lap of
  ring `B` with complete opposite lanes.
* `Maths.HowardGated.lexSuffix`, `Maths.HowardGated.lexGate`, `Maths.HowardGated.lexBaseShape`,
  `Maths.HowardGated.lexPassageShape`: the strategies of the passages.
* `Maths.HowardGated.lexBaseBias`, `Maths.HowardGated.lexPassBias`,
  `Maths.HowardGated.lexPassBias'`: their biases.

## Main results

* `Maths.HowardGated.isLexChoice_of_biasChoice`,
  `Maths.HowardGated.isLexChoice_of_biasChoice_update`,
  `Maths.HowardGated.isLexChoiceTie_of_biasChoiceTie`,
  `Maths.HowardGated.isStrictLexMax_of_mean_lt`,
  `Maths.HowardGated.isLexStep_and_forced_of_forall_isLexChoice`: lexicographic choices between
  shapes.
* `Maths.HowardGated.gateLane_sign_complete`: the private gates against complete lanes.
* `Maths.HowardGated.isMeanBias_lexBaseShape`, `Maths.HowardGated.isMeanBias_lexPassageShape_one`,
  `Maths.HowardGated.isMeanBias_lexPassageShape_two` and the corresponding
  `Maths.HowardGated.hasDistinctCycleMeans_lexBaseShape`,
  `Maths.HowardGated.hasDistinctCycleMeans_lexPassageShape_one`,
  `Maths.HowardGated.hasDistinctCycleMeans_lexPassageShape_two`: mean–bias pairs and closed walks
  of distinct means.
* `Maths.HowardGated.isLexChoice_lexBaseShape`, `Maths.HowardGated.isLexStep_lexBaseShape`:
  **the first step of every passage is a forced lexicographic step**.
* `Maths.HowardGated.isLexChoice_lexPassageShape_one`,
  `Maths.HowardGated.isLexStep_lexPassageShape_one`: **the second step**.
* `Maths.HowardGated.isLexChoice_toB`, `Maths.HowardGated.isLexChoice_toA`,
  `Maths.HowardGated.isLexChoice_lexPassageShape_two`,
  `Maths.HowardGated.isLexStep_lexPassageShape_two`: **the change of rings**.
* `Maths.HowardGated.isLexChoiceTie_lexBaseShape`,
  `Maths.HowardGated.isLexChoiceTie_lexPassageShape_one`,
  `Maths.HowardGated.isLexChoiceTie_lexPassageShape_two`: the three steps with their ties: reset
  ties and gate ties at the mean `0`, and entry ties.

## Tags

Howard's algorithm, policy iteration, lexicographic rule, forced run, binary counter
-/

@[expose] public section

noncomputable section

namespace Maths.HowardGated

open Finset Function EdgeGraph EdgeGraph.PositionalStrategy HowardIteration

variable {d : ℕ}

/-! ### Lexicographic choices between shapes -/

section LexChoice

variable {σ σ' : Shape d} {mean bias : Vertex d → ℝ} {μ : ℝ} {v : Vertex d}

/-- A bias step condition at a vertex, for a constant mean, is a lexicographic choice. -/
theorem isLexChoice_of_biasChoice (h : BiasChoice μ bias σ σ' v) :
    IsLexChoice (weight d) (fun _ => μ) bias σ.strategy σ'.strategy v := by
  rcases h with hbest | ⟨heq, hle⟩
  · exact Or.inl (isStrictLexMax_const_iff.2 hbest)
  · exact Or.inr (isKeptLexMax_const_iff.2 ⟨Subtype.ext heq, hle⟩)

/-- **The moves of largest target mean.**  At a vertex all of whose moves go to targets of mean at
most `μ`, where the move of `σ'` goes to a target of mean `μ`, the bias step condition for the
constant mean `μ` is a lexicographic choice. -/
theorem isLexChoice_of_biasChoice_top
    (hle : ∀ e, (graph d).source e = v → mean e.target ≤ μ)
    (hnext : mean (σ'.move v).target = μ) (h : BiasChoice μ bias σ σ' v) :
    IsLexChoice (weight d) mean bias σ.strategy σ'.strategy v :=
  isLexChoice_of_top hle hnext (fun _ _ _ => rfl) (isLexChoice_of_biasChoice h)

/-- **The moves of largest target mean, with a changed bias elsewhere.**  As
`Maths.HowardGated.isLexChoice_of_biasChoice_top`, where the bias step condition may use a bias
changed at a vertex `x` of mean below `μ`: the moves to targets of mean `μ` do not see it. -/
theorem isLexChoice_of_biasChoice_update {x : Vertex d} {L : ℝ} (hx : mean x < μ)
    (hle : ∀ e, (graph d).source e = v → mean e.target ≤ μ)
    (hnext : mean (σ'.move v).target = μ) (h : BiasChoice μ (update bias x L) σ σ' v) :
    IsLexChoice (weight d) mean bias σ.strategy σ'.strategy v :=
  isLexChoice_of_top hle hnext (fun e _ he => update_of_ne (fun hex => by
    change e.target = x at hex
    change mean e.target = μ at he
    rw [hex] at he
    exact absurd he hx.ne) _ _) (isLexChoice_of_biasChoice h)

/-- A bias step condition with ties in `T`, for a constant mean, is a lexicographic choice with
ties in `T`. -/
theorem isLexChoiceTie_of_biasChoiceTie {T : Move d → Prop} (h : BiasChoiceTie T μ bias σ σ' v) :
    IsLexChoiceTie (weight d) T (fun _ => μ) bias σ.strategy σ'.strategy v := by
  rcases h with hbest | ⟨heq, hle⟩
  · exact Or.inl (isStrictLexMax_const_iff.2 hbest)
  · refine Or.inr ⟨Subtype.ext heq, fun e he hne => ?_⟩
    rcases hle e he hne with h | ⟨h, hT⟩
    · exact Or.inl (lexKey_const_lt_iff.2 h)
    · exact Or.inr ⟨lexKey_const_eq_iff.2 h, hT⟩

/-- **The moves of largest target mean, with ties**: as
`Maths.HowardGated.isLexChoice_of_biasChoice_top`, for the conditions with ties. -/
theorem isLexChoiceTie_of_biasChoiceTie_top {T : Move d → Prop}
    (hle : ∀ e, (graph d).source e = v → mean e.target ≤ μ)
    (hnext : mean (σ'.move v).target = μ) (h : BiasChoiceTie T μ bias σ σ' v) :
    IsLexChoiceTie (weight d) T mean bias σ.strategy σ'.strategy v :=
  isLexChoiceTie_of_top hle hnext (fun _ _ _ => rfl) (isLexChoiceTie_of_biasChoiceTie h)

/-- **The moves of largest target mean, with ties and a changed bias elsewhere**: as
`Maths.HowardGated.isLexChoice_of_biasChoice_update`, for the conditions with ties. -/
theorem isLexChoiceTie_of_biasChoiceTie_update {T : Move d → Prop} {x : Vertex d} {L : ℝ}
    (hx : mean x < μ) (hle : ∀ e, (graph d).source e = v → mean e.target ≤ μ)
    (hnext : mean (σ'.move v).target = μ) (h : BiasChoiceTie T μ (update bias x L) σ σ' v) :
    IsLexChoiceTie (weight d) T mean bias σ.strategy σ'.strategy v :=
  isLexChoiceTie_of_top hle hnext (fun e _ he => update_of_ne (fun hex => by
    change e.target = x at hex
    change mean e.target = μ at he
    rw [hex] at he
    exact absurd he hx.ne) _ _) (isLexChoiceTie_of_biasChoiceTie h)

/-- The move of `σ'` is the strict lexicographic maximizer when its target has a strictly larger
mean than the target of every other move. -/
theorem isStrictLexMax_of_mean_lt
    (h : ∀ e, (graph d).source e = v → e ≠ σ'.move v → mean e.target < mean (σ'.move v).target) :
    IsStrictLexMax (weight d) mean bias σ'.strategy v :=
  fun e he hne => lexKey_lt_lexKey_iff.2 (Or.inl (h e he hne))

/-- Changing the bias at the target of a move to a suitable value puts its appraisal below any
given bound. -/
theorem constAppraisal_update_lt (R : ℝ) (e : Move d) :
    constAppraisal d μ (update bias e.target (R - weight d e + μ - 1)) e < R := by
  rw [constAppraisal_eq, update_self]
  linarith

/-- **A forced lexicographic step between shapes.**  If the move of `σ'` is a lexicographic
choice at every vertex and the shapes differ at some vertex, the strategy of `σ'` is a
lexicographic step from that of `σ`, and every lexicographic step from it leads to the strategy
of `σ'`. -/
theorem isLexStep_and_forced_of_forall_isLexChoice
    (h : IsMeanBias (weight d) σ.strategy mean bias)
    (hv : ∀ v, IsLexChoice (weight d) mean bias σ.strategy σ'.strategy v)
    (hne : ∃ v, σ'.move v ≠ σ.move v) :
    IsLexStep (weight d) σ.strategy mean bias σ'.strategy ∧
      ∀ choice', IsLexStep (weight d) σ.strategy mean bias choice' → choice' = σ'.strategy := by
  refine isLexStep_and_forced_of_forall h hv ?_
  obtain ⟨v, hv⟩ := hne
  intro heq
  exact hv (congrArg (fun choice => (choice v).1) heq)

end LexChoice

/-! ### The private gates against complete lanes -/

/-- The private gates chosen against the closed lap of the word `b` on ring `B` with complete
opposite lanes: the gate of the lane vertex `(p, j)` of `A_i` takes its second move exactly when
`p = b_i` and no bit of `b` below `i` is zero, or `p ≠ b_i = 1` and at most one bit below `i` is
zero; the gate of the head of `A_i` exactly when no bit below `i` is zero. -/
def GateShape.ofCompleteLap (b : ℕ → Bool) : GateShape d where
  lane i p := decide (p = b i ∧ zerosBelow b i = 0 ∨ p ≠ b i ∧ b i = true ∧ zerosBelow b i ≤ 1)
  head i := decide (zerosBelow b i = 0)

/-- The head gates against complete lanes are those of the word. -/
theorem GateShape.ofCompleteLap_head (b : ℕ → Bool) :
    (GateShape.ofCompleteLap b : GateShape d).head = (GateShape.ofWord b : GateShape d).head :=
  rfl

/-- **The lane gates against complete lanes pick their better move strictly.**  For lane biases
of ring `B` following `laneBias` with complete opposite lanes, and `X_(d+i) - X_i = u + 16 z_i`
with `0 ≤ u < 8`, the first move of the private gate of `(p, j)` of `A_i` leads to the bias
`laneBias … (d + i) p 0` and the second, `8` dearer, to `laneBias … i (!p) 0`, which is `X_i`
since the two lanes of `B_i` have equal last weights: the second is strictly better exactly when
the gate of `GateShape.ofCompleteLap b` takes it. -/
theorem gateLane_sign_complete {b : ℕ → Bool} {μ u : ℝ} {X H : ℕ → ℝ} (i : Fin d) (p : Bool)
    (hX : ∀ k, X k = H k + selReward d .b b k - 5 * μ)
    (hdiff : X (d + i) - X i = u + 16 * zerosBelow b i) (hu : 0 ≤ u) (hu8 : u < 8) :
    ((GateShape.ofCompleteLap b : GateShape d).lane i p = true →
      laneBias d μ X H .b b 5 (d + i) p 0 < 8 + laneBias d μ X H .b b 5 i (!p) 0) ∧
    ((GateShape.ofCompleteLap b : GateShape d).lane i p = false →
      8 + laneBias d μ X H .b b 5 i (!p) 0 < laneBias d μ X H .b b 5 (d + i) p 0) := by
  have hi := i.isLt
  have hX1 := hX (d + i)
  have hX2 := hX i
  rw [selReward_b_middle hi] at hX1
  rw [selReward_b_of_lt hi] at hX2
  have hfirst : laneBias d μ X H .b b 5 i (!p) 0 = X i := by
    have hlr : lastReward d .b i (!p) = 0 := by simp [lastReward, hi]
    unfold laneBias
    rw [bitPos_b_of_lt hi, hlr]
    split_ifs with h1 h2
    · simp
    · push_cast
      linarith
    · omega
  have hlt1 : ¬d + (i : ℕ) < d := by omega
  have hlt2 : d + (i : ℕ) < 2 * d := by omega
  have htrue : lastReward d .b (d + i) true = 0 := by simp [lastReward, hlt1, hlt2]
  have hfalse : lastReward d .b (d + i) false = -16 := by simp [lastReward, hlt1, hlt2]
  rw [hfirst]
  have hz0 : (0 : ℝ) ≤ zerosBelow b i := Nat.cast_nonneg _
  simp only [GateShape.ofCompleteLap, decide_eq_true_eq, decide_eq_false_iff_not]
  by_cases hp : p = b i
  · have hsel : laneBias d μ X H .b b 5 (d + i) p 0 = X (d + i) := by
      unfold laneBias
      rw [bitPos_b_middle hi, ite_eq_left hp]
      simp
    rw [hsel]
    by_cases hz : zerosBelow b i = 0
    · rw [hz] at hdiff
      push_cast at hdiff
      exact ⟨fun _ => by linarith, fun h => absurd (Or.inl ⟨hp, hz⟩) h⟩
    · have : (1 : ℝ) ≤ zerosBelow b i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hz
      refine ⟨fun h => ?_, fun _ => by linarith⟩
      rcases h with ⟨-, h⟩ | ⟨h, -⟩
      · exact absurd h hz
      · exact absurd hp h
  · have hopp : laneBias d μ X H .b b 5 (d + i) p 0 =
        H (d + i) + lastReward d .b (d + i) p - 5 * μ := by
      unfold laneBias
      rw [bitPos_b_middle hi, ite_eq_right hp, ite_eq_left (by norm_num)]
      push_cast
      ring
    rw [hopp]
    cases hb : b i <;> cases p
    · exact absurd hb.symm hp
    · rw [hb] at hX1
      simp only [Bool.false_eq_true, ite_false] at hX1
      rw [htrue]
      refine ⟨fun h => ?_, fun _ => by linarith⟩
      rcases h with ⟨h, -⟩ | ⟨-, h, -⟩
      · exact absurd h (by simp)
      · exact absurd h (by simp)
    · rw [hb] at hX1
      simp only [ite_true, add_zero] at hX1
      rw [hfalse]
      by_cases hz : zerosBelow b i ≤ 1
      · have : (zerosBelow b i : ℝ) ≤ 1 := by exact_mod_cast hz
        exact ⟨fun _ => by linarith, fun h => absurd (Or.inr ⟨by simp, rfl, hz⟩) h⟩
      · have : (2 : ℝ) ≤ zerosBelow b i := by exact_mod_cast (show 2 ≤ zerosBelow b i by omega)
        refine ⟨fun h => ?_, fun _ => by linarith⟩
        rcases h with ⟨h, -⟩ | ⟨-, -, h⟩
        · exact absurd h (by simp)
        · exact absurd h hz
    · exact absurd hb.symm hp

/-! ### The strategies of the passages -/

/-- The opposite suffix length of the active ring after `3n` steps: `0` at the start and `3`
afterwards. -/
def lexSuffix (n : ℕ) : ℕ :=
  if n = 0 then 0 else 3

variable (d) in
/-- The private gates after `3n` steps: the first moves at the start; the gates of `word n` for
odd `n`; and, for even `n ≥ 2`, the gates against the closed lap of `word (n - 1)` on ring `B`
with complete opposite lanes. -/
def lexGate (n : ℕ) : GateShape d :=
  if n % 2 = 1 then .ofWord (word n) else if n = 0 then .first
  else .ofCompleteLap (word (n - 1))

variable (d) in
/-- The shape after `3n` steps: the closed lap of `word n` on `activeSide n` with opposite suffix
length `lexSuffix n`, the other ring exiting, and the private gates `lexGate d n`. -/
def lexBaseShape (n : ℕ) : Shape d :=
  lapShape (activeSide n) (word n) (lexSuffix n) (lexGate d n)

variable (d) in
/-- The shape after `3n + φ` steps for `φ = 1, 2`: on the active ring the closed lap of `word n`
with opposite suffix length `lexSuffix n + φ`; on the other ring the lap of `word (n + 1)` with
opposite suffix length `φ`, open for `φ = 1` and closed for `φ = 2`.  While ring `B` is built the
private gates are `GateShape.opening` and then those of `word n`; while ring `A` is built they are
those of `word n`. -/
def lexPassageShape (n φ : ℕ) : Shape d where
  ring r :=
    if r = activeSide n then .lap (word n) (lexSuffix n + φ) true
    else .lap (word (n + 1)) φ (decide (φ = 2))
  gate := if n % 2 = 0 ∧ φ = 1 then .opening else .ofWord (word n)

/-- After `3n` steps, `n` even, ring `A` holds the closed lap. -/
theorem lexBaseShape_of_even {n : ℕ} (he : n % 2 = 0) :
    lexBaseShape d n = lapShape .a (word n) (lexSuffix n) (lexGate d n) := by
  rw [lexBaseShape, activeSide, ite_eq_left he]

/-- After `3n` steps, `n` odd, ring `B` holds the closed lap with opposite suffix length `3` and
the private gates of `word n`. -/
theorem lexBaseShape_of_odd {n : ℕ} (ho : n % 2 = 1) :
    lexBaseShape d n = lapShape .b (word n) 3 (.ofWord (word n)) := by
  rw [lexBaseShape, activeSide, ite_eq_right (by omega), lexSuffix, ite_eq_right (by omega),
    lexGate, ite_eq_left ho]

/-- After `3n + 1` steps, `n` even: ring `B` holds the open lap of `word n`. -/
theorem lexPassageShape_one_of_even {n : ℕ} (he : n % 2 = 0) :
    lexPassageShape d n 1 =
      pairShape (word n) (lexSuffix n + 1) true (word n) 1 false .opening := by
  refine Shape.ext (funext fun r => ?_) ?_
  · cases r <;> simp [lexPassageShape, pairShape, activeSide, he, word_succ_of_even he]
  · simp [lexPassageShape, pairShape, he]

/-- After `3n + 2` steps, `n` even: ring `B` holds the closed lap of `word n`. -/
theorem lexPassageShape_two_of_even {n : ℕ} (he : n % 2 = 0) :
    lexPassageShape d n 2 =
      pairShape (word n) (lexSuffix n + 2) true (word n) 2 true (.ofWord (word n)) := by
  refine Shape.ext (funext fun r => ?_) ?_
  · cases r <;> simp [lexPassageShape, pairShape, activeSide, he, word_succ_of_even he]
  · simp [lexPassageShape, pairShape]

/-- After `3n + 1` steps, `n` odd: ring `A` holds the open lap of `word (n + 1)`. -/
theorem lexPassageShape_one_of_odd {n : ℕ} (ho : n % 2 = 1) :
    lexPassageShape d n 1 =
      pairShape (word (n + 1)) 1 false (word n) 4 true (.ofWord (word n)) := by
  have hs : lexSuffix n = 3 := ite_eq_right (by omega)
  refine Shape.ext (funext fun r => ?_) ?_
  · cases r <;> simp [lexPassageShape, pairShape, activeSide, hs, show n % 2 ≠ 0 by omega]
  · simp [lexPassageShape, pairShape, show n % 2 ≠ 0 by omega]

/-- After `3n + 2` steps, `n` odd: ring `A` holds the closed lap of `word (n + 1)`, and the
opposite lanes of ring `B` are complete. -/
theorem lexPassageShape_two_of_odd {n : ℕ} (ho : n % 2 = 1) :
    lexPassageShape d n 2 =
      pairShape (word (n + 1)) 2 true (word n) 5 true (.ofWord (word n)) := by
  have hs : lexSuffix n = 3 := ite_eq_right (by omega)
  refine Shape.ext (funext fun r => ?_) ?_
  · cases r <;> simp [lexPassageShape, pairShape, activeSide, hs, show n % 2 ≠ 0 by omega]
  · simp [lexPassageShape, pairShape]

/-! ### Mean–bias pairs -/

variable (d) in
/-- The bias of the strategy after `3n` steps. -/
def lexBaseBias (n : ℕ) : Vertex d → ℝ :=
  lapBias d (activeSide n) (word n) (lexSuffix n) (lexGate d n)

variable (d) in
/-- The bias of the strategy after `3n + 1` steps: `openBiasB` while ring `B` is built (`n` even)
and `openBiasA` while ring `A` is built (`n` odd). -/
def lexPassBias (n : ℕ) : Vertex d → ℝ :=
  if n % 2 = 0 then
    openBiasB d (word n) (lexSuffix n + 1) (word n) 1 .opening (lastHeadB d (word n))
  else openBiasA d (word (n + 1)) 1 (word n) 4 (.ofWord (word n)) (lastHeadA d (word n))

variable (d) in
/-- The bias of the strategy after `3n + 2` steps. -/
def lexPassBias' (n : ℕ) : Vertex d → ℝ :=
  if n % 2 = 0 then twoLapBias d (word n) (lexSuffix n + 2) (word n) 2 (.ofWord (word n))
  else twoLapBias d (word (n + 1)) 2 (word n) 5 (.ofWord (word n))

/-- **The mean–bias pair after `3n` steps**: the mean `μ_n` of `C_n` at every vertex. -/
theorem isMeanBias_lexBaseShape (n : ℕ) :
    IsMeanBias (weight d) (lexBaseShape d n).strategy (fun _ => baseMean d n) (lexBaseBias d n) :=
  isMeanBias_lapShape _ _ _ _

/-- After `3n` steps the only closed walk is `C_n`, so the closed walks have distinct means. -/
theorem hasDistinctCycleMeans_lexBaseShape (n : ℕ) :
    HasDistinctCycleMeans (weight d) (lexBaseShape d n).strategy :=
  hasDistinctCycleMeans_lapShape

/-- **The mean–bias pair after `3n + 1` steps**: one basin, of the mean `μ_n` of `C_n`. -/
theorem isMeanBias_lexPassageShape_one (n : ℕ) :
    IsMeanBias (weight d) (lexPassageShape d n 1).strategy (fun _ => baseMean d n)
      (lexPassBias d n) := by
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · rw [lexPassageShape_one_of_even he, lexPassBias, ite_eq_left he, baseMean, activeSide,
      ite_eq_left he]
    exact isMeanBias_openBiasB _ _ _ _ _ _ (lastHeadB_eq _)
  · rw [lexPassageShape_one_of_odd ho, lexPassBias, ite_eq_right (by omega), baseMean, activeSide,
      ite_eq_right (by omega)]
    exact isMeanBias_openBiasA _ _ _ _ _ _ (lastHeadA_eq _)

/-- After `3n + 1` steps the only closed walk is `C_n`, so the closed walks have distinct
means. -/
theorem hasDistinctCycleMeans_lexPassageShape_one (n : ℕ) :
    HasDistinctCycleMeans (weight d) (lexPassageShape d n 1).strategy := by
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · rw [lexPassageShape_one_of_even he]
    exact hasDistinctCycleMeans_openB
  · rw [lexPassageShape_one_of_odd ho]
    exact hasDistinctCycleMeans_openA

/-- **The mean–bias pair after `3n + 2` steps**: two basins, ring `A` with the mean of its closed
lap, and ring `B` with the private gates with the mean of its closed lap. -/
theorem isMeanBias_lexPassageShape_two (n : ℕ) :
    IsMeanBias (weight d) (lexPassageShape d n 2).strategy (passMean d n) (lexPassBias' d n) := by
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · rw [lexPassageShape_two_of_even he, passMean, lexPassBias', ite_eq_left he, ite_eq_left he]
    exact isMeanBias_twoLap _ _ _ _ _
  · rw [lexPassageShape_two_of_odd ho, passMean, lexPassBias', ite_eq_right (by omega),
      ite_eq_right (by omega)]
    exact isMeanBias_twoLap _ _ _ _ _

/-- After `3n + 2` steps the closed walks are `C_n` and `C_(n+1)`, of distinct means. -/
theorem hasDistinctCycleMeans_lexPassageShape_two (hd : d ≠ 0) {n : ℕ} (hn : n < passages d) :
    HasDistinctCycleMeans (weight d) (lexPassageShape d n 2).strategy := by
  have hlt := baseMean_lt_succ hd hn
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · rw [lexPassageShape_two_of_even he]
    obtain ⟨h1, h2⟩ := lapMean_of_even (d := d) he
    exact hasDistinctCycleMeans_twoLap (by rw [h1, h2]; exact hlt.ne)
  · rw [lexPassageShape_two_of_odd ho]
    obtain ⟨h1, h2⟩ := lapMean_of_odd (d := d) ho
    exact hasDistinctCycleMeans_twoLap (by rw [h1, h2]; exact hlt.ne')

/-! ### The first two steps of a passage -/

/-- The means of the encoded closed walks: `0 ≤ μ_m` and `6d μ_m < 1` for `m ≤ 2^(d+1) - 1`. -/
theorem baseMean_bounds (hd : d ≠ 0) {m : ℕ} (hm : m ≤ passages d) :
    0 ≤ baseMean d m ∧ 6 * d * baseMean d m < 1 := by
  have hpos : (0 : ℝ) < 6 * d := by
    have : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
    positivity
  refine ⟨by rw [baseMean_eq hd hm]; positivity, ?_⟩
  have := baseMean_lt hd hm
  rw [lt_div_iff₀ hpos] at this
  linarith

/-- The means of the encoded closed walks after the first are positive. -/
theorem baseMean_pos (hd : d ≠ 0) {m : ℕ} (hm : m ≤ passages d) (hm0 : m ≠ 0) :
    0 < baseMean d m := by
  rw [baseMean_eq hd hm]
  have : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
  positivity

/-- **The first step of every passage, with its ties**: the only ties are reset ties at the mean
`0` and entry ties. -/
theorem isLexChoiceTie_lexBaseShape (hd : d ≠ 0) {n : ℕ} (hn : n ≤ passages d) (v : Vertex d) :
    IsLexChoiceTie (weight d) (fun e => baseMean d n = 0 ∧ ResetTie (lexBaseShape d n).strategy e ∨
        EntryTie (lexBaseShape d n).strategy e) (fun _ => baseMean d n) (lexBaseBias d n)
      (lexBaseShape d n).strategy (lexPassageShape d n 1).strategy v := by
  obtain ⟨hμ0, hu⟩ := baseMean_bounds hd hn
  refine isLexChoiceTie_of_biasChoiceTie ?_
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · have hA : activeSide n = .a := by rw [activeSide, ite_eq_left he]
    have hs : lexSuffix n < 5 := by
      unfold lexSuffix
      split_ifs <;> omega
    rw [lexBaseShape_of_even he, lexPassageShape_one_of_even he, lexBaseBias, hA]
    rw [baseMean, hA] at hu ⊢
    exact (biasChoiceTie_open_toB_of_lt_five hd hs hu v).mono fun e he => Or.inl he
  · have hB : activeSide n = .b := by rw [activeSide, ite_eq_right (by omega)]
    have hs : lexSuffix n = 3 := ite_eq_right (by omega)
    have hg : lexGate d n = .ofWord (word n) := ite_eq_left ho
    rw [lexBaseShape_of_odd ho, lexPassageShape_one_of_odd ho, lexBaseBias, hB, hs, hg]
    have hpos := baseMean_pos hd hn (by omega)
    rw [baseMean, hB] at hu hμ0 hpos ⊢
    exact (biasChoiceTie_open_toA_of_lt_five hd (s := 3) (by norm_num) (word_succ_of_odd ho) hμ0
      hu v).mono fun e he => Or.inr (he.resolve_left fun h => hpos.ne' h.1)

/-- **The first step of every passage, vertex by vertex**: after `3n` steps,
`n ≤ 2^(d+1) - 1`, the move of the strategy after `3n + 1` steps, which opens the lap of the next
word on the other ring, is a lexicographic choice at every vertex.  For `n = 2^(d+1) - 1` the
next word is the word of zeros, on ring `A`. -/
theorem isLexChoice_lexBaseShape (hd : d ≠ 0) {n : ℕ} (hn : n ≤ passages d) (v : Vertex d) :
    IsLexChoice (weight d) (fun _ => baseMean d n) (lexBaseBias d n) (lexBaseShape d n).strategy
      (lexPassageShape d n 1).strategy v :=
  (isLexChoiceTie_lexBaseShape hd hn v).isLexChoice

/-- **The first step of every passage is a forced lexicographic step**: after `3n` steps,
`n ≤ 2^(d+1) - 1`, the strategy after `3n + 1` steps is a lexicographic step, and every
lexicographic step leads to it. -/
theorem isLexStep_lexBaseShape (hd : d ≠ 0) {n : ℕ} (hn : n ≤ passages d) :
    IsLexStep (weight d) (lexBaseShape d n).strategy (fun _ => baseMean d n) (lexBaseBias d n)
        (lexPassageShape d n 1).strategy ∧
      ∀ choice', IsLexStep (weight d) (lexBaseShape d n).strategy (fun _ => baseMean d n)
        (lexBaseBias d n) choice' → choice' = (lexPassageShape d n 1).strategy := by
  refine isLexStep_and_forced_of_forall_isLexChoice (isMeanBias_lexBaseShape n)
    (isLexChoice_lexBaseShape hd hn) ?_
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · rw [lexBaseShape_of_even he, lexPassageShape_one_of_even he]
    exact exists_move_ne_open_toB hd
  · rw [lexBaseShape_of_odd ho, lexPassageShape_one_of_odd ho]
    refine ⟨.lane .a ⟨0, Nat.pos_of_ne_zero hd⟩ (word (n + 1) 0) 0, ?_⟩
    simp [Shape.move, pairShape, lapShape, RingShape.lap, RingShape.exits]

/-- **The second step of every passage, with its ties**: reset ties and gate ties at the mean
`0`, and entry ties. -/
theorem isLexChoiceTie_lexPassageShape_one (hd : d ≠ 0) {n : ℕ} (hn : n < passages d)
    (v : Vertex d) :
    IsLexChoiceTie (weight d) (IsTie (baseMean d n) (lexPassageShape d n 1).strategy)
      (fun _ => baseMean d n) (lexPassBias d n)
      (lexPassageShape d n 1).strategy (lexPassageShape d n 2).strategy v := by
  obtain ⟨hμ0, hu⟩ := baseMean_bounds hd hn.le
  have hu' := (baseMean_bounds hd (show n + 1 ≤ passages d by omega)).2
  have hlt := baseMean_lt_succ hd hn
  refine isLexChoiceTie_of_biasChoiceTie ?_
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · obtain ⟨h1, h2⟩ := lapMean_of_even (d := d) he
    have hs : lexSuffix n + 1 < 5 := by
      unfold lexSuffix
      split_ifs <;> omega
    rw [lexPassageShape_one_of_even he, lexPassageShape_two_of_even he, lexPassBias, ite_eq_left he,
      ← h1, show lexSuffix n + 2 = lexSuffix n + 1 + 1 by ring]
    rw [← h1] at hu
    rw [← h2] at hu'
    rw [← h1, ← h2] at hlt
    exact biasChoiceTie_close_toB_of_lt_five hd hs hu hlt hu' v
  · obtain ⟨h1, h2⟩ := lapMean_of_odd (d := d) ho
    rw [lexPassageShape_one_of_odd ho, lexPassageShape_two_of_odd ho, lexPassBias,
      ite_eq_right (by omega), ← h1]
    rw [← h1] at hu hμ0
    rw [← h1, ← h2] at hlt
    exact biasChoiceTie_growA hd (sA := 1) (sB := 4) (by norm_num) (by norm_num) (c := true)
      (word_succ_of_odd ho) hμ0 hu (.inl ⟨rfl, hlt⟩) v

/-- **The second step of every passage, vertex by vertex**: after `3n + 1` steps,
`n < 2^(d+1) - 1`, the move of the strategy after `3n + 2` steps is a lexicographic choice at
every vertex. -/
theorem isLexChoice_lexPassageShape_one (hd : d ≠ 0) {n : ℕ} (hn : n < passages d)
    (v : Vertex d) :
    IsLexChoice (weight d) (fun _ => baseMean d n) (lexPassBias d n)
      (lexPassageShape d n 1).strategy (lexPassageShape d n 2).strategy v :=
  (isLexChoiceTie_lexPassageShape_one hd hn v).isLexChoice

/-- **The second step of every passage is a forced lexicographic step**: after `3n + 1` steps,
`n < 2^(d+1) - 1`, the strategy after `3n + 2` steps, which closes the new lap, is a
lexicographic step, and every lexicographic step leads to it. -/
theorem isLexStep_lexPassageShape_one (hd : d ≠ 0) {n : ℕ} (hn : n < passages d) :
    IsLexStep (weight d) (lexPassageShape d n 1).strategy (fun _ => baseMean d n)
        (lexPassBias d n) (lexPassageShape d n 2).strategy ∧
      ∀ choice', IsLexStep (weight d) (lexPassageShape d n 1).strategy (fun _ => baseMean d n)
        (lexPassBias d n) choice' → choice' = (lexPassageShape d n 2).strategy := by
  refine isLexStep_and_forced_of_forall_isLexChoice (isMeanBias_lexPassageShape_one n)
    (isLexChoice_lexPassageShape_one hd hn) ?_
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · rw [lexPassageShape_one_of_even he, lexPassageShape_two_of_even he,
      show lexSuffix n + 2 = lexSuffix n + 1 + 1 by ring]
    exact exists_move_ne_close_toB hd
  · rw [lexPassageShape_one_of_odd ho, lexPassageShape_two_of_odd ho]
    refine ⟨.head .a ⟨d - 1, by simp only [Side.size_a]; omega⟩, ?_⟩
    rw [Shape.move_head_of_lap rfl, Shape.move_head_of_lap rfl, ite_eq_left (Or.inl rfl),
      ite_eq_right (by simp only [Bool.false_eq_true, false_or, Side.size_a, not_lt]; omega)]
    simp

/-! ### The change of rings -/

section ChangeOfRings

variable {bA bB : ℕ → Bool}

/-- **The change of rings into `B`, with its ties**: the ties are those of the bias step
conditions of ring `B` and its private gates, reset ties and gate ties at the mean `0` of ring
`B`, which does not occur along the run, and entry ties. -/
theorem isLexChoiceTie_toB (hd : d ≠ 0) {sA : ℕ} (hlt : lapMean d .a bA < lapMean d .b bB)
    (hμ0 : 0 ≤ lapMean d .b bB) (hu : 6 * d * lapMean d .b bB < 1) (v : Vertex d) :
    IsLexChoiceTie (weight d)
      (IsTie (lapMean d .b bB) (pairShape bA sA true bB 2 true (.ofWord bB)).strategy)
      (twoLapMean d bA bB) (twoLapBias d bA sA bB 2 (.ofWord bB))
      (pairShape bA sA true bB 2 true (.ofWord bB)).strategy
      (lapShape .b bB 3 (.ofWord bB)).strategy v := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd
  have hμ1 : lapMean d .b bB < 1 / 6 := by nlinarith
  have hu0 : 0 ≤ 6 * (d : ℝ) * lapMean d .b bB := mul_nonneg (by positivity) hμ0
  have hσB : (pairShape bA sA true bB 2 true (.ofWord bB : GateShape d)).ring .b =
      .lap bB 2 true := rfl
  have hσB' : (lapShape .b bB 3 (.ofWord bB) : Shape d).ring .b = .lap bB (2 + 1) true := by
    simp [lapShape]
  have hσA' : (lapShape .b bB 3 (.ofWord bB) : Shape d).ring .a = .exits := by simp [lapShape]
  cases v with
  | lane r k p j =>
    cases r with
    | a =>
      refine Or.inl (isStrictLexMax_of_mean_lt ?_)
      rw [Shape.move_lane_of_exits hσA']
      refine forall_source_eq_lane.2 ⟨fun _ => hlt, fun _ => ?_, fun h => absurd rfl h⟩
      simp only [Move.target, twoLapMean_advanceTarget_a]
      exact hlt
    | b =>
      refine isLexChoiceTie_of_biasChoiceTie_update (x := (Move.exit .b k p j).target) hlt
        (forall_source_eq_lane.2 ⟨le_rfl, twoLapMean_advanceTarget_b.le, hlt.le⟩) ?_
        ((biasChoiceTie_lane_of_laneBias (X := lapRoot d .b bB) (H := lapHead d .b bB) hσB hσB'
          j (fun j' => by rw [update_of_ne (by simp only [Move.target]; rintro ⟨⟩)]; rfl)
          (by rw [update_of_ne (by simp [Move.target])]; rfl) lapRoot_eq hμ0 (by linarith)
          (lastReward_ge _ _ _) (lastReward_ge _ _ _) (constAppraisal_update_lt _ _)).mono
          fun e he => Or.inl ⟨he.1, Or.inl he.2⟩)
      rw [Shape.move_lane_of_lap hσB']
      split_ifs
      · simp only [Move.target]
        exact twoLapMean_advanceTarget_b
      · rfl
  | head r k =>
    cases r with
    | a =>
      refine Or.inl (isStrictLexMax_of_mean_lt ?_)
      rw [Shape.move_head_of_exits hσA']
      exact forall_source_eq_head.2 ⟨fun _ => hlt, fun _ => hlt, fun h => absurd rfl h⟩
    | b =>
      refine isLexChoiceTie_of_biasChoiceTie_update (x := (Move.headExit .b k).target) hlt
        (forall_source_eq_head.2 ⟨le_rfl, le_rfl, hlt.le⟩) ?_
        (biasChoiceTie_head_of_laneBias (X := lapRoot d .b bB) (H := lapHead d .b bB) (s := 2)
          hσB' (Or.inl rfl) (fun q => by rw [update_of_ne (by simp [Move.target])]; rfl)
          lapRoot_eq (by norm_num) (by linarith) (lastReward_ge _ _ _)
          (constAppraisal_update_lt _ _))
      rw [Shape.move_head_of_lap hσB', ite_eq_left (Or.inl rfl)]
      rfl
  | laneGate i p j =>
    have hi := i.isLt
    refine isLexChoiceTie_of_biasChoiceTie_top (forall_source_eq_laneGate.2 ⟨le_rfl, le_rfl⟩) ?_ ?_
    · simp only [Shape.move, lapShape]
      cases (GateShape.ofWord bB : GateShape d).lane i p <;> rfl
    · have hsign := gateLane_sign (s := 2) (X := lapRoot d .b bB) (H := lapHead d .b bB) i p
        (fun _ => lapRoot_eq) (by norm_num) (lapRoot_middle_sub (by omega)) hu0 hμ0
        (by linarith)
      refine biasChoiceTie_laneGate_keep (c := (GateShape.ofWord bB : GateShape d).lane i p) rfl
        rfl ?_
      cases hc : (GateShape.ofWord bB : GateShape d).lane i p
      · simp only [Bool.not_false]
        rw [constAppraisal_laneGateMove_true, constAppraisal_laneGateMove_false]
        have := hsign.2 hc
        simp only [twoLapBias, lapLane, val_firstBlock, val_middleBlock, Fin.val_zero]
        refine lt_or_eq_and_of_le_of_pos hμ0 (by linarith) (fun hpos => ?_) (fun h0 =>
          Or.inl ⟨h0, Or.inr ⟨i, p, j, rfl, by simp [Shape.move, pairShape, hc]⟩⟩)
        have := gateLane_sign_lt (s := 2) (X := lapRoot d .b bB) (H := lapHead d .b bB) i p
          (fun _ => lapRoot_eq) (by norm_num) (lapRoot_middle_sub (by omega)) hu0 hpos
          (by linarith) hc
        linarith
      · simp only [Bool.not_true]
        rw [constAppraisal_laneGateMove_true, constAppraisal_laneGateMove_false]
        have := hsign.1 hc
        simp only [twoLapBias, lapLane, val_firstBlock, val_middleBlock, Fin.val_zero]
        exact Or.inl (by linarith)
  | headGate i =>
    have hi := i.isLt
    refine isLexChoiceTie_of_biasChoiceTie_top (forall_source_eq_headGate.2 ⟨le_rfl, le_rfl⟩) ?_ ?_
    · simp only [Shape.move, lapShape]
      cases (GateShape.ofWord bB : GateShape d).head i <;> rfl
    · have hsign := gateHead_sign (X := lapRoot d .b bB) i (lapRoot_middle_sub (by omega)) hu0
        (by linarith)
      have e1 := lapHead_cyclicPred (d := d) (r := .b) (b := bB) rfl (firstBlock i)
      have e2 := lapHead_cyclicPred (d := d) (r := .b) (b := bB) rfl (middleBlock i)
      simp only [val_firstBlock, val_middleBlock] at e1 e2
      refine biasChoiceTie_headGate (c := (GateShape.ofWord bB : GateShape d).head i) rfl ?_
      cases hc : (GateShape.ofWord bB : GateShape d).head i
      · simp only [Bool.not_false]
        rw [constAppraisal_headGateMove_true, constAppraisal_headGateMove_false]
        simp only [twoLapBias]
        rw [e1, e2]
        linarith [hsign.2 hc]
      · simp only [Bool.not_true]
        rw [constAppraisal_headGateMove_true, constAppraisal_headGateMove_false]
        simp only [twoLapBias]
        rw [e1, e2]
        linarith [hsign.1 hc]

/-- **The change of rings into `B`, vertex by vertex.**  With two closed laps, the one of `A` of
smaller mean and the one of `B` with opposite suffix length two and the private gates of `bB`, the
move of the closed lap of `B` with opposite suffix length three, every vertex of `A` exiting, is a
lexicographic choice at every vertex: the vertices of `A` take their exits, of larger target
mean, and the other vertices compare their moves to targets of the mean of `B` by appraisal. -/
theorem isLexChoice_toB (hd : d ≠ 0) {sA : ℕ} (hlt : lapMean d .a bA < lapMean d .b bB)
    (hμ0 : 0 ≤ lapMean d .b bB) (hu : 6 * d * lapMean d .b bB < 1) (v : Vertex d) :
    IsLexChoice (weight d) (twoLapMean d bA bB) (twoLapBias d bA sA bB 2 (.ofWord bB))
      (pairShape bA sA true bB 2 true (.ofWord bB)).strategy
      (lapShape .b bB 3 (.ofWord bB)).strategy v :=
  (isLexChoiceTie_toB hd hlt hμ0 hu v).isLexChoice

/-- **The change of rings into `A`, with its ties**: the ties are those of the bias step
conditions of ring `A`, reset ties at the mean `0` of ring `A`, which does not occur along the run;
the private gates compare strictly. -/
theorem isLexChoiceTie_toA (hd : d ≠ 0) (hlt : lapMean d .b bB < lapMean d .a bA)
    (hμ0 : 0 ≤ lapMean d .b bB) (hu : 6 * d * lapMean d .b bB < 1)
    (huA : 6 * d * lapMean d .a bA < 1) (v : Vertex d) :
    IsLexChoiceTie (weight d)
      (IsTie (lapMean d .a bA) (pairShape bA 2 true bB 5 true (.ofWord bB)).strategy)
      (twoLapMean d bA bB) (twoLapBias d bA 2 bB 5 (.ofWord bB))
      (pairShape bA 2 true bB 5 true (.ofWord bB)).strategy
      (lapShape .a bA 3 (.ofCompleteLap bB)).strategy v := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd
  have hμ1 : lapMean d .b bB < 1 / 6 := by nlinarith
  have hμA0 := lapMean_a_nonneg (d := d) (b := bA)
  have hμA1 : lapMean d .a bA < 1 / 6 := by nlinarith
  have hu0 : 0 ≤ 6 * (d : ℝ) * lapMean d .b bB := mul_nonneg (by positivity) hμ0
  have hσA : (pairShape bA 2 true bB 5 true (.ofWord bB : GateShape d)).ring .a =
      .lap bA 2 true := rfl
  have hσA' : (lapShape .a bA 3 (.ofCompleteLap bB) : Shape d).ring .a =
      .lap bA (2 + 1) true := by
    simp [lapShape]
  have hσB' : (lapShape .a bA 3 (.ofCompleteLap bB) : Shape d).ring .b = .exits := by
    simp [lapShape]
  cases v with
  | lane r k p j =>
    cases r with
    | a =>
      refine isLexChoiceTie_of_biasChoiceTie_update (x := (Move.exit .a k p j).target) hlt
        (forall_source_eq_lane.2 ⟨le_rfl, twoLapMean_advanceTarget_a.le, hlt.le⟩) ?_
        ((biasChoiceTie_lane_of_laneBias (X := lapRoot d .a bA) (H := lapHead d .a bA) hσA hσA'
          j (fun j' => by rw [update_of_ne (by simp [Move.target])]; rfl)
          (by rw [update_of_ne (by simp [Move.target])]; rfl) lapRoot_eq hμA0 (by linarith)
          (lastReward_ge _ _ _) (lastReward_ge _ _ _) (constAppraisal_update_lt _ _)).mono
          fun e he => Or.inl ⟨he.1, Or.inl he.2⟩)
      rw [Shape.move_lane_of_lap hσA']
      split_ifs
      · simp only [Move.target]
        exact twoLapMean_advanceTarget_a
      · rfl
    | b =>
      refine Or.inl (isStrictLexMax_of_mean_lt ?_)
      rw [Shape.move_lane_of_exits hσB']
      refine forall_source_eq_lane.2 ⟨fun _ => hlt, fun _ => ?_, fun h => absurd rfl h⟩
      simp only [Move.target, twoLapMean_advanceTarget_b]
      exact hlt
  | head r k =>
    cases r with
    | a =>
      refine isLexChoiceTie_of_biasChoiceTie_update (x := (Move.headExit .a k).target) hlt
        (forall_source_eq_head.2 ⟨le_rfl, le_rfl, hlt.le⟩) ?_
        (biasChoiceTie_head_of_laneBias (X := lapRoot d .a bA) (H := lapHead d .a bA) (s := 2)
          hσA' (Or.inl rfl) (fun q => by rw [update_of_ne (by simp [Move.target])]; rfl)
          lapRoot_eq (by norm_num) (by linarith) (lastReward_ge _ _ _)
          (constAppraisal_update_lt _ _))
      rw [Shape.move_head_of_lap hσA', ite_eq_left (Or.inl rfl)]
      rfl
    | b =>
      refine Or.inl (isStrictLexMax_of_mean_lt ?_)
      rw [Shape.move_head_of_exits hσB']
      exact forall_source_eq_head.2 ⟨fun _ => hlt, fun _ => hlt, fun h => absurd rfl h⟩
  | laneGate i p j =>
    have hi := i.isLt
    refine isLexChoiceTie_of_biasChoiceTie_top (forall_source_eq_laneGate.2 ⟨le_rfl, le_rfl⟩) ?_ ?_
    · simp only [Shape.move, lapShape]
      cases (GateShape.ofCompleteLap bB : GateShape d).lane i p <;> rfl
    · have hsign := gateLane_sign_complete (X := lapRoot d .b bB) (H := lapHead d .b bB) i p
        (fun _ => lapRoot_eq) (lapRoot_middle_sub (by omega)) hu0 (by linarith)
      refine biasChoiceTie_laneGate (c := (GateShape.ofCompleteLap bB : GateShape d).lane i p) rfl
        ?_
      cases hc : (GateShape.ofCompleteLap bB : GateShape d).lane i p
      · simp only [Bool.not_false]
        rw [constAppraisal_laneGateMove_true, constAppraisal_laneGateMove_false]
        have := hsign.2 hc
        simp only [twoLapBias, lapLane, val_firstBlock, val_middleBlock, Fin.val_zero]
        linarith
      · simp only [Bool.not_true]
        rw [constAppraisal_laneGateMove_true, constAppraisal_laneGateMove_false]
        have := hsign.1 hc
        simp only [twoLapBias, lapLane, val_firstBlock, val_middleBlock, Fin.val_zero]
        linarith
  | headGate i =>
    have hi := i.isLt
    refine isLexChoiceTie_of_biasChoiceTie_top (forall_source_eq_headGate.2 ⟨le_rfl, le_rfl⟩) ?_ ?_
    · simp only [Shape.move, lapShape]
      cases (GateShape.ofCompleteLap bB : GateShape d).head i <;> rfl
    · have hsign := gateHead_sign (X := lapRoot d .b bB) i (lapRoot_middle_sub (by omega)) hu0
        (by linarith)
      have e1 := lapHead_cyclicPred (d := d) (r := .b) (b := bB) rfl (firstBlock i)
      have e2 := lapHead_cyclicPred (d := d) (r := .b) (b := bB) rfl (middleBlock i)
      simp only [val_firstBlock, val_middleBlock] at e1 e2
      refine biasChoiceTie_headGate (c := (GateShape.ofCompleteLap bB : GateShape d).head i) rfl ?_
      rw [GateShape.ofCompleteLap_head]
      cases hc : (GateShape.ofWord bB : GateShape d).head i
      · simp only [Bool.not_false]
        rw [constAppraisal_headGateMove_true, constAppraisal_headGateMove_false]
        simp only [twoLapBias]
        rw [e1, e2]
        linarith [hsign.2 hc]
      · simp only [Bool.not_true]
        rw [constAppraisal_headGateMove_true, constAppraisal_headGateMove_false]
        simp only [twoLapBias]
        rw [e1, e2]
        linarith [hsign.1 hc]

/-- **The change of rings into `A`, vertex by vertex.**  With two closed laps, the one of `B` of
smaller mean, with complete opposite lanes and the private gates of `bB`, and the one of `A` with
opposite suffix length two, the move of the closed lap of `A` with opposite suffix length three,
every vertex of `B` exiting and the private gates following
`Maths.HowardGated.GateShape.ofCompleteLap bB`, is a lexicographic choice at every vertex: the
vertices of `B` take their exits, the vertices of `A` compare their moves to targets of the mean
of `A` by appraisal, and the private gates, of the mean of `B`, compare by the biases of the
closed walk of `B`, strictly. -/
theorem isLexChoice_toA (hd : d ≠ 0) (hlt : lapMean d .b bB < lapMean d .a bA)
    (hμ0 : 0 ≤ lapMean d .b bB) (hu : 6 * d * lapMean d .b bB < 1)
    (huA : 6 * d * lapMean d .a bA < 1) (v : Vertex d) :
    IsLexChoice (weight d) (twoLapMean d bA bB) (twoLapBias d bA 2 bB 5 (.ofWord bB))
      (pairShape bA 2 true bB 5 true (.ofWord bB)).strategy
      (lapShape .a bA 3 (.ofCompleteLap bB)).strategy v :=
  (isLexChoiceTie_toA hd hlt hμ0 hu huA v).isLexChoice

end ChangeOfRings

/-- After `3n + 3` steps, `n` even, the run is at the closed lap of `word n` on ring `B`. -/
theorem lexBaseShape_succ_of_even {n : ℕ} (he : n % 2 = 0) :
    lexBaseShape d (n + 1) = lapShape .b (word n) 3 (.ofWord (word n)) := by
  rw [lexBaseShape_of_odd (by omega), word_succ_of_even he]

/-- After `3n + 3` steps, `n` odd, the run is at the closed lap of `word (n + 1)` on ring `A`,
with the private gates against the closed lap of `word n` on ring `B` with complete opposite
lanes. -/
theorem lexBaseShape_succ_of_odd {n : ℕ} (ho : n % 2 = 1) :
    lexBaseShape d (n + 1) = lapShape .a (word (n + 1)) 3 (.ofCompleteLap (word n)) := by
  rw [lexBaseShape_of_even (by omega), lexSuffix, ite_eq_right (by omega), lexGate,
    ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel]

/-- **The change of rings, with its ties**: reset ties and gate ties at the mean `0` of the new
ring, which does not occur, and entry ties. -/
theorem isLexChoiceTie_lexPassageShape_two (hd : d ≠ 0) {n : ℕ} (hn : n < passages d)
    (v : Vertex d) :
    IsLexChoiceTie (weight d) (IsTie (baseMean d (n + 1)) (lexPassageShape d n 2).strategy)
      (passMean d n) (lexPassBias' d n) (lexPassageShape d n 2).strategy
      (lexBaseShape d (n + 1)).strategy v := by
  have hlt := baseMean_lt_succ hd hn
  obtain ⟨hμ0, hu⟩ := baseMean_bounds hd hn.le
  obtain ⟨hμ0', hu'⟩ := baseMean_bounds hd (show n + 1 ≤ passages d by omega)
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · obtain ⟨h1, h2⟩ := lapMean_of_even (d := d) he
    rw [lexPassageShape_two_of_even he, lexBaseShape_succ_of_even he, passMean, lexPassBias',
      ite_eq_left he, ite_eq_left he]
    rw [← h2] at hμ0' hu' ⊢
    exact isLexChoiceTie_toB hd (by rw [h1, h2]; exact hlt) hμ0' hu' v
  · obtain ⟨h1, h2⟩ := lapMean_of_odd (d := d) ho
    rw [lexPassageShape_two_of_odd ho, lexBaseShape_succ_of_odd ho, passMean, lexPassBias',
      ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [← h1] at hμ0 hu
    rw [← h2] at hu' ⊢
    exact isLexChoiceTie_toA hd (by rw [h1, h2]; exact hlt) hμ0 hu hu' v

/-- **The change of rings, vertex by vertex**: after `3n + 2` steps, `n < 2^(d+1) - 1`, the move
of the strategy after `3n + 3` steps is a lexicographic choice at every vertex. -/
theorem isLexChoice_lexPassageShape_two (hd : d ≠ 0) {n : ℕ} (hn : n < passages d)
    (v : Vertex d) :
    IsLexChoice (weight d) (passMean d n) (lexPassBias' d n) (lexPassageShape d n 2).strategy
      (lexBaseShape d (n + 1)).strategy v :=
  (isLexChoiceTie_lexPassageShape_two hd hn v).isLexChoice

/-- **The change of rings is a forced lexicographic step**: after `3n + 2` steps,
`n < 2^(d+1) - 1`, the strategy after `3n + 3` steps, in which every lane vertex and head of the
old ring exits and the opposite suffixes of the new ring grow to three, is a lexicographic step,
and every lexicographic step leads to it. -/
theorem isLexStep_lexPassageShape_two (hd : d ≠ 0) {n : ℕ} (hn : n < passages d) :
    IsLexStep (weight d) (lexPassageShape d n 2).strategy (passMean d n) (lexPassBias' d n)
        (lexBaseShape d (n + 1)).strategy ∧
      ∀ choice', IsLexStep (weight d) (lexPassageShape d n 2).strategy (passMean d n)
        (lexPassBias' d n) choice' → choice' = (lexBaseShape d (n + 1)).strategy := by
  refine isLexStep_and_forced_of_forall_isLexChoice (isMeanBias_lexPassageShape_two n)
    (isLexChoice_lexPassageShape_two hd hn) ?_
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · rw [lexPassageShape_two_of_even he, lexBaseShape_succ_of_even he]
    refine ⟨.lane .a ⟨0, Nat.pos_of_ne_zero hd⟩ false 0, ?_⟩
    rw [Shape.move_lane_of_exits (by simp [lapShape]), Shape.move_lane_of_lap rfl]
    split_ifs <;> simp
  · rw [lexPassageShape_two_of_odd ho, lexBaseShape_succ_of_odd ho]
    refine ⟨.lane .b ⟨0, by simp only [Side.size_b]; omega⟩ false 0, ?_⟩
    rw [Shape.move_lane_of_exits (by simp [lapShape]), Shape.move_lane_of_lap rfl]
    split_ifs <;> simp

end Maths.HowardGated
