/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.StrategyIteration.HowardIteration
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Howard's lexicographic rule

Every vertex of a finite directed multigraph has at least one move, and the moves carry real
weights.  For a positional strategy with a mean–bias pair `η, x`
(`Maths.HowardIteration.IsMeanBias`), the *lexicographic key* of a move to `t` is the pair
`(η t, appraisal)`, ordered lexicographically (`Maths.HowardIteration.lexKey`): first the mean
of the target, then the appraisal `w - η t + x t` (`Maths.HowardIteration.appraisal`).  The
moves of the strategy have the key `(η v, x v)` (`Maths.HowardIteration.IsMeanBias.lexKey_self`).

A *lexicographic step* (`Maths.HowardIteration.IsLexStep`) switches every vertex at once: a
vertex having a move of key above `(η v, x v)` (`Maths.HowardIteration.HasLexMove`) switches to a
move of largest key, and every other vertex, whose current move attains the largest key, keeps
it.  So a vertex with a move to a target of larger mean switches to a move of largest target mean
whatever the appraisals say, and in the same step the other vertices make their bias
improvements.  The step is a relation admitting every choice the rule allows, and a step of a run
(`Maths.HowardIteration.IsLexRun`) is a genuine improvement.  A run carries no condition on its
biases: each strategy comes with some mean–bias pair.

**Independence of the normalization.**  When the closed walks of a strategy have pairwise
distinct means, two targets of equal mean reach the same closed walk, two biases differ by the
same constant at both, and every comparison of the step is unchanged
(`Maths.HowardIteration.isLexStep_iff_of_hasDistinctCycleMeans`).  So the runs do not depend on
the mean–bias pairs (`Maths.HowardIteration.IsLexRun.of_hasDistinctCycleMeans`).

**Forced steps vertex by vertex.**  At a vertex the move of a new strategy is either the *strict
lexicographic maximizer*, of key strictly above every other move out of the vertex
(`Maths.HowardIteration.IsStrictLexMax`), or the current move, *kept* at the largest key
(`Maths.HowardIteration.IsKeptLexMax`); the second case covers the ties that the rule resolves by
keeping the current move.  If one of the two holds at every vertex
(`Maths.HowardIteration.IsLexChoice`) and the strategies differ, the new strategy is a
lexicographic step and every lexicographic step leads to it
(`Maths.HowardIteration.isLexStep_and_forced_of_forall`); every switching vertex then has a
unique maximizing move (`Maths.HowardIteration.IsLexChoice.isStrictLexMax_of_ne`).  A vertex
whose moves go to targets of mean at most `μ` decides among the moves to targets of mean `μ` by
their appraisals for the constant mean `μ`, whatever the bias is elsewhere
(`Maths.HowardIteration.isLexChoice_of_top`).
Without a lexicographic move there is no step (`Maths.HowardIteration.not_isLexStep`), and a run
of forced steps is the only run (`Maths.HowardIteration.IsLexRun.eq_of_forced`,
`Maths.HowardIteration.IsLexRun.length_eq_of_forced`).

**Ties at kept moves.**  A *lexicographic choice with ties in `T`*
(`Maths.HowardIteration.IsLexChoiceTie`) records which moves may tie with a kept move: every other
move has a strictly smaller key or lies in `T`
(`Maths.HowardIteration.IsLexChoiceTie.lexKey_lt_or`).  A perturbation of the weights that breaks
those ties in favour of the kept moves keeps the step and makes it strict.

**Comparison with the two-case rule.**  When no vertex has a move to a target of larger mean, in
particular at a strategy of constant mean, a lexicographic step is exactly a bias step
(`Maths.HowardIteration.isLexStep_iff_isBiasStep`), hence exactly a step of the two-case rule
(`Maths.HowardIteration.isLexStep_const_iff`), and the vertex conditions are comparisons of
appraisals (`Maths.HowardIteration.isStrictLexMax_const_iff`,
`Maths.HowardIteration.isKeptLexMax_const_iff`).  The two rules differ at strategies whose closed
walks have different means: there the two-case rule makes only the mean switches.

## Main definitions

* `Maths.HowardIteration.lexKey`: the lexicographic key of a move.
* `Maths.HowardIteration.HasLexMove`: a vertex with a move of larger key than its own.
* `Maths.HowardIteration.IsLexStep` and `Maths.HowardIteration.IsLexRun`: the steps and runs of
  the lexicographic rule.
* `Maths.HowardIteration.IsStrictLexMax`, `Maths.HowardIteration.IsKeptLexMax` and
  `Maths.HowardIteration.IsLexChoice`: the move of a new strategy at a vertex is the strict
  lexicographic maximizer, or the current move kept at the largest key.
* `Maths.HowardIteration.IsLexChoiceTie`: a lexicographic choice whose ties lie in a given set.

## Main results

* `Maths.HowardIteration.hasLexMove_iff`: a lexicographic move is a mean move or a bias move.
* `Maths.HowardIteration.isLexStep_iff_of_hasDistinctCycleMeans`,
  `Maths.HowardIteration.isStrictLexMax_iff_of_hasDistinctCycleMeans` and
  `Maths.HowardIteration.IsLexRun.of_hasDistinctCycleMeans`: **independence of the
  normalization**.
* `Maths.HowardIteration.isLexStep_and_forced_of_forall`: **forced steps vertex by vertex**, and
  `Maths.HowardIteration.IsLexChoice.isStrictLexMax_of_ne`: a switching vertex then has a unique
  maximizer.
* `Maths.HowardIteration.isLexChoice_of_top`: the comparison among the moves of largest target
  mean.
* `Maths.HowardIteration.IsLexChoiceTie.isLexChoice`,
  `Maths.HowardIteration.IsLexChoiceTie.lexKey_lt_or`,
  `Maths.HowardIteration.isLexChoiceTie_of_top`: lexicographic choices with ties.
* `Maths.HowardIteration.not_isLexStep`: **stationarity**.
* `Maths.HowardIteration.IsLexChoice.congr`: a lexicographic choice depends only on the moves at
  its vertex.
* `Maths.HowardIteration.IsMeanBias.update`,
  `Maths.HowardIteration.exists_iterate_next_update_eq`,
  `Maths.HowardIteration.isLexChoice_update_iff`: a change of move at a vertex without
  predecessors.
* `Maths.HowardIteration.IsLexRun.eq_of_forced` and
  `Maths.HowardIteration.IsLexRun.length_eq_of_forced`: **a run of forced steps is the only run**.
* `Maths.HowardIteration.isLexStep_iff_isBiasStep`, `Maths.HowardIteration.isLexStep_const_iff`,
  `Maths.HowardIteration.isStrictLexMax_const_iff` and
  `Maths.HowardIteration.isKeptLexMax_const_iff`: **at a constant mean the lexicographic step is
  the bias step**.

## References

* R. A. Howard, *Dynamic Programming and Markov Processes*, MIT Press, 1960.
* T. D. Hansen, *Worst-case analysis of strategy iteration and the simplex method*, PhD thesis,
  Aarhus University, 2012.

## Tags

Howard's algorithm, policy iteration, lexicographic rule, gain, bias, average reward, forced run
-/

@[expose] public section

noncomputable section

namespace Maths.HowardIteration

open Function EdgeGraph EdgeGraph.PositionalStrategy

universe uV uE

variable {V : Type uV} {E : Type uE} {G : EdgeGraph V E}

/-! ### Lexicographic keys and steps -/

section Definitions

variable (weight : E → ℝ)

variable (G) in
/-- The *lexicographic key* `(η t, w - η t + x t)` of a move to `t` of weight `w`, for a mean `η`
and a bias `x`: the mean of the target, then the appraisal, ordered lexicographically. -/
def lexKey (mean bias : V → ℝ) (edge : E) : ℝ ×ₗ ℝ :=
  toLex (mean (G.target edge), appraisal G weight mean bias edge)

variable (G) in
/-- A vertex *has a lexicographic move* when some move out of it has a key above `(η v, x v)`,
the key of the moves of the strategy.  These are the vertices that switch in a lexicographic
step. -/
def HasLexMove (mean bias : V → ℝ) (vertex : V) : Prop :=
  ∃ edge, G.source edge = vertex ∧
    toLex (mean vertex, bias vertex) < lexKey G weight mean bias edge

/-- A *lexicographic step* from a positional strategy with mean–bias pair `mean, bias`: some
vertex has a lexicographic move, exactly those vertices switch, and each switches to a move of
largest lexicographic key. -/
structure IsLexStep (choice : G.PositionalStrategy) (mean bias : V → ℝ)
    (choice' : G.PositionalStrategy) : Prop where
  /-- Some vertex has a lexicographic move. -/
  exists_hasLexMove : ∃ vertex, HasLexMove G weight mean bias vertex
  /-- A switching vertex moves to a move of largest lexicographic key. -/
  lexKey_le : ∀ vertex, HasLexMove G weight mean bias vertex → ∀ edge, G.source edge = vertex →
    lexKey G weight mean bias edge ≤ lexKey G weight mean bias (choice' vertex).1
  /-- The other vertices keep their moves. -/
  eq_of_not_hasLexMove : ∀ vertex, ¬HasLexMove G weight mean bias vertex →
    choice' vertex = choice vertex

/-- A *run* of the lexicographic rule with `n` steps: positional strategies with mean–bias pairs,
consecutive strategies related by a lexicographic step. -/
structure IsLexRun (choice : ℕ → G.PositionalStrategy) (mean bias : ℕ → V → ℝ) (n : ℕ) : Prop
    where
  /-- Every strategy of the run comes with a mean–bias pair. -/
  isMeanBias : ∀ t ≤ n, IsMeanBias weight (choice t) (mean t) (bias t)
  /-- Consecutive strategies are related by a lexicographic step. -/
  isLexStep : ∀ t < n, IsLexStep weight (choice t) (mean t) (bias t) (choice (t + 1))

/-- The move of `choice'` at a vertex is the *strict lexicographic maximizer*: every other move
out of the vertex has a strictly smaller lexicographic key. -/
def IsStrictLexMax (mean bias : V → ℝ) (choice' : G.PositionalStrategy) (vertex : V) : Prop :=
  ∀ edge, G.source edge = vertex → edge ≠ (choice' vertex).1 →
    lexKey G weight mean bias edge < lexKey G weight mean bias (choice' vertex).1

/-- The move of `choice'` at a vertex is the move of `choice`, *kept* at the largest key: no move
out of the vertex has a larger lexicographic key. -/
def IsKeptLexMax (mean bias : V → ℝ) (choice choice' : G.PositionalStrategy) (vertex : V) :
    Prop :=
  choice' vertex = choice vertex ∧ ∀ edge, G.source edge = vertex →
    lexKey G weight mean bias edge ≤ lexKey G weight mean bias (choice vertex).1

/-- The move of `choice'` at a vertex is a *lexicographic choice* from `choice`: the strict
lexicographic maximizer, or the move of `choice` kept at the largest key. -/
def IsLexChoice (mean bias : V → ℝ) (choice choice' : G.PositionalStrategy) (vertex : V) :
    Prop :=
  IsStrictLexMax weight mean bias choice' vertex ∨
    IsKeptLexMax weight mean bias choice choice' vertex

/-- The move of `choice'` at a vertex is a *lexicographic choice with ties in `T`* from `choice`:
the strict lexicographic maximizer, or the move of `choice` kept, every other move out of the
vertex having a smaller key, or the same key and lying in `T`. -/
def IsLexChoiceTie (T : E → Prop) (mean bias : V → ℝ) (choice choice' : G.PositionalStrategy)
    (vertex : V) : Prop :=
  IsStrictLexMax weight mean bias choice' vertex ∨
    choice' vertex = choice vertex ∧ ∀ edge, G.source edge = vertex → edge ≠ (choice vertex).1 →
      lexKey G weight mean bias edge < lexKey G weight mean bias (choice vertex).1 ∨
        lexKey G weight mean bias edge = lexKey G weight mean bias (choice vertex).1 ∧ T edge

end Definitions

variable {weight : E → ℝ} {choice choice' choice'' : G.PositionalStrategy}
  {mean bias mean' bias' : V → ℝ}

/-- Lexicographic keys compare the target means first, then the appraisals. -/
theorem lexKey_lt_lexKey_iff {edge edge' : E} :
    lexKey G weight mean bias edge < lexKey G weight mean bias edge' ↔
      mean (G.target edge) < mean (G.target edge') ∨
        mean (G.target edge) = mean (G.target edge') ∧
          appraisal G weight mean bias edge < appraisal G weight mean bias edge' :=
  Prod.Lex.toLex_lt_toLex

/-- Lexicographic keys compare the target means first, then the appraisals. -/
theorem lexKey_le_lexKey_iff {edge edge' : E} :
    lexKey G weight mean bias edge ≤ lexKey G weight mean bias edge' ↔
      mean (G.target edge) < mean (G.target edge') ∨
        mean (G.target edge) = mean (G.target edge') ∧
          appraisal G weight mean bias edge ≤ appraisal G weight mean bias edge' :=
  Prod.Lex.toLex_le_toLex

/-- The moves of the strategy have the key `(η v, x v)`. -/
theorem IsMeanBias.lexKey_self (h : IsMeanBias weight choice mean bias) (vertex : V) :
    lexKey G weight mean bias (choice vertex).1 = toLex (mean vertex, bias vertex) := by
  unfold lexKey
  rw [h.appraisal_self]
  change toLex (mean (choice.next vertex), bias vertex) = _
  rw [h.mean_next]

/-- **A lexicographic move is a mean move or a bias move.** -/
theorem hasLexMove_iff {vertex : V} :
    HasLexMove G weight mean bias vertex ↔
      HasMeanMove G mean vertex ∨ HasBiasMove G weight mean bias vertex := by
  constructor
  · rintro ⟨edge, hedge, hlt⟩
    rcases Prod.Lex.toLex_lt_toLex.1 hlt with hlt | ⟨heq, hlt⟩
    · exact Or.inl ⟨edge, hedge, hlt⟩
    · exact Or.inr ⟨edge, hedge, heq.symm, hlt⟩
  · rintro (⟨edge, hedge, hlt⟩ | ⟨edge, hedge, heq, hlt⟩)
    · exact ⟨edge, hedge, Prod.Lex.toLex_lt_toLex.2 (Or.inl hlt)⟩
    · exact ⟨edge, hedge, Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨heq.symm, hlt⟩)⟩

namespace IsLexStep

/-- In a lexicographic step only vertices with a lexicographic move switch. -/
theorem hasLexMove_of_ne (hstep : IsLexStep weight choice mean bias choice') {vertex : V}
    (hvertex : choice' vertex ≠ choice vertex) : HasLexMove G weight mean bias vertex := by
  by_contra hnot
  exact hvertex (hstep.eq_of_not_hasLexMove vertex hnot)

/-- A vertex with a lexicographic move switches to a move of key above `(η v, x v)`. -/
theorem lt_lexKey (hstep : IsLexStep weight choice mean bias choice') {vertex : V}
    (hvertex : HasLexMove G weight mean bias vertex) :
    toLex (mean vertex, bias vertex) < lexKey G weight mean bias (choice' vertex).1 := by
  obtain ⟨edge, hedge, hlt⟩ := hvertex
  exact hlt.trans_le (hstep.lexKey_le vertex ⟨edge, hedge, hlt⟩ edge hedge)

/-- In a lexicographic step every move of the new strategy has a largest key among the moves out
of its vertex. -/
theorem lexKey_le_of_isMeanBias (h : IsMeanBias weight choice mean bias)
    (hstep : IsLexStep weight choice mean bias choice') (vertex : V) {edge : E}
    (hedge : G.source edge = vertex) :
    lexKey G weight mean bias edge ≤ lexKey G weight mean bias (choice' vertex).1 := by
  by_cases hvertex : HasLexMove G weight mean bias vertex
  · exact hstep.lexKey_le vertex hvertex edge hedge
  · rw [hstep.eq_of_not_hasLexMove vertex hvertex, h.lexKey_self]
    exact not_lt.1 fun hlt => hvertex ⟨edge, hedge, hlt⟩

end IsLexStep

/-! ### Independence of the normalization -/

/-- **A lexicographic step stays a lexicographic step** when the bias is shifted by an amount that
is equal at any two vertices of equal mean: the comparisons of keys are unchanged. -/
theorem IsLexStep.of_sub_eq
    (hshift : ∀ vertex vertex', mean vertex = mean vertex' →
      bias' vertex - bias vertex = bias' vertex' - bias vertex')
    (hstep : IsLexStep weight choice mean bias choice') :
    IsLexStep weight choice mean bias' choice' := by
  have hle : ∀ edge edge', lexKey G weight mean bias' edge ≤ lexKey G weight mean bias' edge' ↔
      lexKey G weight mean bias edge ≤ lexKey G weight mean bias edge' := by
    intro edge edge'
    rw [lexKey_le_lexKey_iff, lexKey_le_lexKey_iff]
    unfold appraisal
    constructor
    · rintro (hlt | ⟨heq, hle⟩)
      · exact Or.inl hlt
      · have := hshift _ _ heq
        exact Or.inr ⟨heq, by linarith⟩
    · rintro (hlt | ⟨heq, hle⟩)
      · exact Or.inl hlt
      · have := hshift _ _ heq
        exact Or.inr ⟨heq, by linarith⟩
  have hmove : ∀ vertex, HasLexMove G weight mean bias' vertex ↔
      HasLexMove G weight mean bias vertex := by
    intro vertex
    simp only [HasLexMove, lexKey, Prod.Lex.toLex_lt_toLex, appraisal]
    constructor
    · rintro ⟨edge, hedge, hlt | ⟨heq, hlt⟩⟩
      · exact ⟨edge, hedge, Or.inl hlt⟩
      · have := hshift _ _ heq
        exact ⟨edge, hedge, Or.inr ⟨heq, by linarith⟩⟩
    · rintro ⟨edge, hedge, hlt | ⟨heq, hlt⟩⟩
      · exact ⟨edge, hedge, Or.inl hlt⟩
      · have := hshift _ _ heq
        exact ⟨edge, hedge, Or.inr ⟨heq, by linarith⟩⟩
  refine ⟨?_, fun vertex hvertex edge hedge => (hle _ _).2
    (hstep.lexKey_le vertex ((hmove vertex).1 hvertex) edge hedge), fun vertex hvertex =>
    hstep.eq_of_not_hasLexMove vertex fun h => hvertex ((hmove vertex).2 h)⟩
  obtain ⟨vertex, hvertex⟩ := hstep.exists_hasLexMove
  exact ⟨vertex, (hmove vertex).2 hvertex⟩

/-- **Biases of one mean differ by one constant at vertices of equal mean** when the closed walks
of the strategy have pairwise distinct means: two such vertices reach the same closed walk. -/
theorem IsMeanBias.sub_bias_eq_of_hasDistinctCycleMeans [Fintype V]
    (h : IsMeanBias weight choice mean bias) (h' : IsMeanBias weight choice mean bias')
    (hdistinct : HasDistinctCycleMeans weight choice) {vertex vertex' : V}
    (hmean : mean vertex = mean vertex') :
    bias' vertex - bias vertex = bias' vertex' - bias vertex' := by
  have hu := iterate_card_sub_one_mem_periodicPts choice.next vertex
  have hu' := iterate_card_sub_one_mem_periodicPts choice.next vertex'
  have hcycle : choice.cycleMean weight (choice.next^[Fintype.card V - 1] vertex) =
      choice.cycleMean weight (choice.next^[Fintype.card V - 1] vertex') := by
    rw [← h.mean_eq_cycleMean, ← h.mean_eq_cycleMean, h.mean_iterate, h.mean_iterate, hmean]
  obtain ⟨k, hk⟩ := hdistinct _ hu _ hu' hcycle
  rw [← h.sub_bias_iterate h' (Fintype.card V - 1) vertex,
    ← h.sub_bias_iterate h' (Fintype.card V - 1) vertex', ← hk, h.sub_bias_iterate h' k]

/-- **Independence of the normalization.**  If the closed walks of a positional strategy have
pairwise distinct means, the lexicographic steps from it do not depend on which mean–bias pair is
used. -/
theorem isLexStep_iff_of_hasDistinctCycleMeans [Fintype V]
    (h : IsMeanBias weight choice mean bias) (h' : IsMeanBias weight choice mean' bias')
    (hdistinct : HasDistinctCycleMeans weight choice) :
    IsLexStep weight choice mean bias choice' ↔ IsLexStep weight choice mean' bias' choice' := by
  have hunique := h.mean_unique h'
  rw [hunique] at h' ⊢
  refine ⟨IsLexStep.of_sub_eq fun _ _ hmean =>
    h.sub_bias_eq_of_hasDistinctCycleMeans h' hdistinct hmean, IsLexStep.of_sub_eq fun _ _ hmean =>
    h'.sub_bias_eq_of_hasDistinctCycleMeans h hdistinct hmean⟩

/-- **The strict lexicographic maximizer does not depend on the normalization** when the closed
walks of the strategy have pairwise distinct means. -/
theorem isStrictLexMax_iff_of_hasDistinctCycleMeans [Fintype V]
    (h : IsMeanBias weight choice mean bias) (h' : IsMeanBias weight choice mean' bias')
    (hdistinct : HasDistinctCycleMeans weight choice) {vertex : V} :
    IsStrictLexMax weight mean bias choice' vertex ↔
      IsStrictLexMax weight mean' bias' choice' vertex := by
  have hunique := h.mean_unique h'
  rw [hunique] at h' ⊢
  have hlt : ∀ edge edge', lexKey G weight mean bias' edge < lexKey G weight mean bias' edge' ↔
      lexKey G weight mean bias edge < lexKey G weight mean bias edge' := by
    intro edge edge'
    rw [lexKey_lt_lexKey_iff, lexKey_lt_lexKey_iff]
    unfold appraisal
    constructor
    · rintro (hl | ⟨heq, hl⟩)
      · exact Or.inl hl
      · have := h.sub_bias_eq_of_hasDistinctCycleMeans h' hdistinct heq
        exact Or.inr ⟨heq, by linarith⟩
    · rintro (hl | ⟨heq, hl⟩)
      · exact Or.inl hl
      · have := h.sub_bias_eq_of_hasDistinctCycleMeans h' hdistinct heq
        exact Or.inr ⟨heq, by linarith⟩
  simp only [IsStrictLexMax, hlt]

/-- **A run does not depend on the normalization.**  If every positional strategy of a run of the
lexicographic rule has closed walks with pairwise distinct means, the same strategies form a run
with any other mean–bias pairs. -/
theorem IsLexRun.of_hasDistinctCycleMeans [Fintype V] {choice : ℕ → G.PositionalStrategy}
    {mean bias mean' bias' : ℕ → V → ℝ} {n : ℕ} (hrun : IsLexRun weight choice mean bias n)
    (h' : ∀ t ≤ n, IsMeanBias weight (choice t) (mean' t) (bias' t))
    (hdistinct : ∀ t < n, HasDistinctCycleMeans weight (choice t)) :
    IsLexRun weight choice mean' bias' n :=
  ⟨h', fun t ht => (isLexStep_iff_of_hasDistinctCycleMeans (hrun.isMeanBias t ht.le)
    (h' t ht.le) (hdistinct t ht)).1 (hrun.isLexStep t ht)⟩

/-! ### Forced steps and stationarity -/

/-- **A forced lexicographic step, vertex by vertex.**  Suppose that at every vertex the move of
`choice'` is the strict lexicographic maximizer, or the move of `choice` kept at the largest key.
If `choice' ≠ choice`, then `choice'` is a lexicographic step from `choice`, and every
lexicographic step from `choice` leads to `choice'`. -/
theorem isLexStep_and_forced_of_forall (h : IsMeanBias weight choice mean bias)
    (hv : ∀ vertex, IsLexChoice weight mean bias choice choice' vertex) (hne : choice' ≠ choice) :
    IsLexStep weight choice mean bias choice' ∧
      ∀ choice'', IsLexStep weight choice mean bias choice'' → choice'' = choice' := by
  have hmove : ∀ vertex,
      HasLexMove G weight mean bias vertex ↔ choice' vertex ≠ choice vertex := by
    intro vertex
    rcases hv vertex with hbest | ⟨heq, hle⟩
    · constructor
      · rintro ⟨edge, hedge, hlt⟩ heq
        rw [← h.lexKey_self] at hlt
        by_cases he : edge = (choice' vertex).1
        · rw [he, heq] at hlt
          exact lt_irrefl _ hlt
        · have := hbest edge hedge he
          rw [heq] at this
          exact lt_asymm hlt this
      · intro hne'
        refine ⟨(choice' vertex).1, (choice' vertex).2, ?_⟩
        have hne'' : (choice vertex).1 ≠ (choice' vertex).1 := fun he =>
          hne' (Subtype.ext he).symm
        have := hbest _ (choice vertex).2 hne''
        rwa [h.lexKey_self] at this
    · constructor
      · rintro ⟨edge, hedge, hlt⟩
        have := hle edge hedge
        rw [h.lexKey_self] at this
        exact absurd (hlt.trans_le this) (lt_irrefl _)
      · intro hne'
        exact absurd heq hne'
  have hbest : ∀ vertex, HasLexMove G weight mean bias vertex →
      IsStrictLexMax weight mean bias choice' vertex := by
    intro vertex hvertex
    rcases hv vertex with hbest | ⟨heq, _⟩
    · exact hbest
    · exact absurd heq ((hmove vertex).1 hvertex)
  have hstep : IsLexStep weight choice mean bias choice' := by
    refine ⟨?_, fun vertex hvertex edge hedge => ?_, fun vertex hvertex => ?_⟩
    · obtain ⟨vertex, hvertex⟩ : ∃ vertex, choice' vertex ≠ choice vertex := by
        by_contra hall
        exact hne (funext fun v => by_contra fun h => hall ⟨v, h⟩)
      exact ⟨vertex, (hmove vertex).2 hvertex⟩
    · by_cases he : edge = (choice' vertex).1
      · rw [he]
      · exact (hbest vertex hvertex edge hedge he).le
    · by_contra hne'
      exact hvertex ((hmove vertex).2 hne')
  refine ⟨hstep, fun choice'' hstep'' => funext fun vertex => ?_⟩
  by_cases hvertex : HasLexMove G weight mean bias vertex
  · by_contra hne'
    have hne'' : (choice'' vertex).1 ≠ (choice' vertex).1 := fun he => hne' (Subtype.ext he)
    have hlt := hbest vertex hvertex _ (choice'' vertex).2 hne''
    have hle := hstep''.lexKey_le vertex hvertex _ (choice' vertex).2
    exact absurd hle (not_le.2 hlt)
  · rw [hstep''.eq_of_not_hasLexMove vertex hvertex]
    by_contra hne'
    exact hvertex ((hmove vertex).2 (Ne.symm hne'))

/-- **A switching vertex has a unique maximizer.**  Where the move of `choice'` is a lexicographic
choice and differs from the move of `choice`, it is the strict lexicographic maximizer. -/
theorem IsLexChoice.isStrictLexMax_of_ne {vertex : V}
    (h : IsLexChoice weight mean bias choice choice' vertex)
    (hne : choice' vertex ≠ choice vertex) : IsStrictLexMax weight mean bias choice' vertex :=
  h.resolve_right fun hkept => hne hkept.1

/-- A lexicographic choice at a vertex depends only on the moves of the two strategies there. -/
theorem IsLexChoice.congr {choice₁ choice₁' : G.PositionalStrategy} {vertex : V}
    (h : choice vertex = choice₁ vertex) (h' : choice' vertex = choice₁' vertex)
    (hc : IsLexChoice weight mean bias choice choice' vertex) :
    IsLexChoice weight mean bias choice₁ choice₁' vertex := by
  simpa only [IsLexChoice, IsStrictLexMax, IsKeptLexMax, h, h'] using hc

/-- **The moves of largest target mean.**  At a vertex all of whose moves go to targets of mean
at most `μ`, where the move of `choice'` goes to a target of mean `μ`, a lexicographic choice for
the constant mean `μ` and a bias `bias'` agreeing with `bias` at the targets of mean `μ` is a
lexicographic choice for `mean` and `bias`: the moves to targets of smaller mean have smaller
keys, and the others are compared by their appraisals. -/
theorem isLexChoice_of_top {μ : ℝ} {bias' : V → ℝ} {vertex : V}
    (hle : ∀ edge, G.source edge = vertex → mean (G.target edge) ≤ μ)
    (hnext : mean (choice'.next vertex) = μ)
    (hagree : ∀ edge, G.source edge = vertex → mean (G.target edge) = μ →
      bias' (G.target edge) = bias (G.target edge))
    (h : IsLexChoice weight (fun _ => μ) bias' choice choice' vertex) :
    IsLexChoice weight mean bias choice choice' vertex := by
  have hkey : ∀ edge, G.source edge = vertex → mean (G.target edge) = μ →
      lexKey G weight mean bias edge = lexKey G weight (fun _ => μ) bias' edge := by
    intro edge hedge hmean
    unfold lexKey appraisal
    rw [hmean, hagree edge hedge hmean]
  have hsel : lexKey G weight mean bias (choice' vertex).1 =
      lexKey G weight (fun _ => μ) bias' (choice' vertex).1 :=
    hkey _ (choice' vertex).2 hnext
  have hlow : ∀ edge, mean (G.target edge) < μ →
      lexKey G weight mean bias edge < lexKey G weight mean bias (choice' vertex).1 := by
    intro edge hlt
    rw [lexKey_lt_lexKey_iff]
    exact Or.inl (hlt.trans_eq hnext.symm)
  rcases h with hbest | ⟨heq, hmax⟩
  · refine Or.inl fun edge hedge hne => ?_
    rcases (hle edge hedge).lt_or_eq with hlt | hmean
    · exact hlow edge hlt
    · rw [hkey edge hedge hmean, hsel]
      exact hbest edge hedge hne
  · refine Or.inr ⟨heq, fun edge hedge => ?_⟩
    rw [← heq]
    rcases (hle edge hedge).lt_or_eq with hlt | hmean
    · exact (hlow edge hlt).le
    · rw [hkey edge hedge hmean, hsel, heq]
      exact hmax edge hedge

/-! ### Lexicographic choices with ties in a set -/

/-- A lexicographic choice with ties in `T` implies a lexicographic choice. -/
theorem IsLexChoiceTie.isLexChoice {T : E → Prop} {vertex : V}
    (h : IsLexChoiceTie weight T mean bias choice choice' vertex) :
    IsLexChoice weight mean bias choice choice' vertex := by
  rcases h with h | ⟨heq, h⟩
  · exact Or.inl h
  · refine Or.inr ⟨heq, fun edge hedge => ?_⟩
    by_cases hne : edge = (choice vertex).1
    · rw [hne]
    · rcases h edge hedge hne with h | ⟨h, -⟩
      · exact h.le
      · exact h.le

/-- A lexicographic choice with ties in a set is one with ties in any larger set. -/
theorem IsLexChoiceTie.mono {T T' : E → Prop} {vertex : V} (hT : ∀ edge, T edge → T' edge)
    (h : IsLexChoiceTie weight T mean bias choice choice' vertex) :
    IsLexChoiceTie weight T' mean bias choice choice' vertex := by
  rcases h with h | ⟨heq, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨heq, fun edge hedge hne =>
      (h edge hedge hne).imp_right fun h' => ⟨h'.1, hT edge h'.2⟩⟩

/-- **The comparisons of a lexicographic choice with ties.**  Every move other than the move of
`choice'` has a smaller key, or the same key, lies in `T`, and the move is kept. -/
theorem IsLexChoiceTie.lexKey_lt_or {T : E → Prop} {vertex : V}
    (h : IsLexChoiceTie weight T mean bias choice choice' vertex) {edge : E}
    (hedge : G.source edge = vertex) (hne : edge ≠ (choice' vertex).1) :
    lexKey G weight mean bias edge < lexKey G weight mean bias (choice' vertex).1 ∨
      lexKey G weight mean bias edge = lexKey G weight mean bias (choice' vertex).1 ∧ T edge ∧
        choice' vertex = choice vertex := by
  rcases h with h | ⟨heq, h⟩
  · exact Or.inl (h edge hedge hne)
  · rw [heq] at hne
    rw [heq]
    exact (h edge hedge hne).imp_right fun h' => ⟨h'.1, h'.2, rfl⟩

/-- A lexicographic choice with ties depends only on the moves of the two strategies at its
vertex. -/
theorem IsLexChoiceTie.congr {T : E → Prop} {choice₁ choice₁' : G.PositionalStrategy} {vertex : V}
    (h : choice vertex = choice₁ vertex) (h' : choice' vertex = choice₁' vertex)
    (hc : IsLexChoiceTie weight T mean bias choice choice' vertex) :
    IsLexChoiceTie weight T mean bias choice₁ choice₁' vertex := by
  simpa only [IsLexChoiceTie, IsStrictLexMax, h, h'] using hc

/-- **The moves of largest target mean, with ties.**  As
`Maths.HowardIteration.isLexChoice_of_top`, for lexicographic choices with ties in a set. -/
theorem isLexChoiceTie_of_top {T : E → Prop} {μ : ℝ} {bias' : V → ℝ} {vertex : V}
    (hle : ∀ edge, G.source edge = vertex → mean (G.target edge) ≤ μ)
    (hnext : mean (choice'.next vertex) = μ)
    (hagree : ∀ edge, G.source edge = vertex → mean (G.target edge) = μ →
      bias' (G.target edge) = bias (G.target edge))
    (h : IsLexChoiceTie weight T (fun _ => μ) bias' choice choice' vertex) :
    IsLexChoiceTie weight T mean bias choice choice' vertex := by
  have hkey : ∀ edge, G.source edge = vertex → mean (G.target edge) = μ →
      lexKey G weight mean bias edge = lexKey G weight (fun _ => μ) bias' edge := by
    intro edge hedge hmean
    unfold lexKey appraisal
    rw [hmean, hagree edge hedge hmean]
  have hsel : lexKey G weight mean bias (choice' vertex).1 =
      lexKey G weight (fun _ => μ) bias' (choice' vertex).1 :=
    hkey _ (choice' vertex).2 hnext
  have hlow : ∀ edge, mean (G.target edge) < μ →
      lexKey G weight mean bias edge < lexKey G weight mean bias (choice' vertex).1 := by
    intro edge hlt
    rw [lexKey_lt_lexKey_iff]
    exact Or.inl (hlt.trans_eq hnext.symm)
  rcases h with hbest | ⟨heq, hmax⟩
  · refine Or.inl fun edge hedge hne => ?_
    rcases (hle edge hedge).lt_or_eq with hlt | hmean
    · exact hlow edge hlt
    · rw [hkey edge hedge hmean, hsel]
      exact hbest edge hedge hne
  · refine Or.inr ⟨heq, fun edge hedge hne => ?_⟩
    rw [← heq]
    rcases (hle edge hedge).lt_or_eq with hlt | hmean
    · exact Or.inl (hlow edge hlt)
    · rw [hkey edge hedge hmean, hsel, heq]
      exact hmax edge hedge hne

/-- **Stationarity.**  With no mean move and no bias move there is no lexicographic step. -/
theorem not_isLexStep (hmean : ∀ vertex, ¬HasMeanMove G mean vertex)
    (hbias : ∀ vertex, ¬HasBiasMove G weight mean bias vertex) :
    ¬IsLexStep weight choice mean bias choice' := by
  intro hstep
  obtain ⟨vertex, hvertex⟩ := hstep.exists_hasLexMove
  rcases hasLexMove_iff.1 hvertex with h | h
  · exact hmean vertex h
  · exact hbias vertex h

/-! ### Changing a strategy at a vertex without predecessors -/

section Update

variable [DecidableEq V] {vertex : V} (edge : {edge : E // G.source edge = vertex})

/-- **A mean–bias pair after a change at a vertex without predecessors.**  If no move of the
strategy enters `vertex` and its new move leaves it for a target of its mean, changing the move at
`vertex` changes the bias only there, to the appraisal of the new move. -/
theorem IsMeanBias.update (h : IsMeanBias weight choice mean bias)
    (hnext : ∀ w, choice.next w ≠ vertex) (htarget : G.target edge.1 ≠ vertex)
    (hmean : mean (G.target edge.1) = mean vertex) :
    IsMeanBias weight (Function.update choice vertex edge : G.PositionalStrategy) mean
      (Function.update bias vertex (weight edge.1 - mean vertex + bias (G.target edge.1))) := by
  refine ⟨fun w => ?_, fun w => ?_⟩ <;> simp only [PositionalStrategy.next]
  · by_cases hw : w = vertex
    · rw [hw, Function.update_self]
      exact hmean
    · rw [Function.update_of_ne hw]
      exact h.mean_next w
  · by_cases hw : w = vertex
    · rw [hw, Function.update_self, Function.update_self, Function.update_of_ne htarget]
    · rw [Function.update_of_ne hw, Function.update_of_ne hw,
        Function.update_of_ne (show G.target (choice w).1 ≠ vertex from hnext w)]
      exact h.bias_eq w

/-- After a change at a vertex without predecessors, the plays from the other vertices are
unchanged. -/
theorem iterate_next_update_of_ne (hnext : ∀ w, choice.next w ≠ vertex) {w : V}
    (hw : w ≠ vertex) (m : ℕ) :
    (PositionalStrategy.next (Function.update choice vertex edge))^[m] w = choice.next^[m] w := by
  induction m generalizing w with
  | zero => rfl
  | succ m ih =>
    have hstep : PositionalStrategy.next (Function.update choice vertex edge) w =
        choice.next w := by
      simp only [PositionalStrategy.next]
      rw [Function.update_of_ne hw]
    rw [iterate_succ_apply, iterate_succ_apply, hstep, ih (hnext w)]

/-- **One terminal vertex after a change.**  If every play of the strategy reaches `v₀` and no
move enters `vertex`, every play of the strategy changed at `vertex` reaches `v₀`. -/
theorem exists_iterate_next_update_eq (hnext : ∀ w, choice.next w ≠ vertex)
    (htarget : G.target edge.1 ≠ vertex) {v₀ : V} (h : ∀ w, ∃ m, choice.next^[m] w = v₀)
    (w : V) : ∃ m, (PositionalStrategy.next (Function.update choice vertex edge))^[m] w = v₀ := by
  by_cases hw : w = vertex
  · obtain ⟨m, hm⟩ := h (G.target edge.1)
    refine ⟨m + 1, ?_⟩
    have hstep : PositionalStrategy.next (Function.update choice vertex edge) w =
        G.target edge.1 := by
      simp only [PositionalStrategy.next]
      rw [hw, Function.update_self]
    rw [iterate_succ_apply, hstep, iterate_next_update_of_ne edge hnext htarget, hm]
  · obtain ⟨m, hm⟩ := h w
    exact ⟨m, by rw [iterate_next_update_of_ne edge hnext hw, hm]⟩

/-- A lexicographic choice at a vertex does not see the bias at a vertex that none of its moves
enters. -/
theorem isLexChoice_update_iff {x w : V} {c : ℝ}
    (hx : ∀ edge, G.source edge = w → G.target edge ≠ x) :
    IsLexChoice weight mean (Function.update bias x c) choice choice' w ↔
      IsLexChoice weight mean bias choice choice' w := by
  have hkey : ∀ edge, G.source edge = w →
      lexKey G weight mean (Function.update bias x c) edge = lexKey G weight mean bias edge := by
    intro edge hedge
    simp only [lexKey, appraisal, Function.update_of_ne (hx edge hedge)]
  simp only [IsLexChoice, IsStrictLexMax, IsKeptLexMax]
  constructor
  · rintro (h | ⟨heq, h⟩)
    · exact Or.inl fun e he hne => by
        rw [← hkey e he, ← hkey _ (choice' w).2]
        exact h e he hne
    · exact Or.inr ⟨heq, fun e he => by
        rw [← hkey e he, ← hkey _ (choice w).2]
        exact h e he⟩
  · rintro (h | ⟨heq, h⟩)
    · exact Or.inl fun e he hne => by
        rw [hkey e he, hkey _ (choice' w).2]
        exact h e he hne
    · exact Or.inr ⟨heq, fun e he => by
        rw [hkey e he, hkey _ (choice w).2]
        exact h e he⟩

/-- A lexicographic choice with ties at a vertex does not see the bias at a vertex that none of
its moves enters. -/
theorem isLexChoiceTie_update_iff {T : E → Prop} {x w : V} {c : ℝ}
    (hx : ∀ edge, G.source edge = w → G.target edge ≠ x) :
    IsLexChoiceTie weight T mean (Function.update bias x c) choice choice' w ↔
      IsLexChoiceTie weight T mean bias choice choice' w := by
  have hkey : ∀ edge, G.source edge = w →
      lexKey G weight mean (Function.update bias x c) edge = lexKey G weight mean bias edge := by
    intro edge hedge
    simp only [lexKey, appraisal, Function.update_of_ne (hx edge hedge)]
  simp only [IsLexChoiceTie, IsStrictLexMax]
  constructor
  · rintro (h | ⟨heq, h⟩)
    · exact Or.inl fun e he hne => by
        rw [← hkey e he, ← hkey _ (choice' w).2]
        exact h e he hne
    · exact Or.inr ⟨heq, fun e he hne => by
        rw [← hkey e he, ← hkey _ (choice w).2]
        exact h e he hne⟩
  · rintro (h | ⟨heq, h⟩)
    · exact Or.inl fun e he hne => by
        rw [hkey e he, hkey _ (choice' w).2]
        exact h e he hne
    · exact Or.inr ⟨heq, fun e he hne => by
        rw [hkey e he, hkey _ (choice w).2]
        exact h e he hne⟩

end Update

/-! ### Forced runs -/

section ForcedRun

variable [Fintype V] {π : ℕ → G.PositionalStrategy} {η x : ℕ → V → ℝ} {T : ℕ}
  {choice : ℕ → G.PositionalStrategy} {mean bias : ℕ → V → ℝ} {n : ℕ}

/-- **A run of forced steps is the only run.**  Let `π 0, …, π T` have mean–bias pairs `η, x`
and closed walks of distinct means, let every lexicographic step from `π t` lead to `π (t + 1)`
for `t < T`, and let no lexicographic step leave `π T`.  Then every run of the lexicographic rule
starting at `π 0`, with any mean–bias pairs, has at most `T` steps and follows `π`. -/
theorem IsLexRun.eq_of_forced (hpair : ∀ t ≤ T, IsMeanBias weight (π t) (η t) (x t))
    (hdistinct : ∀ t ≤ T, HasDistinctCycleMeans weight (π t))
    (hforced : ∀ t < T, ∀ choice', IsLexStep weight (π t) (η t) (x t) choice' →
      choice' = π (t + 1))
    (hstop : ∀ choice', ¬IsLexStep weight (π T) (η T) (x T) choice')
    (hrun : IsLexRun weight choice mean bias n) (hstart : choice 0 = π 0) :
    n ≤ T ∧ ∀ t ≤ n, choice t = π t := by
  have key : ∀ t ≤ n, t ≤ T ∧ choice t = π t := by
    intro t
    induction t with
    | zero => exact fun _ => ⟨Nat.zero_le _, hstart⟩
    | succ t ih =>
      intro ht
      obtain ⟨htT, heq⟩ := ih (by omega)
      have hstep := hrun.isLexStep t (by omega)
      have hpair' := hrun.isMeanBias t (by omega)
      rw [heq] at hstep hpair'
      have hstep' := (isLexStep_iff_of_hasDistinctCycleMeans hpair' (hpair t htT)
        (hdistinct t htT)).1 hstep
      rcases Nat.lt_or_ge t T with hlt | hge
      · exact ⟨hlt, hforced t hlt _ hstep'⟩
      · exact absurd (by rwa [show t = T by omega] at hstep') (hstop _)
  exact ⟨(key n le_rfl).1, fun t ht => (key t ht).2⟩

/-- **A run that stops has exactly `T` steps.**  Under the hypotheses of
`Maths.HowardIteration.IsLexRun.eq_of_forced`, if moreover each `π t` steps to `π (t + 1)` for
`t < T`, then every run of the lexicographic rule from `π 0` whose last strategy admits no step
has exactly `T` steps. -/
theorem IsLexRun.length_eq_of_forced (hpair : ∀ t ≤ T, IsMeanBias weight (π t) (η t) (x t))
    (hdistinct : ∀ t ≤ T, HasDistinctCycleMeans weight (π t))
    (hsteps : ∀ t < T, IsLexStep weight (π t) (η t) (x t) (π (t + 1)))
    (hforced : ∀ t < T, ∀ choice', IsLexStep weight (π t) (η t) (x t) choice' →
      choice' = π (t + 1))
    (hstop : ∀ choice', ¬IsLexStep weight (π T) (η T) (x T) choice')
    (hrun : IsLexRun weight choice mean bias n) (hstart : choice 0 = π 0)
    (hlast : ∀ choice', ¬IsLexStep weight (choice n) (mean n) (bias n) choice') : n = T := by
  obtain ⟨hle, heq⟩ := hrun.eq_of_forced hpair hdistinct hforced hstop hstart
  by_contra hne
  have hlt : n < T := lt_of_le_of_ne hle hne
  have hpair' := hrun.isMeanBias n le_rfl
  rw [heq n le_rfl] at hpair' hlast
  exact hlast _ ((isLexStep_iff_of_hasDistinctCycleMeans hpair' (hpair n hle)
    (hdistinct n hle)).2 (hsteps n hlt))

end ForcedRun

/-! ### Comparison with the two-case rule -/

/-- **Without mean moves the lexicographic step is the bias step.**  If no vertex has a move to a
target of larger mean, the lexicographic steps are exactly the bias steps. -/
theorem isLexStep_iff_isBiasStep (hmean : ∀ vertex, ¬HasMeanMove G mean vertex) :
    IsLexStep weight choice mean bias choice' ↔ IsBiasStep weight choice mean bias choice' := by
  have hmove : ∀ vertex, HasLexMove G weight mean bias vertex ↔
      HasBiasMove G weight mean bias vertex := fun vertex => by
    rw [hasLexMove_iff, or_iff_right (hmean vertex)]
  have hle : ∀ edge, mean (G.target edge) ≤ mean (G.source edge) := fun edge =>
    not_lt.1 fun hlt => hmean _ ⟨edge, rfl, hlt⟩
  have hnext : ∀ vertex, mean (choice'.next vertex) ≤ mean vertex := fun vertex => by
    have := hle (choice' vertex).1
    rwa [(choice' vertex).2] at this
  constructor
  · intro hstep
    have hmean_next : ∀ vertex, HasBiasMove G weight mean bias vertex →
        mean (choice'.next vertex) = mean vertex := by
      rintro vertex ⟨edge, hedge, heq, hlt⟩
      refine le_antisymm (hnext vertex) ?_
      have := hstep.lexKey_le vertex ((hmove vertex).2 ⟨edge, hedge, heq, hlt⟩) edge hedge
      rcases lexKey_le_lexKey_iff.1 this with h | ⟨h, -⟩
      · exact (heq.symm.trans_lt h).le
      · exact (heq.symm.trans h).le
    refine ⟨hmean, ?_, hmean_next, fun vertex hvertex edge hedge hedge' => ?_,
      fun vertex hvertex => hstep.eq_of_not_hasLexMove vertex fun h => hvertex ((hmove _).1 h)⟩
    · obtain ⟨vertex, hvertex⟩ := hstep.exists_hasLexMove
      exact ⟨vertex, (hmove vertex).1 hvertex⟩
    · have := hstep.lexKey_le vertex ((hmove vertex).2 hvertex) edge hedge
      rcases lexKey_le_lexKey_iff.1 this with h | ⟨-, h⟩
      · have h' : mean (G.target edge) = mean (G.target (choice' vertex).1) :=
          hedge'.trans (hmean_next vertex hvertex).symm
        rw [h'] at h
        exact absurd h (lt_irrefl _)
      · exact h
  · intro hstep
    refine ⟨?_, fun vertex hvertex edge hedge => ?_,
      fun vertex hvertex => hstep.eq_of_not_hasBiasMove vertex fun h => hvertex ((hmove _).2 h)⟩
    · obtain ⟨vertex, hvertex⟩ := hstep.exists_hasBiasMove
      exact ⟨vertex, (hmove vertex).2 hvertex⟩
    · have hbias := (hmove vertex).1 hvertex
      have hsel := hstep.mean_next_of_hasBiasMove vertex hbias
      have hedge_le := hle edge
      rw [hedge] at hedge_le
      rw [lexKey_le_lexKey_iff]
      change mean (G.target edge) < mean (choice'.next vertex) ∨
        mean (G.target edge) = mean (choice'.next vertex) ∧ _
      rw [hsel]
      rcases hedge_le.lt_or_eq with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, hstep.appraisal_le_of_hasBiasMove vertex hbias edge hedge heq⟩

/-- **At a constant mean the lexicographic step is the step of the two-case rule.** -/
theorem isLexStep_const_iff {μ : ℝ} :
    IsLexStep weight choice (fun _ => μ) bias choice' ↔
      IsStep weight choice (fun _ => μ) bias choice' := by
  have hmean : ∀ vertex, ¬HasMeanMove G (fun _ => μ) vertex :=
    fun _ ⟨_, _, hlt⟩ => lt_irrefl μ hlt
  rw [isLexStep_iff_isBiasStep hmean]
  refine ⟨Or.inr, fun h => h.elim (fun hstep => ?_) id⟩
  obtain ⟨vertex, hvertex⟩ := hstep.exists_hasMeanMove
  exact absurd hvertex (hmean vertex)

/-- At a constant mean the strict lexicographic maximizer is the move of strictly largest
appraisal. -/
theorem isStrictLexMax_const_iff {μ : ℝ} {vertex : V} :
    IsStrictLexMax weight (fun _ => μ) bias choice' vertex ↔
      ∀ edge, G.source edge = vertex → edge ≠ (choice' vertex).1 →
        appraisal G weight (fun _ => μ) bias edge <
          appraisal G weight (fun _ => μ) bias (choice' vertex).1 := by
  simp only [IsStrictLexMax, lexKey_lt_lexKey_iff, lt_irrefl, true_and, false_or]

/-- At a constant mean the keys compare as the appraisals. -/
theorem lexKey_const_lt_iff {μ : ℝ} {edge edge' : E} :
    lexKey G weight (fun _ => μ) bias edge < lexKey G weight (fun _ => μ) bias edge' ↔
      appraisal G weight (fun _ => μ) bias edge < appraisal G weight (fun _ => μ) bias edge' := by
  simp only [lexKey_lt_lexKey_iff, lt_irrefl, true_and, false_or]

/-- At a constant mean two keys agree exactly when the appraisals agree. -/
theorem lexKey_const_eq_iff {μ : ℝ} {edge edge' : E} :
    lexKey G weight (fun _ => μ) bias edge = lexKey G weight (fun _ => μ) bias edge' ↔
      appraisal G weight (fun _ => μ) bias edge = appraisal G weight (fun _ => μ) bias edge' := by
  simp only [lexKey, toLex_inj, Prod.mk.injEq, true_and]

/-- At a constant mean the move kept at the largest key is the move of largest appraisal. -/
theorem isKeptLexMax_const_iff {μ : ℝ} {vertex : V} :
    IsKeptLexMax weight (fun _ => μ) bias choice choice' vertex ↔
      choice' vertex = choice vertex ∧ ∀ edge, G.source edge = vertex →
        appraisal G weight (fun _ => μ) bias edge ≤
          appraisal G weight (fun _ => μ) bias (choice vertex).1 := by
  simp only [IsKeptLexMax, lexKey_le_lexKey_iff, lt_irrefl, true_and, false_or]

end Maths.HowardIteration
