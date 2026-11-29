/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.StrategyIteration.HowardIteration

/-!
# Forced runs of Howard's algorithm and positive affine changes of weights

A step of Howard's algorithm (`Maths.HowardIteration.IsStep`) is a relation: it admits every
choice the rule allows.  This file gives criteria under which the step from a positional strategy
is *forced*, that is, every step leads to one prescribed strategy, and deduces that a run made of
forced steps is the only run.

* **Forced bias steps** (`Maths.HowardIteration.IsBiasStep.eq_of_forall`): if every vertex with a
  bias move has a move to a target of its own mean whose appraisal strictly exceeds that of every
  other such move, and the prescribed strategy takes that move there and keeps the others, every
  bias step leads to it.
* **Forced mean steps** (`Maths.HowardIteration.IsMeanStep.eq_of_forall`): likewise with a unique
  move of largest target mean at every vertex having a mean move.
* **Stationarity** (`Maths.HowardIteration.not_isStep`): with no mean move and no bias move there
  is no step.
* **Forced steps vertex by vertex** (`Maths.HowardIteration.isStep_and_forced_of_biasChoice`,
  `Maths.HowardIteration.isStep_and_forced_of_meanChoice`): for a constant mean, if at every vertex
  the new strategy takes the move of strictly largest appraisal, or keeps its move when no move
  has an appraisal above the bias, and the strategies differ, the new strategy is a bias step and
  every step leads to it; likewise for mean steps, with target means.
* **Forced runs** (`Maths.HowardIteration.IsRun.eq_of_forced`): let `π 0, …, π T` be positional
  strategies with mean–bias pairs, each with closed walks of distinct means, such that every step
  from `π t` leads to `π (t + 1)` for `t < T` and no step leaves `π T`.  Then every run starting
  at `π 0` has at most `T` steps and follows `π`; by the independence of the normalization
  (`Maths.HowardIteration.isStep_iff_of_hasDistinctCycleMeans`) its own mean–bias pairs are
  arbitrary.  A run that stops, because its last strategy admits no step, has exactly `T` steps
  (`Maths.HowardIteration.IsRun.length_eq_of_forced`).

**Positive affine changes of weights.**  For `a > 0` and real `c`, the weights `a w + c` have
the mean–bias pairs `(a η + c, a x)` of the pairs `(η, x)` of `w`
(`Maths.HowardIteration.IsMeanBias.affine`), every appraisal is multiplied by `a`
(`Maths.HowardIteration.appraisal_affine`), and the steps, the inherited biases and the runs are
the same (`Maths.HowardIteration.isStep_affine_iff`, `Maths.HowardIteration.isRun_affine_iff`).
Every mean–bias pair of `a w + c` is of this form
(`Maths.HowardIteration.IsMeanBias.of_affine`), so the runs of the two weight functions have the
same sequences of strategies.

## Main results

* `Maths.HowardIteration.IsBiasStep.eq_of_forall`, `Maths.HowardIteration.IsMeanStep.eq_of_forall`,
  `Maths.HowardIteration.not_isStep`: forced steps and stationarity.
* `Maths.HowardIteration.isStep_and_forced_of_biasChoice`,
  `Maths.HowardIteration.isStep_and_forced_of_meanChoice`: **forced steps vertex by vertex**.
* `Maths.HowardIteration.IsRun.eq_of_forced`, `Maths.HowardIteration.IsRun.length_eq_of_forced`:
  **a run of forced steps is the only run**.
* `Maths.HowardIteration.IsMeanBias.affine`, `Maths.HowardIteration.IsMeanBias.of_affine`,
  `Maths.HowardIteration.appraisal_affine`, `Maths.HowardIteration.isStep_affine_iff`,
  `Maths.HowardIteration.inheritsBias_affine_iff`, `Maths.HowardIteration.isRun_affine_iff`,
  `Maths.HowardIteration.isStep_of_affine`, `Maths.HowardIteration.isRun_of_affine`:
  **invariance under positive affine changes of weights**.

## Tags

Howard's algorithm, policy iteration, forced run, lower bound, affine invariance
-/

@[expose] public section

noncomputable section

namespace Maths.HowardIteration

open Function EdgeGraph EdgeGraph.PositionalStrategy

universe uV uE

variable {V : Type uV} {E : Type uE} {G : EdgeGraph V E} {weight : E → ℝ}
  {choice choice' choice'' : G.PositionalStrategy} {mean bias : V → ℝ}

/-! ### Forced steps -/

/-- **A forced bias step.**  Suppose every vertex with a bias move takes, in `choice'`, a move to
a target of its own mean whose appraisal strictly exceeds that of every other move to a target of
its mean, and every other vertex keeps its move in `choice'`.  Then every bias step from `choice`
leads to `choice'`. -/
theorem IsBiasStep.eq_of_forall
    (hmean : ∀ vertex, HasBiasMove G weight mean bias vertex →
      mean (choice'.next vertex) = mean vertex)
    (hbest : ∀ vertex, HasBiasMove G weight mean bias vertex → ∀ edge, G.source edge = vertex →
      mean (G.target edge) = mean vertex → edge ≠ (choice' vertex).1 →
        appraisal G weight mean bias edge < appraisal G weight mean bias (choice' vertex).1)
    (hkeep : ∀ vertex, ¬HasBiasMove G weight mean bias vertex → choice' vertex = choice vertex)
    (hstep : IsBiasStep weight choice mean bias choice'') : choice'' = choice' := by
  funext vertex
  by_cases hvertex : HasBiasMove G weight mean bias vertex
  · by_contra hne
    have hne' : (choice'' vertex).1 ≠ (choice' vertex).1 := fun h => hne (Subtype.ext h)
    have hlt := hbest vertex hvertex _ (choice'' vertex).2
      (hstep.mean_next_of_hasBiasMove vertex hvertex) hne'
    have hle := hstep.appraisal_le_of_hasBiasMove vertex hvertex _ (choice' vertex).2
      (hmean vertex hvertex)
    exact absurd hle (not_le.2 hlt)
  · rw [hstep.eq_of_not_hasBiasMove vertex hvertex, hkeep vertex hvertex]

/-- **A forced mean step.**  Suppose every vertex with a mean move takes, in `choice'`, a move
whose target mean strictly exceeds that of every other move out of it, and every other vertex
keeps its move in `choice'`.  Then every mean step from `choice` leads to `choice'`. -/
theorem IsMeanStep.eq_of_forall
    (hbest : ∀ vertex, HasMeanMove G mean vertex → ∀ edge, G.source edge = vertex →
      edge ≠ (choice' vertex).1 → mean (G.target edge) < mean (choice'.next vertex))
    (hkeep : ∀ vertex, ¬HasMeanMove G mean vertex → choice' vertex = choice vertex)
    (hstep : IsMeanStep choice mean choice'') : choice'' = choice' := by
  funext vertex
  by_cases hvertex : HasMeanMove G mean vertex
  · by_contra hne
    have hne' : (choice'' vertex).1 ≠ (choice' vertex).1 := fun h => hne (Subtype.ext h)
    have hlt := hbest vertex hvertex _ (choice'' vertex).2 hne'
    have hle := hstep.le_mean_next vertex hvertex _ (choice' vertex).2
    exact absurd hle (not_le.2 hlt)
  · rw [hstep.eq_of_not_hasMeanMove vertex hvertex, hkeep vertex hvertex]

/-- **Stationarity.**  With no mean move and no bias move there is no step. -/
theorem not_isStep (hmean : ∀ vertex, ¬HasMeanMove G mean vertex)
    (hbias : ∀ vertex, ¬HasBiasMove G weight mean bias vertex) :
    ¬IsStep weight choice mean bias choice' := by
  rintro (hstep | hstep)
  · obtain ⟨vertex, hvertex⟩ := hstep.exists_hasMeanMove
    exact hmean vertex hvertex
  · obtain ⟨vertex, hvertex⟩ := hstep.exists_hasBiasMove
    exact hbias vertex hvertex

/-- **A forced bias step, vertex by vertex.**  For a constant mean `μ`, suppose that at every
vertex the move of `choice'` has a strictly larger appraisal than every other move out of it, or
`choice'` keeps the move of `choice` and no move out of the vertex has an appraisal above its
bias.  If `choice' ≠ choice`, then `choice'` is a bias step from `choice`, and every step from
`choice` leads to `choice'`. -/
theorem isStep_and_forced_of_biasChoice {μ : ℝ}
    (h : IsMeanBias weight choice (fun _ => μ) bias)
    (hv : ∀ vertex,
      (∀ edge, G.source edge = vertex → edge ≠ (choice' vertex).1 →
        appraisal G weight (fun _ => μ) bias edge <
          appraisal G weight (fun _ => μ) bias (choice' vertex).1) ∨
      (choice' vertex = choice vertex ∧ ∀ edge, G.source edge = vertex →
        appraisal G weight (fun _ => μ) bias edge ≤ bias vertex))
    (hne : choice' ≠ choice) :
    IsStep weight choice (fun _ => μ) bias choice' ∧
      ∀ choice'', IsStep weight choice (fun _ => μ) bias choice'' → choice'' = choice' := by
  have hmove : ∀ vertex,
      HasBiasMove G weight (fun _ => μ) bias vertex ↔ choice' vertex ≠ choice vertex := by
    intro vertex
    rcases hv vertex with hbest | ⟨heq, hle⟩
    · constructor
      · rintro ⟨edge, hedge, -, hlt⟩ heq
        by_cases he : edge = (choice' vertex).1
        · rw [he, heq, h.appraisal_self] at hlt
          exact lt_irrefl _ hlt
        · have := hbest edge hedge he
          rw [heq, h.appraisal_self] at this
          linarith
      · intro hne'
        refine ⟨(choice' vertex).1, (choice' vertex).2, rfl, ?_⟩
        have hne'' : (choice vertex).1 ≠ (choice' vertex).1 := fun he => hne' (Subtype.ext he).symm
        have := hbest _ (choice vertex).2 hne''
        rwa [h.appraisal_self] at this
    · constructor
      · rintro ⟨edge, hedge, -, hlt⟩
        exact absurd (hle edge hedge) (not_le.2 hlt)
      · intro hne'
        exact absurd heq hne'
  have hbias : IsBiasStep weight choice (fun _ => μ) bias choice' := by
    refine ⟨fun vertex ⟨edge, _, hlt⟩ => lt_irrefl _ hlt, ?_, fun _ _ => rfl, ?_, ?_⟩
    · obtain ⟨vertex, hvertex⟩ : ∃ vertex, choice' vertex ≠ choice vertex := by
        by_contra hall
        exact hne (funext fun v => by_contra fun h => hall ⟨v, h⟩)
      exact ⟨vertex, (hmove vertex).2 hvertex⟩
    · intro vertex hvertex edge hedge _
      rcases hv vertex with hbest | ⟨heq, _⟩
      · by_cases he : edge = (choice' vertex).1
        · rw [he]
        · exact (hbest edge hedge he).le
      · exact absurd heq ((hmove vertex).1 hvertex)
    · intro vertex hvertex
      by_contra hne'
      exact hvertex ((hmove vertex).2 hne')
  refine ⟨Or.inr hbias, fun choice'' hstep => ?_⟩
  rcases hstep with hmean | hstep
  · obtain ⟨vertex, edge, _, hlt⟩ := hmean.exists_hasMeanMove
    exact absurd hlt (lt_irrefl μ)
  · refine hstep.eq_of_forall (fun _ _ => rfl) (fun vertex hvertex edge hedge _ he => ?_)
      (fun vertex hvertex => ?_)
    · rcases hv vertex with hbest | ⟨heq, _⟩
      · exact hbest edge hedge he
      · exact absurd heq ((hmove vertex).1 hvertex)
    · by_contra hne'
      exact hvertex ((hmove vertex).2 hne')

/-- **A forced mean step, vertex by vertex.**  Suppose that at every vertex the move of `choice'`
goes to a target of larger mean and of strictly larger mean than every other move out of it, or
`choice'` keeps the move of `choice` and no move out of the vertex goes to a target of larger
mean.  If some vertex is of the first kind, then `choice'` is a mean step from `choice`, and every
step from `choice` leads to `choice'`. -/
theorem isStep_and_forced_of_meanChoice
    (hv : ∀ vertex,
      (mean vertex < mean (choice'.next vertex) ∧ ∀ edge, G.source edge = vertex →
        edge ≠ (choice' vertex).1 → mean (G.target edge) < mean (choice'.next vertex)) ∨
      (choice' vertex = choice vertex ∧ ∀ edge, G.source edge = vertex →
        mean (G.target edge) ≤ mean vertex))
    (hex : ∃ vertex, mean vertex < mean (choice'.next vertex)) :
    IsStep weight choice mean bias choice' ∧
      ∀ choice'', IsStep weight choice mean bias choice'' → choice'' = choice' := by
  have hmove : ∀ vertex, HasMeanMove G mean vertex ↔ mean vertex < mean (choice'.next vertex) := by
    intro vertex
    constructor
    · rintro ⟨edge, hedge, hlt⟩
      rcases hv vertex with ⟨hup, _⟩ | ⟨_, hle⟩
      · exact hup
      · exact absurd (hle edge hedge) (not_le.2 hlt)
    · intro hlt
      exact ⟨(choice' vertex).1, (choice' vertex).2, hlt⟩
  have hfirst : ∀ vertex, HasMeanMove G mean vertex → ∀ edge, G.source edge = vertex →
      edge ≠ (choice' vertex).1 → mean (G.target edge) < mean (choice'.next vertex) := by
    intro vertex hvertex
    rcases hv vertex with ⟨_, hbest⟩ | ⟨_, hle⟩
    · exact hbest
    · exact absurd ((hmove vertex).1 hvertex) (not_lt.2 (hle _ (choice' vertex).2))
  have hkeep : ∀ vertex, ¬HasMeanMove G mean vertex → choice' vertex = choice vertex := by
    intro vertex hvertex
    rcases hv vertex with ⟨hup, _⟩ | ⟨heq, _⟩
    · exact absurd ((hmove vertex).2 hup) hvertex
    · exact heq
  have hmean : IsMeanStep choice mean choice' := by
    refine ⟨?_, fun vertex hvertex edge hedge => ?_, hkeep⟩
    · obtain ⟨vertex, hvertex⟩ := hex
      exact ⟨vertex, (hmove vertex).2 hvertex⟩
    · by_cases he : edge = (choice' vertex).1
      · rw [he]
        rfl
      · exact (hfirst vertex hvertex edge hedge he).le
  refine ⟨Or.inl hmean, fun choice'' hstep => ?_⟩
  rcases hstep with hstep | hstep
  · exact hstep.eq_of_forall hfirst hkeep
  · obtain ⟨vertex, hvertex⟩ := hex
    exact absurd ((hmove vertex).2 hvertex) (hstep.not_hasMeanMove vertex)

/-! ### Forced runs -/

section ForcedRun

variable [Fintype V] {π : ℕ → G.PositionalStrategy} {η x : ℕ → V → ℝ} {T : ℕ}
  {choice : ℕ → G.PositionalStrategy} {mean bias : ℕ → V → ℝ} {n : ℕ}

/-- **A run of forced steps is the only run.**  Let `π 0, …, π T` have mean–bias pairs `η, x`
and closed walks of distinct means, let every step from `π t` lead to `π (t + 1)` for `t < T`,
and let no step leave `π T`.  Then every run starting at `π 0`, with any mean–bias pairs, has at
most `T` steps and follows `π`. -/
theorem IsRun.eq_of_forced (hpair : ∀ t ≤ T, IsMeanBias weight (π t) (η t) (x t))
    (hdistinct : ∀ t ≤ T, HasDistinctCycleMeans weight (π t))
    (hforced : ∀ t < T, ∀ choice', IsStep weight (π t) (η t) (x t) choice' →
      choice' = π (t + 1))
    (hstop : ∀ choice', ¬IsStep weight (π T) (η T) (x T) choice')
    (hrun : IsRun weight choice mean bias n) (hstart : choice 0 = π 0) :
    n ≤ T ∧ ∀ t ≤ n, choice t = π t := by
  have key : ∀ t ≤ n, t ≤ T ∧ choice t = π t := by
    intro t
    induction t with
    | zero => exact fun _ => ⟨Nat.zero_le _, hstart⟩
    | succ t ih =>
      intro ht
      obtain ⟨htT, heq⟩ := ih (by omega)
      have hstep := hrun.isStep t (by omega)
      have hpair' := hrun.isMeanBias t (by omega)
      rw [heq] at hstep hpair'
      have hstep' := (isStep_iff_of_hasDistinctCycleMeans hpair' (hpair t htT)
        (hdistinct t htT)).1 hstep
      rcases Nat.lt_or_ge t T with hlt | hge
      · exact ⟨hlt, hforced t hlt _ hstep'⟩
      · exact absurd (by rwa [show t = T by omega] at hstep') (hstop _)
  refine ⟨?_, fun t ht => (key t ht).2⟩
  exact (key n le_rfl).1

/-- **A run that stops has exactly `T` steps.**  Under the hypotheses of
`Maths.HowardIteration.IsRun.eq_of_forced`, if moreover each `π t` steps to `π (t + 1)` for
`t < T`, then every run from `π 0` whose last strategy admits no step has exactly `T` steps. -/
theorem IsRun.length_eq_of_forced (hpair : ∀ t ≤ T, IsMeanBias weight (π t) (η t) (x t))
    (hdistinct : ∀ t ≤ T, HasDistinctCycleMeans weight (π t))
    (hsteps : ∀ t < T, IsStep weight (π t) (η t) (x t) (π (t + 1)))
    (hforced : ∀ t < T, ∀ choice', IsStep weight (π t) (η t) (x t) choice' →
      choice' = π (t + 1))
    (hstop : ∀ choice', ¬IsStep weight (π T) (η T) (x T) choice')
    (hrun : IsRun weight choice mean bias n) (hstart : choice 0 = π 0)
    (hlast : ∀ choice', ¬IsStep weight (choice n) (mean n) (bias n) choice') : n = T := by
  obtain ⟨hle, heq⟩ := hrun.eq_of_forced hpair hdistinct hforced hstop hstart
  by_contra hne
  have hlt : n < T := lt_of_le_of_ne hle hne
  have hpair' := hrun.isMeanBias n le_rfl
  rw [heq n le_rfl] at hpair' hlast
  exact hlast _ ((isStep_iff_of_hasDistinctCycleMeans hpair' (hpair n hle)
    (hdistinct n hle)).2 (hsteps n hlt))

end ForcedRun

/-! ### Positive affine changes of weights -/

section Affine

variable {a c : ℝ}

/-- Mean–bias pairs of `w` give mean–bias pairs `(a η + c, a x)` of `a w + c`. -/
theorem IsMeanBias.affine (h : IsMeanBias weight choice mean bias) (a c : ℝ) :
    IsMeanBias (fun edge => a * weight edge + c) choice (fun vertex => a * mean vertex + c)
      (fun vertex => a * bias vertex) := by
  refine ⟨fun vertex => by simp only [h.mean_next vertex], fun vertex => ?_⟩
  rw [h.bias_eq vertex]
  ring

/-- Every mean–bias pair of `a w + c`, for `a ≠ 0`, is `(a η + c, a x)` for a mean–bias pair
`(η, x)` of `w`. -/
theorem IsMeanBias.of_affine (ha : a ≠ 0)
    (h : IsMeanBias (fun edge => a * weight edge + c) choice mean bias) :
    IsMeanBias weight choice (fun vertex => (mean vertex - c) / a)
      (fun vertex => bias vertex / a) := by
  refine ⟨fun vertex => by simp only [h.mean_next vertex], fun vertex => ?_⟩
  rw [h.bias_eq vertex]
  field_simp
  ring

/-- Under `a w + c` with the pair `(a η + c, a x)`, every appraisal is multiplied by `a`. -/
theorem appraisal_affine (a c : ℝ) (edge : E) :
    appraisal G (fun edge => a * weight edge + c) (fun vertex => a * mean vertex + c)
      (fun vertex => a * bias vertex) edge = a * appraisal G weight mean bias edge := by
  simp only [appraisal]
  ring

/-- The vertices with a mean move are unchanged by a positive affine change of the mean. -/
theorem hasMeanMove_affine_iff (ha : 0 < a) (vertex : V) :
    HasMeanMove G (fun vertex => a * mean vertex + c) vertex ↔ HasMeanMove G mean vertex := by
  simp only [HasMeanMove, add_lt_add_iff_right, mul_lt_mul_iff_right₀ ha]

/-- The vertices with a bias move are unchanged by a positive affine change of weights. -/
theorem hasBiasMove_affine_iff (ha : 0 < a) (vertex : V) :
    HasBiasMove G (fun edge => a * weight edge + c) (fun vertex => a * mean vertex + c)
      (fun vertex => a * bias vertex) vertex ↔ HasBiasMove G weight mean bias vertex := by
  simp only [HasBiasMove, appraisal_affine, add_left_inj, mul_right_inj' ha.ne',
    mul_lt_mul_iff_right₀ ha]

/-- **The steps are unchanged by a positive affine change of weights.** -/
theorem isStep_affine_iff (ha : 0 < a) :
    IsStep (fun edge => a * weight edge + c) choice (fun vertex => a * mean vertex + c)
      (fun vertex => a * bias vertex) choice' ↔ IsStep weight choice mean bias choice' := by
  have hmean : ∀ vertex vertex', a * mean vertex + c = a * mean vertex' + c ↔
      mean vertex = mean vertex' := fun _ _ => by
    rw [add_left_inj, mul_right_inj' ha.ne']
  have hle : ∀ vertex vertex', a * mean vertex + c ≤ a * mean vertex' + c ↔
      mean vertex ≤ mean vertex' := fun _ _ => by
    rw [add_le_add_iff_right, mul_le_mul_iff_right₀ ha]
  refine or_congr ⟨fun h => ⟨?_, ?_, ?_⟩, fun h => ⟨?_, ?_, ?_⟩⟩
    ⟨fun h => ⟨?_, ?_, ?_, ?_, ?_⟩, fun h => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨vertex, hvertex⟩ := h.exists_hasMeanMove
    exact ⟨vertex, (hasMeanMove_affine_iff ha vertex).1 hvertex⟩
  · intro vertex hvertex edge hedge
    exact (hle _ _).1 (h.le_mean_next vertex ((hasMeanMove_affine_iff ha vertex).2 hvertex)
      edge hedge)
  · intro vertex hvertex
    exact h.eq_of_not_hasMeanMove vertex fun h' => hvertex ((hasMeanMove_affine_iff ha _).1 h')
  · obtain ⟨vertex, hvertex⟩ := h.exists_hasMeanMove
    exact ⟨vertex, (hasMeanMove_affine_iff ha vertex).2 hvertex⟩
  · intro vertex hvertex edge hedge
    exact (hle _ _).2 (h.le_mean_next vertex ((hasMeanMove_affine_iff ha vertex).1 hvertex)
      edge hedge)
  · intro vertex hvertex
    exact h.eq_of_not_hasMeanMove vertex fun h' => hvertex ((hasMeanMove_affine_iff ha _).2 h')
  · exact fun vertex hvertex => h.not_hasMeanMove vertex ((hasMeanMove_affine_iff ha _).2 hvertex)
  · obtain ⟨vertex, hvertex⟩ := h.exists_hasBiasMove
    exact ⟨vertex, (hasBiasMove_affine_iff ha vertex).1 hvertex⟩
  · intro vertex hvertex
    exact (hmean _ _).1 (h.mean_next_of_hasBiasMove vertex
      ((hasBiasMove_affine_iff ha vertex).2 hvertex))
  · intro vertex hvertex edge hedge hedge'
    have := h.appraisal_le_of_hasBiasMove vertex ((hasBiasMove_affine_iff ha vertex).2 hvertex)
      edge hedge ((hmean _ _).2 hedge')
    rwa [appraisal_affine, appraisal_affine, mul_le_mul_iff_right₀ ha] at this
  · intro vertex hvertex
    exact h.eq_of_not_hasBiasMove vertex fun h' => hvertex ((hasBiasMove_affine_iff ha _).1 h')
  · exact fun vertex hvertex => h.not_hasMeanMove vertex ((hasMeanMove_affine_iff ha _).1 hvertex)
  · obtain ⟨vertex, hvertex⟩ := h.exists_hasBiasMove
    exact ⟨vertex, (hasBiasMove_affine_iff ha vertex).2 hvertex⟩
  · intro vertex hvertex
    exact (hmean _ _).2 (h.mean_next_of_hasBiasMove vertex
      ((hasBiasMove_affine_iff ha vertex).1 hvertex))
  · intro vertex hvertex edge hedge hedge'
    rw [appraisal_affine, appraisal_affine, mul_le_mul_iff_right₀ ha]
    exact h.appraisal_le_of_hasBiasMove vertex ((hasBiasMove_affine_iff ha vertex).1 hvertex)
      edge hedge ((hmean _ _).1 hedge')
  · intro vertex hvertex
    exact h.eq_of_not_hasBiasMove vertex fun h' => hvertex ((hasBiasMove_affine_iff ha _).2 h')

/-- Inherited biases are unchanged by scaling the biases by `a ≠ 0`. -/
theorem inheritsBias_affine_iff (ha : a ≠ 0) {bias bias' : V → ℝ} :
    InheritsBias choice choice' (fun vertex => a * bias vertex) (fun vertex => a * bias' vertex) ↔
      InheritsBias choice choice' bias bias' := by
  simp only [InheritsBias, mul_right_inj' ha]

/-- **The runs are unchanged by a positive affine change of weights**: the same strategies form
a run of `a w + c` with the pairs `(a η + c, a x)` exactly when they form a run of `w` with the
pairs `(η, x)`. -/
theorem isRun_affine_iff (ha : 0 < a) {choice : ℕ → G.PositionalStrategy}
    {mean bias : ℕ → V → ℝ} {n : ℕ} :
    IsRun (fun edge => a * weight edge + c) choice (fun t vertex => a * mean t vertex + c)
      (fun t vertex => a * bias t vertex) n ↔ IsRun weight choice mean bias n := by
  constructor
  · intro h
    refine ⟨fun t ht => ?_, fun t ht => (isStep_affine_iff ha).1 (h.isStep t ht),
      fun t ht => (inheritsBias_affine_iff ha.ne').1 (h.inheritsBias t ht)⟩
    have := (h.isMeanBias t ht).of_affine ha.ne'
    simp only [add_sub_cancel_right, mul_div_cancel_left₀ _ ha.ne'] at this
    exact this
  · intro h
    exact ⟨fun t ht => (h.isMeanBias t ht).affine a c,
      fun t ht => (isStep_affine_iff ha).2 (h.isStep t ht),
      fun t ht => (inheritsBias_affine_iff ha.ne').2 (h.inheritsBias t ht)⟩

/-- The steps of the weights `a w + c`, `a > 0`, are the steps of `w` for the pair
`((η - c) / a, x / a)`. -/
theorem isStep_of_affine (ha : 0 < a) :
    IsStep (fun e => a * weight e + c) choice mean bias choice' ↔
      IsStep weight choice (fun v => (mean v - c) / a) (fun v => bias v / a) choice' := by
  have hm : (fun v => a * ((mean v - c) / a) + c) = mean := by
    funext v
    field_simp
    ring
  have hb : (fun v => a * (bias v / a)) = bias := by
    funext v
    field_simp
  rw [← isStep_affine_iff (weight := weight) (c := c) ha, hm, hb]

/-- A run of the weights `a w + c`, `a > 0`, is a run of `w` for the pairs `((η - c) / a, x / a)`
with the same strategies. -/
theorem isRun_of_affine (ha : 0 < a) {choice : ℕ → G.PositionalStrategy}
    {mean bias : ℕ → V → ℝ} {n : ℕ} (h : IsRun (fun e => a * weight e + c) choice mean bias n) :
    IsRun weight choice (fun t v => (mean t v - c) / a) (fun t v => bias t v / a) n := by
  have hm : (fun t v => a * ((mean t v - c) / a) + c) = mean := by
    funext t v
    field_simp
    ring
  have hb : (fun t v => a * (bias t v / a)) = bias := by
    funext t v
    field_simp
  rw [← isRun_affine_iff (c := c) ha, hm, hb]
  exact h

end Affine

end Maths.HowardIteration
