/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.StrategyIteration.HowardIteration

/-!
# Dominated parallel moves in Howard's algorithm

Let a predicate `keep` single out some moves of a weighted graph `G`, such that every other move
is *dominated*: some kept move has the same source and target and a strictly larger weight
(`Maths.HowardIteration.IsDominatedOutside`).  The kept moves form a subgraph
(`Maths.HowardIteration.keptGraph`) with the same vertices, and a positional strategy of the
subgraph lifts to one of `G` (`Maths.HowardIteration.liftStrategy`).

**Steps do not see dominated moves.**  A dominated move has the same target as its dominating
move, hence the same target mean, and a strictly smaller appraisal.  So a vertex has a move to a
target of larger mean, or a move to a target of its own mean with appraisal above its bias, in
`G` exactly when it has one in the subgraph, and a move of largest target mean or largest
appraisal among kept moves is one among all moves.  Hence a step of Howard's algorithm between
two strategies of the subgraph is a step between their lifts in `G`, and conversely
(`Maths.HowardIteration.isStep_liftStrategy_iff`), and the same holds for runs
(`Maths.HowardIteration.isRun_liftStrategy_iff`).  A strategy of `G` choosing only kept moves is
a lift (`Maths.HowardIteration.restrictStrategy`).

This is what turns a weighted multigraph whose only parallel moves are dominated into a max-plus
matrix: keeping the heavier move of every parallel pair changes no run of Howard's algorithm
through strategies that avoid the lighter ones.

## Main definitions

* `Maths.HowardIteration.IsDominatedOutside`: every move outside `keep` is dominated by a kept
  parallel move.
* `Maths.HowardIteration.keptGraph`: the subgraph of kept moves.
* `Maths.HowardIteration.liftStrategy` and `Maths.HowardIteration.restrictStrategy`: strategies of
  the subgraph as strategies of `G`, and back.

## Main results

* `Maths.HowardIteration.hasMeanMove_keptGraph_iff` and
  `Maths.HowardIteration.hasBiasMove_keptGraph_iff`: dominated moves do not change which vertices
  switch.
* `Maths.HowardIteration.isStep_liftStrategy_iff`: **steps between lifts are steps of the
  subgraph**.
* `Maths.HowardIteration.isRun_liftStrategy_iff`: the same for runs.

## Tags

Howard's algorithm, policy iteration, max-plus matrix, parallel moves, multigraph
-/

@[expose] public section

namespace Maths.HowardIteration

open Function EdgeGraph

universe uV uE

variable {V : Type uV} {E : Type uE} {G : EdgeGraph V E} {weight : E → ℝ}

section Dominated

variable (G weight) in
/-- Every move outside `keep` is *dominated*: some kept move has the same source and target and a
strictly larger weight. -/
def IsDominatedOutside (keep : E → Prop) : Prop :=
  ∀ edge, ¬keep edge → ∃ edge', keep edge' ∧ G.source edge' = G.source edge ∧
    G.target edge' = G.target edge ∧ weight edge < weight edge'

variable (G) in
/-- The subgraph of the kept moves, on the same vertices. -/
def keptGraph (keep : E → Prop) : EdgeGraph V {edge // keep edge} where
  source edge := G.source edge.1
  target edge := G.target edge.1

variable {keep : E → Prop}

/-- A positional strategy of the subgraph of kept moves, as a positional strategy of `G`. -/
def liftStrategy (choice : (keptGraph G keep).PositionalStrategy) : G.PositionalStrategy :=
  fun vertex => ⟨(choice vertex).1.1, (choice vertex).2⟩

/-- A positional strategy of `G` choosing only kept moves, as a positional strategy of the
subgraph. -/
def restrictStrategy (choice : G.PositionalStrategy) (h : ∀ vertex, keep (choice vertex).1) :
    (keptGraph G keep).PositionalStrategy :=
  fun vertex => ⟨⟨(choice vertex).1, h vertex⟩, (choice vertex).2⟩

@[simp] theorem liftStrategy_restrictStrategy (choice : G.PositionalStrategy)
    (h : ∀ vertex, keep (choice vertex).1) :
    liftStrategy (restrictStrategy choice h) = choice :=
  rfl

theorem liftStrategy_injective : Injective (liftStrategy (G := G) (keep := keep)) := by
  intro choice choice' h
  funext vertex
  have := congrArg (fun π : G.PositionalStrategy => (π vertex).1) h
  exact Subtype.ext (Subtype.ext this)

theorem liftStrategy_apply_eq_iff {choice choice' : (keptGraph G keep).PositionalStrategy}
    {vertex : V} : liftStrategy choice vertex = liftStrategy choice' vertex ↔
      choice vertex = choice' vertex := by
  refine ⟨fun h => ?_, fun h => Subtype.ext (congrArg (fun edge => edge.1.1) h)⟩
  have hval : (choice vertex).1.1 = (choice' vertex).1.1 :=
    congrArg (fun edge : {edge : E // G.source edge = vertex} => edge.1) h
  exact Subtype.ext (Subtype.ext hval)

@[simp] theorem next_liftStrategy (choice : (keptGraph G keep).PositionalStrategy) :
    (liftStrategy choice).next = choice.next :=
  rfl

/-- Mean–bias pairs do not see the subgraph. -/
theorem isMeanBias_liftStrategy_iff {choice : (keptGraph G keep).PositionalStrategy}
    {mean bias : V → ℝ} :
    IsMeanBias weight (liftStrategy choice) mean bias ↔
      IsMeanBias (fun edge : {edge // keep edge} => weight edge.1) choice mean bias :=
  ⟨fun h => ⟨h.mean_next, h.bias_eq⟩, fun h => ⟨h.mean_next, h.bias_eq⟩⟩

theorem appraisal_keptGraph (mean bias : V → ℝ) (edge : {edge // keep edge}) :
    appraisal (keptGraph G keep) (fun edge : {edge // keep edge} => weight edge.1) mean bias edge =
      appraisal G weight mean bias edge.1 :=
  rfl

variable (hdom : IsDominatedOutside G weight keep)
include hdom

/-- A vertex has a move to a target of larger mean exactly when it has a kept one. -/
theorem hasMeanMove_keptGraph_iff (mean : V → ℝ) (vertex : V) :
    HasMeanMove (keptGraph G keep) mean vertex ↔ HasMeanMove G mean vertex := by
  refine ⟨fun ⟨edge, hs, hlt⟩ => ⟨edge.1, hs, hlt⟩, fun ⟨edge, hs, hlt⟩ => ?_⟩
  by_cases hk : keep edge
  · exact ⟨⟨edge, hk⟩, hs, hlt⟩
  · obtain ⟨edge', hk', hs', ht', -⟩ := hdom edge hk
    exact ⟨⟨edge', hk'⟩, hs'.trans hs, by simpa [keptGraph, ht'] using hlt⟩

/-- A vertex has an improving move to a target of its own mean exactly when it has a kept one. -/
theorem hasBiasMove_keptGraph_iff (mean bias : V → ℝ) (vertex : V) :
    HasBiasMove (keptGraph G keep) (fun edge : {edge // keep edge} => weight edge.1) mean bias
        vertex ↔ HasBiasMove G weight mean bias vertex := by
  refine ⟨fun ⟨edge, hs, hm, hlt⟩ => ⟨edge.1, hs, hm, hlt⟩, fun ⟨edge, hs, hm, hlt⟩ => ?_⟩
  by_cases hk : keep edge
  · exact ⟨⟨edge, hk⟩, hs, hm, hlt⟩
  · obtain ⟨edge', hk', hs', ht', hw⟩ := hdom edge hk
    refine ⟨⟨edge', hk'⟩, hs'.trans hs, by simpa [keptGraph, ht'] using hm, ?_⟩
    rw [appraisal_keptGraph]
    refine hlt.trans ?_
    simp only [appraisal, ht']
    linarith

/-- Every move has a kept move of at least its weight with the same source and target. -/
theorem exists_kept_ge (edge : E) : ∃ edge' : {edge // keep edge},
    G.source edge'.1 = G.source edge ∧ G.target edge'.1 = G.target edge ∧
      weight edge ≤ weight edge'.1 := by
  by_cases hk : keep edge
  · exact ⟨⟨edge, hk⟩, rfl, rfl, le_rfl⟩
  · obtain ⟨edge', hk', hs', ht', hw⟩ := hdom edge hk
    exact ⟨⟨edge', hk'⟩, hs', ht', hw.le⟩

/-- **Mean steps between lifts are mean steps of the subgraph.** -/
theorem isMeanStep_liftStrategy_iff {choice choice' : (keptGraph G keep).PositionalStrategy}
    {mean : V → ℝ} :
    IsMeanStep (liftStrategy choice) mean (liftStrategy choice') ↔
      IsMeanStep choice mean choice' := by
  constructor
  · intro h
    refine ⟨?_, fun vertex hv edge hs => ?_, fun vertex hv => ?_⟩
    · obtain ⟨vertex, hv⟩ := h.exists_hasMeanMove
      exact ⟨vertex, (hasMeanMove_keptGraph_iff hdom mean vertex).2 hv⟩
    · exact h.le_mean_next vertex ((hasMeanMove_keptGraph_iff hdom mean vertex).1 hv) edge.1 hs
    · exact liftStrategy_apply_eq_iff.1
        (h.eq_of_not_hasMeanMove vertex fun h' => hv ((hasMeanMove_keptGraph_iff hdom _ _).2 h'))
  · intro h
    refine ⟨?_, fun vertex hv edge hs => ?_, fun vertex hv => ?_⟩
    · obtain ⟨vertex, hv⟩ := h.exists_hasMeanMove
      exact ⟨vertex, (hasMeanMove_keptGraph_iff hdom mean vertex).1 hv⟩
    · obtain ⟨edge', hs', ht', -⟩ := exists_kept_ge hdom edge
      have := h.le_mean_next vertex ((hasMeanMove_keptGraph_iff hdom mean vertex).2 hv) edge'
        (hs'.trans hs)
      simpa [keptGraph, ht'] using this
    · exact liftStrategy_apply_eq_iff.2
        (h.eq_of_not_hasMeanMove vertex fun h' => hv ((hasMeanMove_keptGraph_iff hdom _ _).1 h'))

/-- **Bias steps between lifts are bias steps of the subgraph.** -/
theorem isBiasStep_liftStrategy_iff {choice choice' : (keptGraph G keep).PositionalStrategy}
    {mean bias : V → ℝ} :
    IsBiasStep weight (liftStrategy choice) mean bias (liftStrategy choice') ↔
      IsBiasStep (fun edge : {edge // keep edge} => weight edge.1) choice mean bias choice' := by
  constructor
  · intro h
    refine ⟨fun vertex hv => h.not_hasMeanMove vertex ((hasMeanMove_keptGraph_iff hdom _ _).1 hv),
      ?_, fun vertex hv => ?_, fun vertex hv edge hs hm => ?_, fun vertex hv => ?_⟩
    · obtain ⟨vertex, hv⟩ := h.exists_hasBiasMove
      exact ⟨vertex, (hasBiasMove_keptGraph_iff hdom mean bias vertex).2 hv⟩
    · exact h.mean_next_of_hasBiasMove vertex ((hasBiasMove_keptGraph_iff hdom _ _ _).1 hv)
    · exact h.appraisal_le_of_hasBiasMove vertex ((hasBiasMove_keptGraph_iff hdom _ _ _).1 hv)
        edge.1 hs hm
    · exact liftStrategy_apply_eq_iff.1 (h.eq_of_not_hasBiasMove vertex
        fun h' => hv ((hasBiasMove_keptGraph_iff hdom _ _ _).2 h'))
  · intro h
    refine ⟨fun vertex hv => h.not_hasMeanMove vertex ((hasMeanMove_keptGraph_iff hdom _ _).2 hv),
      ?_, fun vertex hv => ?_, fun vertex hv edge hs hm => ?_, fun vertex hv => ?_⟩
    · obtain ⟨vertex, hv⟩ := h.exists_hasBiasMove
      exact ⟨vertex, (hasBiasMove_keptGraph_iff hdom mean bias vertex).1 hv⟩
    · exact h.mean_next_of_hasBiasMove vertex ((hasBiasMove_keptGraph_iff hdom _ _ _).2 hv)
    · obtain ⟨edge', hs', ht', hw⟩ := exists_kept_ge hdom edge
      have := h.appraisal_le_of_hasBiasMove vertex ((hasBiasMove_keptGraph_iff hdom _ _ _).2 hv)
        edge' (hs'.trans hs) (by simpa [keptGraph, ht'] using hm)
      rw [appraisal_keptGraph, appraisal_keptGraph] at this
      refine le_trans ?_ this
      simp only [appraisal, ht']
      linarith
    · exact liftStrategy_apply_eq_iff.2 (h.eq_of_not_hasBiasMove vertex
        fun h' => hv ((hasBiasMove_keptGraph_iff hdom _ _ _).1 h'))

/-- **Steps between lifts are steps of the subgraph.** -/
theorem isStep_liftStrategy_iff {choice choice' : (keptGraph G keep).PositionalStrategy}
    {mean bias : V → ℝ} :
    IsStep weight (liftStrategy choice) mean bias (liftStrategy choice') ↔
      IsStep (fun edge : {edge // keep edge} => weight edge.1) choice mean bias choice' :=
  or_congr (isMeanStep_liftStrategy_iff hdom) (isBiasStep_liftStrategy_iff hdom)

omit hdom in
theorem inheritsBias_liftStrategy_iff {choice choice' : (keptGraph G keep).PositionalStrategy}
    {bias bias' : V → ℝ} :
    InheritsBias (liftStrategy choice) (liftStrategy choice') bias bias' ↔
      InheritsBias choice choice' bias bias' := by
  simp only [InheritsBias, next_liftStrategy, liftStrategy_apply_eq_iff]

/-- **Runs through lifts are runs of the subgraph.** -/
theorem isRun_liftStrategy_iff {choice : ℕ → (keptGraph G keep).PositionalStrategy}
    {mean bias : ℕ → V → ℝ} {n : ℕ} :
    IsRun weight (fun t => liftStrategy (choice t)) mean bias n ↔
      IsRun (fun edge : {edge // keep edge} => weight edge.1) choice mean bias n := by
  constructor
  · intro h
    exact ⟨fun t ht => isMeanBias_liftStrategy_iff.1 (h.isMeanBias t ht),
      fun t ht => (isStep_liftStrategy_iff hdom).1 (h.isStep t ht),
      fun t ht => inheritsBias_liftStrategy_iff.1 (h.inheritsBias t ht)⟩
  · intro h
    exact ⟨fun t ht => isMeanBias_liftStrategy_iff.2 (h.isMeanBias t ht),
      fun t ht => (isStep_liftStrategy_iff hdom).2 (h.isStep t ht),
      fun t ht => inheritsBias_liftStrategy_iff.2 (h.inheritsBias t ht)⟩

end Dominated

end Maths.HowardIteration
