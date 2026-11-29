/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Graph.PositionalStrategy
public import Maths.Recursion.StrategyIteration
public import Mathlib.Data.EReal.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Bound

/-!
# Howard's algorithm for max-plus spectral problems: mean–bias pairs and steps

Every vertex of a finite directed multigraph has at least one edge out of it, its *moves*, and
the moves carry real weights.  A positional strategy (`Maths.EdgeGraph.PositionalStrategy`, also
called a policy) chooses one move at every vertex, and the play it determines from a vertex
reaches a simple cycle.  A *mean–bias pair* of a positional strategy is a pair of families
`η, x` with `η v = η (next v)` and `x v = w(e_v) - η v + x (next v)`, where `e_v` is the chosen
move and `next v` its target (`Maths.HowardIteration.IsMeanBias`).  The mean of such a pair is
forced: at every vertex it is the mean weight of the simple cycle reached, the *gain* of the
strategy (`Maths.HowardIteration.IsMeanBias.mean_eq_cycleMean`).  The bias is determined up to a
constant on each *basin*, the set of vertices whose play reaches one closed walk of the strategy
(`Maths.HowardIteration.IsMeanBias.sub_bias_iterate`); a normalization fixes that constant.

The *appraisal* of a move `v → t` of weight `w` is `w - η t + x t`
(`Maths.HowardIteration.appraisal`), and the moves of the strategy have appraisal `x v`.  A step
of Howard's algorithm in the form of Cochet-Terrasson, Cohen, Gaubert, McGettrick and Quadrat
(`Maths.HowardIteration.IsStep`) is a relation between consecutive positional strategies which
admits every choice the rule allows.

* A *mean step* (`Maths.HowardIteration.IsMeanStep`), also called a gain step, happens when some
  vertex has a move to a target of larger mean: exactly those vertices switch, each to some move
  of largest target mean.
* Otherwise a *bias step* (`Maths.HowardIteration.IsBiasStep`) happens when some vertex has a move
  to a target of its own mean whose appraisal exceeds its bias: exactly those vertices switch,
  each to a move of largest appraisal among the moves to targets of its own mean.

A step *creates a closed walk* (`Maths.HowardIteration.CreatesClosedWalk`) when the new strategy
has a closed walk that the old one does not, that is, when some vertex on a closed walk of the new
strategy has changed its move.

**Means never decrease.**  A mean step creates no closed walk and strictly raises the mean of
every vertex that switches: along the new strategy the old means do not decrease, strictly at a
switched vertex, so no new closed walk can contain one.  A bias step keeps the mean of every
vertex whose play does not reach a created closed walk and strictly raises the others: around a
created closed walk the appraisals dominate the biases, strictly at a switched vertex, and in the
sum the biases cancel.

**Evaluation above the current iterate.**  For a bias step that creates no closed walk, with a
new bias equal to the old one on the closed walks of the new strategy (all of them old), the new
bias is `Maths.StrategyIteration.lfpAbove` at the old bias of the step operator
`B(y)_v = w(e'_v) - η v + y (next' v)` on `[-∞, ∞]^V`
(`Maths.HowardIteration.IsBiasStep.coe_bias_eq_lfpAbove`).  In particular the bias does not
decrease (`Maths.HowardIteration.IsBiasStep.bias_le`).  The hypothesis on the new bias, that it
is kept on every closed walk the step keeps (`Maths.HowardIteration.InheritsBias`), holds for
every normalization that keeps the bias at one vertex of each such closed walk
(`Maths.HowardIteration.inheritsBias_of_exists`): the normalization at `0` at the least vertex,
the inherited one, and the one at the first repetition of a walk.

**Independence of the normalization.**  When the closed walks of a positional strategy have
pairwise distinct means, two biases differ by a function of the mean, every comparison of a step
is shifted by the same constant on both sides, and the step relation does not depend on the
bias (`Maths.HowardIteration.isStep_iff_of_hasDistinctCycleMeans`).

## Main definitions

* `Maths.HowardIteration.IsMeanBias`: a mean–bias pair of a positional strategy.
* `Maths.HowardIteration.appraisal`: the appraisal of a move.
* `Maths.HowardIteration.HasMeanMove` and `Maths.HowardIteration.HasBiasMove`: the vertices that
  switch in a mean step and in a bias step.
* `Maths.HowardIteration.IsMeanStep`, `Maths.HowardIteration.IsBiasStep`, and
  `Maths.HowardIteration.IsStep`: the steps of Howard's algorithm.
* `Maths.HowardIteration.CreatesClosedWalk` and
  `Maths.HowardIteration.ReachesCreatedClosedWalk`: a step creating a closed walk, and a vertex
  whose new play reaches one.
* `Maths.HowardIteration.InheritsBias`: the bias is kept on the closed walks a step keeps.
* `Maths.HowardIteration.IsRun`: a run of Howard's algorithm.
* `Maths.HowardIteration.biasOperator`: the step operator on `[-∞, ∞]^V`.
* `Maths.HowardIteration.HasDistinctCycleMeans`: distinct closed walks of a strategy have distinct
  means.

## Main results

* `Maths.HowardIteration.IsMeanBias.sum_weight_eq` and
  `Maths.HowardIteration.IsMeanBias.mean_eq_cycleMean`: the mean is the mean weight of the closed
  walk reached.
* `Maths.HowardIteration.IsMeanBias.mean_unique` and
  `Maths.HowardIteration.IsMeanBias.sub_bias_iterate`: the mean is unique and the bias is unique
  up to a constant on each basin.
* `Maths.HowardIteration.IsMeanStep.not_createsClosedWalk`,
  `Maths.HowardIteration.IsMeanStep.mean_lt_of_ne`, and
  `Maths.HowardIteration.IsMeanStep.mean_next_le`: **a mean step** creates no closed walk and
  strictly raises the mean of every switched vertex.
* `Maths.HowardIteration.IsBiasStep.mean_eq_of_not_reachesCreatedClosedWalk` and
  `Maths.HowardIteration.IsBiasStep.mean_lt_of_reachesCreatedClosedWalk`: **a bias step** keeps
  every mean except on vertices reaching a created closed walk, where it strictly rises.
* `Maths.HowardIteration.IsStep.mean_le`: means never decrease.
* `Maths.HowardIteration.coe_bias_eq_lfpAbove` and
  `Maths.HowardIteration.IsBiasStep.coe_bias_eq_lfpAbove`: **the new bias is the least fixed
  point of the step operator above the old bias**.
* `Maths.HowardIteration.IsBiasStep.bias_le` and
  `Maths.HowardIteration.IsBiasStep.appraisal_le_bias`: monotonicity of the bias.
* `Maths.HowardIteration.inheritsBias_of_exists`: normalizations at one vertex of each closed walk
  keep the bias on the closed walks a step keeps.
* `Maths.HowardIteration.isStep_iff_of_hasDistinctCycleMeans` and
  `Maths.HowardIteration.IsRun.of_hasDistinctCycleMeans`: **independence of the normalization**.
* `Maths.HowardIteration.hasDistinctCycleMeans_of_forall_exists_iterate` and
  `Maths.HowardIteration.hasDistinctCycleMeans_of_forall_exists_iterate_eq`: closed walks of
  distinct means when any two periodic points lie on one closed walk, in particular when every
  play reaches one vertex.
* `Maths.HowardIteration.cycleMean_le_of_not_hasBiasMove`: **a strategy without improving moves
  is optimal**: with a constant mean `η` and no bias move, every positional strategy has cycle
  mean at most `η`.

## Implementation notes

The moves are the edges of a `Maths.EdgeGraph`, read as a one-player game graph: the edge
`v → t` is the move from `v` to `t`, and a positional strategy chooses an edge out of every
vertex.  For the max-plus recursion `x_k(v) = max_e (x_{k-1}(u) + a_e)`, the vertex `v` has a
move to each `u` it depends on, with weight `a_e`; the step operator `biasOperator` is the
evaluation along the reversed moves.  Steps are relations rather than functions, so every result
about steps covers every admissible choice of moves, and every result about runs covers every
admissible run.  A step of a run is a genuine improvement: a mean step has a vertex with a move to
a target of larger mean, and a bias step a vertex with an improving appraisal.

## References

* R. A. Howard, *Dynamic Programming and Markov Processes*, MIT Press, 1960.
* J. Cochet-Terrasson, G. Cohen, S. Gaubert, M. McGettrick and J.-P. Quadrat, *Numerical
  computation of spectral elements in max-plus algebra*, IFAC Conference on System Structure and
  Control, Nantes, 1998.

## Tags

Howard's algorithm, policy iteration, max-plus, cycle mean, gain, bias, average reward,
mean-payoff, normalization
-/

@[expose] public section

noncomputable section

namespace Maths.HowardIteration

open Finset Function EdgeGraph EdgeGraph.PositionalStrategy

universe uV uE

variable {V : Type uV} {E : Type uE}

/-! ### Periodic points of a self-map of a finite type -/

section Periodic

variable {f : V → V}

/-- The iterates of a periodic point are periodic. -/
theorem iterate_mem_periodicPts {vertex : V} (hvertex : vertex ∈ periodicPts f) (k : ℕ) :
    f^[k] vertex ∈ periodicPts f := by
  obtain ⟨n, hn, hper⟩ := hvertex
  exact ⟨n, hn, hper.apply_iterate k⟩

/-- Around a periodic orbit, consecutive differences of a function sum to zero. -/
theorem sum_range_sub_iterate {n : ℕ} {vertex : V} (hvertex : IsPeriodicPt f n vertex)
    (b : V → ℝ) : ∑ i ∈ range n, (b (f^[i] vertex) - b (f^[i + 1] vertex)) = 0 := by
  have htel := Finset.sum_range_sub' (fun i => b (f^[i] vertex)) n
  rw [htel, iterate_zero_apply, hvertex.eq, sub_self]

/-- If a rank strictly decreases along a self-map outside a set, every point reaches the set. -/
theorem exists_iterate_of_rank {P : V → Prop} (rank : V → ℕ)
    (hrank : ∀ x, ¬P x → rank (f x) < rank x) (x : V) : ∃ m, P (f^[m] x) := by
  induction hx : rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases hP : P x
    · exact ⟨0, hP⟩
    · obtain ⟨m, hm⟩ := ih _ (hx ▸ hrank x hP) (f x) rfl
      exact ⟨m + 1, by rwa [iterate_succ_apply]⟩

/-- **Periodic points along a rank.**  If a set is closed under a self-map and a rank strictly
decreases along the map outside it, every periodic point lies in the set. -/
theorem mem_of_mem_periodicPts_of_rank {P : V → Prop} (hP : ∀ x, P x → P (f x)) (rank : V → ℕ)
    (hrank : ∀ x, ¬P x → rank (f x) < rank x) {x : V} (hx : x ∈ periodicPts f) : P x := by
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

variable [Fintype V]

/-- Every vertex of a finite type reaches a periodic point of a self-map after one move fewer
than there are vertices. -/
theorem iterate_card_sub_one_mem_periodicPts (f : V → V) (vertex : V) :
    f^[Fintype.card V - 1] vertex ∈ periodicPts f := by
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card V + 1) => f^[i] vertex) (by simp)
  have key : ∀ i j : Fin (Fintype.card V + 1), (i : ℕ) < j → f^[i] vertex = f^[j] vertex →
      f^[Fintype.card V - 1] vertex ∈ periodicPts f := by
    intro i j hij heq
    have hper : IsPeriodicPt f (j - i) (f^[i] vertex) := by
      change f^[j - i] (f^[i] vertex) = f^[i] vertex
      rw [← iterate_add_apply, Nat.sub_add_cancel hij.le]
      exact heq.symm
    have hj := j.isLt
    have hle : (i : ℕ) ≤ Fintype.card V - 1 := by omega
    have hbase := hper.apply_iterate (Fintype.card V - 1 - i)
    rw [← iterate_add_apply, Nat.sub_add_cancel hle] at hbase
    exact ⟨j - i, Nat.sub_pos_of_lt hij, hbase⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hij | hij
  · exact key i j hij heq
  · exact key j i hij heq.symm

/-- **Induction from the periodic points.**  A property of the vertices of a finite type that
holds at the periodic points of a self-map, and holds at a vertex whenever it holds at its image,
holds everywhere. -/
theorem forall_of_mem_periodicPts {p : V → Prop} (hper : ∀ vertex ∈ periodicPts f, p vertex)
    (hstep : ∀ vertex, p (f vertex) → p vertex) : ∀ vertex, p vertex := by
  suffices h : ∀ k vertex, f^[k] vertex ∈ periodicPts f → p vertex from
    fun vertex => h _ vertex (iterate_card_sub_one_mem_periodicPts f vertex)
  intro k
  induction k with
  | zero => exact hper
  | succ k ih =>
    intro vertex hvertex
    rw [iterate_succ_apply] at hvertex
    exact hstep vertex (ih (f vertex) hvertex)

end Periodic

/-! ### Plays of two positional strategies -/

variable {G : EdgeGraph V E}

section Agree

variable {choice choice' : G.PositionalStrategy} {vertex : V}

/-- Two positional strategies making the same moves along the play of the second from a vertex
have the same play from it. -/
theorem iterate_next_eq_of_agree
    (hagree : ∀ k, choice' (choice'.next^[k] vertex) = choice (choice'.next^[k] vertex))
    (k : ℕ) : choice.next^[k] vertex = choice'.next^[k] vertex := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih]
    change G.target (choice _).1 = G.target (choice' _).1
    rw [hagree k]

/-- A vertex on a closed walk of one positional strategy lies on a closed walk of every strategy
making the same moves along it. -/
theorem mem_periodicPts_of_agree
    (hagree : ∀ k, choice' (choice'.next^[k] vertex) = choice (choice'.next^[k] vertex))
    (hvertex : vertex ∈ periodicPts choice'.next) : vertex ∈ periodicPts choice.next := by
  obtain ⟨n, hn, hper⟩ := hvertex
  refine ⟨n, hn, ?_⟩
  change choice.next^[n] vertex = vertex
  rw [iterate_next_eq_of_agree hagree]
  exact hper

/-- Agreement along a play persists along the play. -/
theorem agree_iterate
    (hagree : ∀ k, choice' (choice'.next^[k] vertex) = choice (choice'.next^[k] vertex))
    (j k : ℕ) :
    choice' (choice'.next^[k] (choice'.next^[j] vertex)) =
      choice (choice'.next^[k] (choice'.next^[j] vertex)) := by
  rw [← iterate_add_apply]
  exact hagree (k + j)

end Agree

/-! ### Mean–bias pairs -/

variable (weight : E → ℝ)

/-- A *mean–bias pair* `η, x` of a positional strategy: the mean is constant along every move of
the strategy, and the bias satisfies `x v = w(e_v) - η v + x (next v)` for the chosen move `e_v`.
The mean is then the mean weight of the simple cycle reached
(`Maths.HowardIteration.IsMeanBias.mean_eq_cycleMean`). -/
structure IsMeanBias (choice : G.PositionalStrategy) (mean bias : V → ℝ) : Prop where
  /-- The mean is constant along every move of the strategy. -/
  mean_next : ∀ vertex, mean (choice.next vertex) = mean vertex
  /-- The bias at a vertex is the weight of its move, minus its mean, plus the bias at the
  target. -/
  bias_eq : ∀ vertex,
    bias vertex = weight (choice vertex).1 - mean vertex + bias (choice.next vertex)

variable (G) in
/-- The *appraisal* `w - η t + x t` of a move to `t` of weight `w`, for a mean `η` and a bias
`x`. -/
def appraisal (mean bias : V → ℝ) (edge : E) : ℝ :=
  weight edge - mean (G.target edge) + bias (G.target edge)

variable (G) in
/-- A vertex *has a mean move* when it has a move to a target of larger mean.  These are the
vertices that switch in a mean step. -/
def HasMeanMove (mean : V → ℝ) (vertex : V) : Prop :=
  ∃ edge, G.source edge = vertex ∧ mean vertex < mean (G.target edge)

variable (G) in
/-- A vertex *has a bias move* when it has a move to a target of its own mean whose appraisal
exceeds its bias.  These are the vertices that switch in a bias step. -/
def HasBiasMove (mean bias : V → ℝ) (vertex : V) : Prop :=
  ∃ edge, G.source edge = vertex ∧ mean (G.target edge) = mean vertex ∧
    bias vertex < appraisal G weight mean bias edge

/-- A *mean step* (also called a gain step) from a positional strategy with mean `mean`: some
vertex has a move to a target of larger mean, exactly those vertices switch, and each switches
to some move of largest target mean. -/
structure IsMeanStep (choice : G.PositionalStrategy) (mean : V → ℝ)
    (choice' : G.PositionalStrategy) : Prop where
  /-- Some vertex has a move to a target of larger mean. -/
  exists_hasMeanMove : ∃ vertex, HasMeanMove G mean vertex
  /-- Such a vertex switches to a move of largest target mean. -/
  le_mean_next : ∀ vertex, HasMeanMove G mean vertex → ∀ edge, G.source edge = vertex →
    mean (G.target edge) ≤ mean (choice'.next vertex)
  /-- The other vertices keep their moves. -/
  eq_of_not_hasMeanMove : ∀ vertex, ¬HasMeanMove G mean vertex → choice' vertex = choice vertex

/-- A *bias step* from a positional strategy with mean `mean` and bias `bias`: no vertex has a
move to a target of larger mean, some vertex has a move to a target of its own mean whose
appraisal exceeds its bias, exactly those vertices switch, and each switches to a move of largest
appraisal among its moves to targets of its own mean. -/
structure IsBiasStep (choice : G.PositionalStrategy) (mean bias : V → ℝ)
    (choice' : G.PositionalStrategy) : Prop where
  /-- No vertex has a move to a target of larger mean. -/
  not_hasMeanMove : ∀ vertex, ¬HasMeanMove G mean vertex
  /-- Some vertex has an improving move. -/
  exists_hasBiasMove : ∃ vertex, HasBiasMove G weight mean bias vertex
  /-- A switching vertex moves to a target of its own mean. -/
  mean_next_of_hasBiasMove : ∀ vertex, HasBiasMove G weight mean bias vertex →
    mean (choice'.next vertex) = mean vertex
  /-- A switching vertex moves to a best appraisal among its moves to targets of its own
  mean. -/
  appraisal_le_of_hasBiasMove : ∀ vertex, HasBiasMove G weight mean bias vertex →
    ∀ edge, G.source edge = vertex → mean (G.target edge) = mean vertex →
      appraisal G weight mean bias edge ≤ appraisal G weight mean bias (choice' vertex).1
  /-- The other vertices keep their moves. -/
  eq_of_not_hasBiasMove : ∀ vertex, ¬HasBiasMove G weight mean bias vertex →
    choice' vertex = choice vertex

/-- A step of Howard's algorithm from a positional strategy with mean–bias pair `mean, bias`: a
mean step or a bias step. -/
def IsStep (choice : G.PositionalStrategy) (mean bias : V → ℝ)
    (choice' : G.PositionalStrategy) : Prop :=
  IsMeanStep choice mean choice' ∨ IsBiasStep weight choice mean bias choice'

/-- A step from `choice` to `choice'` *creates a closed walk* when some vertex on a closed walk
of `choice'` has changed its move; equivalently `choice'` has a closed walk that `choice` does
not. -/
def CreatesClosedWalk (choice choice' : G.PositionalStrategy) : Prop :=
  ∃ vertex ∈ periodicPts choice'.next, choice' vertex ≠ choice vertex

/-- The play of `choice'` from a vertex *reaches a created closed walk* when it visits a vertex
on a closed walk of `choice'` whose move differs from that of `choice`. -/
def ReachesCreatedClosedWalk (choice choice' : G.PositionalStrategy) (vertex : V) : Prop :=
  ∃ k, choice'.next^[k] vertex ∈ periodicPts choice'.next ∧
    choice' (choice'.next^[k] vertex) ≠ choice (choice'.next^[k] vertex)

/-- The new bias is *inherited* on the closed walks a step keeps: on every closed walk of
`choice'` all of whose moves are moves of `choice`, the new bias equals the old one. -/
def InheritsBias (choice choice' : G.PositionalStrategy) (bias bias' : V → ℝ) : Prop :=
  ∀ vertex ∈ periodicPts choice'.next,
    (∀ k, choice' (choice'.next^[k] vertex) = choice (choice'.next^[k] vertex)) →
      bias' vertex = bias vertex

/-- A *run* of Howard's algorithm with `n` steps: positional strategies with mean–bias pairs,
consecutive strategies related by a step, and every new bias inherited on the closed walks its
step keeps. -/
structure IsRun (choice : ℕ → G.PositionalStrategy) (mean bias : ℕ → V → ℝ) (n : ℕ) : Prop
    where
  /-- Every strategy of the run comes with a mean–bias pair. -/
  isMeanBias : ∀ t ≤ n, IsMeanBias weight (choice t) (mean t) (bias t)
  /-- Consecutive strategies are related by a step. -/
  isStep : ∀ t < n, IsStep weight (choice t) (mean t) (bias t) (choice (t + 1))
  /-- Every new bias is inherited on the closed walks its step keeps. -/
  inheritsBias : ∀ t < n, InheritsBias (choice t) (choice (t + 1)) (bias t) (bias (t + 1))

variable {weight}

namespace IsMeanBias

variable {choice choice' : G.PositionalStrategy} {mean bias mean' bias' : V → ℝ}

/-- The mean is constant along the play. -/
theorem mean_iterate (h : IsMeanBias weight choice mean bias) (k : ℕ) (vertex : V) :
    mean (choice.next^[k] vertex) = mean vertex := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', h.mean_next, ih]

/-- The moves of the strategy have appraisal equal to the bias. -/
theorem appraisal_self (h : IsMeanBias weight choice mean bias) (vertex : V) :
    appraisal G weight mean bias (choice vertex).1 = bias vertex := by
  change weight (choice vertex).1 - mean (choice.next vertex) + bias (choice.next vertex) = _
  rw [h.mean_next, ← h.bias_eq]

/-- **The mean is the mean around a closed walk.**  Over a period of a periodic point, the
weights of the moves sum to the period times the mean. -/
theorem sum_weight_eq (h : IsMeanBias weight choice mean bias) {n : ℕ} {vertex : V}
    (hvertex : IsPeriodicPt choice.next n vertex) :
    ∑ i ∈ range n, weight (choice.playEdge vertex i) = n * mean vertex := by
  have htel := sum_range_sub_iterate hvertex bias
  have hterm : ∀ i ∈ range n, bias (choice.next^[i] vertex) - bias (choice.next^[i + 1] vertex) =
      weight (choice.playEdge vertex i) - mean vertex := by
    intro i _
    rw [iterate_succ_apply', h.bias_eq (choice.next^[i] vertex), h.mean_iterate]
    simp only [playEdge, playVertex]
    ring
  rw [sum_congr rfl hterm, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at htel
  linarith

/-- **The mean is the mean weight of the simple cycle reached.** -/
theorem mean_eq_cycleMean [Fintype V] (h : IsMeanBias weight choice mean bias) (vertex : V) :
    mean vertex = choice.cycleMean weight vertex := by
  have hpos : (0 : ℝ) < choice.cycleLength vertex := by
    exact_mod_cast cycleLength_pos choice vertex
  have hsum := h.sum_weight_eq (isPeriodicPt_minimalPeriod choice.next (choice.cycleBase vertex))
  have hbase : mean (choice.cycleBase vertex) = mean vertex := h.mean_iterate _ vertex
  rw [hbase] at hsum
  rw [cycleMean, cycleWeight]
  change mean vertex = (∑ k ∈ range (minimalPeriod choice.next (choice.cycleBase vertex)),
    weight (choice.playEdge (choice.cycleBase vertex) k)) / (choice.cycleLength vertex : ℝ)
  rw [hsum]
  change mean vertex = (choice.cycleLength vertex : ℝ) * mean vertex / choice.cycleLength vertex
  field_simp

/-- **Uniqueness of the mean.**  Any two mean–bias pairs of a positional strategy have the same
mean. -/
theorem mean_unique [Fintype V] (h : IsMeanBias weight choice mean bias)
    (h' : IsMeanBias weight choice mean' bias') : mean' = mean :=
  funext fun vertex => by rw [h.mean_eq_cycleMean vertex, h'.mean_eq_cycleMean vertex]

/-- **The mean on a kept closed walk.**  If `choice` makes the same moves as `choice'` along a
closed walk of `choice'`, the means of their mean–bias pairs agree on it. -/
theorem mean_eq_of_agree (h : IsMeanBias weight choice mean bias)
    (h' : IsMeanBias weight choice' mean' bias') {vertex : V}
    (hvertex : vertex ∈ periodicPts choice'.next)
    (hagree : ∀ k, choice' (choice'.next^[k] vertex) = choice (choice'.next^[k] vertex)) :
    mean' vertex = mean vertex := by
  obtain ⟨n, hn, hper⟩ := hvertex
  have hit := iterate_next_eq_of_agree hagree
  have hper' : IsPeriodicPt choice.next n vertex := by
    change choice.next^[n] vertex = vertex
    rw [hit]
    exact hper
  have hsum := h.sum_weight_eq hper'
  have hsum' := h'.sum_weight_eq hper
  have hedge : ∀ i ∈ range n, weight (choice.playEdge vertex i) =
      weight (choice'.playEdge vertex i) := by
    intro i _
    simp only [playEdge, playVertex]
    rw [hit i, hagree i]
  rw [sum_congr rfl hedge, hsum'] at hsum
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  exact mul_left_cancel₀ hn' hsum

/-- Two biases with the same mean differ by the same amount at a vertex and at its successor. -/
theorem sub_bias_next (h : IsMeanBias weight choice mean bias)
    (h' : IsMeanBias weight choice mean bias') (vertex : V) :
    bias' (choice.next vertex) - bias (choice.next vertex) = bias' vertex - bias vertex := by
  rw [h.bias_eq vertex, h'.bias_eq vertex]
  ring

/-- **The bias is unique up to a constant on each basin.**  Two biases with the same mean differ
by the same amount at a vertex and at every vertex of its play. -/
theorem sub_bias_iterate (h : IsMeanBias weight choice mean bias)
    (h' : IsMeanBias weight choice mean bias') (k : ℕ) (vertex : V) :
    bias' (choice.next^[k] vertex) - bias (choice.next^[k] vertex) =
      bias' vertex - bias vertex := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', h.sub_bias_next h', ih]

end IsMeanBias

/-- A step that creates no closed walk keeps every move along every closed walk of the new
strategy. -/
theorem agree_of_not_createsClosedWalk {choice choice' : G.PositionalStrategy}
    (hcreate : ¬CreatesClosedWalk choice choice') {vertex : V}
    (hvertex : vertex ∈ periodicPts choice'.next) (k : ℕ) :
    choice' (choice'.next^[k] vertex) = choice (choice'.next^[k] vertex) := by
  by_contra hne
  exact hcreate ⟨_, iterate_mem_periodicPts hvertex k, hne⟩

/-- **Normalizations at one vertex of each closed walk.**  If the new bias equals the old one at
some vertex of every closed walk that a step keeps, it is inherited on all of them.  This covers
the normalization by `0` at the least vertex of each closed walk (applied to both biases), the
normalization keeping the old bias at the least vertex, and the one keeping it at the first
repetition of a walk. -/
theorem inheritsBias_of_exists {choice choice' : G.PositionalStrategy}
    {mean bias mean' bias' : V → ℝ} (h : IsMeanBias weight choice mean bias)
    (h' : IsMeanBias weight choice' mean' bias')
    (hnorm : ∀ vertex ∈ periodicPts choice'.next,
      (∀ k, choice' (choice'.next^[k] vertex) = choice (choice'.next^[k] vertex)) →
        ∃ k, bias' (choice'.next^[k] vertex) = bias (choice'.next^[k] vertex)) :
    InheritsBias choice choice' bias bias' := by
  intro vertex hvertex hagree
  obtain ⟨k, hk⟩ := hnorm vertex hvertex hagree
  have hstep : ∀ j, bias' (choice'.next^[j] vertex) - bias (choice'.next^[j] vertex) =
      bias' vertex - bias vertex := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← ih]
      set x := choice'.next^[j] vertex with hx
      have hxper : x ∈ periodicPts choice'.next := iterate_mem_periodicPts hvertex j
      have hxagree := agree_iterate hagree j
      rw [← hx] at hxagree
      have hmean := h.mean_eq_of_agree h' hxper hxagree
      have hmove : choice' x = choice x := by simpa using hxagree 0
      have hnext : choice.next x = choice'.next x := by
        change G.target (choice x).1 = G.target (choice' x).1
        rw [hmove]
      rw [iterate_succ_apply', h'.bias_eq x, h.bias_eq x, hmean, hmove, hnext]
      ring
  have := hstep k
  rw [hk, sub_self] at this
  linarith

/-! ### Mean steps -/

namespace IsMeanStep

variable {choice choice' : G.PositionalStrategy} {mean bias mean' bias' : V → ℝ}

/-- In a mean step only vertices with a mean move switch. -/
theorem hasMeanMove_of_ne (hstep : IsMeanStep choice mean choice') {vertex : V}
    (hvertex : choice' vertex ≠ choice vertex) : HasMeanMove G mean vertex := by
  by_contra hnot
  exact hvertex (hstep.eq_of_not_hasMeanMove vertex hnot)

/-- A vertex with a mean move switches to a target of strictly larger old mean. -/
theorem mean_lt_mean_next (hstep : IsMeanStep choice mean choice') {vertex : V}
    (hvertex : HasMeanMove G mean vertex) : mean vertex < mean (choice'.next vertex) := by
  obtain ⟨edge, hedge, hlt⟩ := hvertex
  exact hlt.trans_le (hstep.le_mean_next vertex ⟨edge, hedge, hlt⟩ edge hedge)

/-- Along the new strategy of a mean step, the old means do not decrease. -/
theorem mean_le_mean_next (h : IsMeanBias weight choice mean bias)
    (hstep : IsMeanStep choice mean choice') (vertex : V) :
    mean vertex ≤ mean (choice'.next vertex) := by
  by_cases hvertex : HasMeanMove G mean vertex
  · exact (hstep.mean_lt_mean_next hvertex).le
  · change mean vertex ≤ mean (G.target (choice' vertex).1)
    rw [hstep.eq_of_not_hasMeanMove vertex hvertex]
    exact (h.mean_next vertex).ge

/-- Along the play of the new strategy of a mean step, the old means do not decrease. -/
theorem mean_le_iterate (h : IsMeanBias weight choice mean bias)
    (hstep : IsMeanStep choice mean choice') (k : ℕ) (vertex : V) :
    mean vertex ≤ mean (choice'.next^[k] vertex) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [iterate_succ_apply']
    exact ih.trans (hstep.mean_le_mean_next h _)

/-- **A mean step creates no closed walk.** -/
theorem not_createsClosedWalk (h : IsMeanBias weight choice mean bias)
    (hstep : IsMeanStep choice mean choice') : ¬CreatesClosedWalk choice choice' := by
  rintro ⟨vertex, ⟨n, hn, hper⟩, hne⟩
  have hlt := hstep.mean_lt_mean_next (hstep.hasMeanMove_of_ne hne)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hreturn : choice'.next^[m] (choice'.next vertex) = vertex := by
    rw [← iterate_succ_apply]
    exact hper
  have hle := hstep.mean_le_iterate h m (choice'.next vertex)
  rw [hreturn] at hle
  exact absurd hlt (not_lt.2 hle)

/-- **The new mean dominates the old mean of the new target.** -/
theorem mean_next_le [Fintype V] (h : IsMeanBias weight choice mean bias)
    (h' : IsMeanBias weight choice' mean' bias') (hstep : IsMeanStep choice mean choice')
    (vertex : V) : mean (choice'.next vertex) ≤ mean' vertex := by
  have hu := iterate_card_sub_one_mem_periodicPts choice'.next (choice'.next vertex)
  have hmean := h.mean_eq_of_agree h' hu
    (agree_of_not_createsClosedWalk (hstep.not_createsClosedWalk h) hu)
  have hu' : choice'.next^[Fintype.card V - 1] (choice'.next vertex) =
      choice'.next^[Fintype.card V - 1 + 1] vertex := (iterate_succ_apply _ _ _).symm
  rw [hu', h'.mean_iterate] at hmean
  rw [hmean, ← hu']
  exact hstep.mean_le_iterate h _ _

/-- A mean step does not decrease any mean. -/
theorem mean_le [Fintype V] (h : IsMeanBias weight choice mean bias)
    (h' : IsMeanBias weight choice' mean' bias') (hstep : IsMeanStep choice mean choice') :
    mean ≤ mean' := fun vertex =>
  (hstep.mean_le_mean_next h vertex).trans (hstep.mean_next_le h h' vertex)

/-- A mean step strictly raises the mean of every vertex with a mean move. -/
theorem mean_lt_of_hasMeanMove [Fintype V] (h : IsMeanBias weight choice mean bias)
    (h' : IsMeanBias weight choice' mean' bias') (hstep : IsMeanStep choice mean choice')
    {vertex : V} (hvertex : HasMeanMove G mean vertex) : mean vertex < mean' vertex :=
  (hstep.mean_lt_mean_next hvertex).trans_le (hstep.mean_next_le h h' vertex)

/-- **A mean step strictly raises the mean of every vertex that switches.** -/
theorem mean_lt_of_ne [Fintype V] (h : IsMeanBias weight choice mean bias)
    (h' : IsMeanBias weight choice' mean' bias') (hstep : IsMeanStep choice mean choice')
    {vertex : V} (hvertex : choice' vertex ≠ choice vertex) : mean vertex < mean' vertex :=
  hstep.mean_lt_of_hasMeanMove h h' (hstep.hasMeanMove_of_ne hvertex)

end IsMeanStep

/-! ### Bias steps -/

namespace IsBiasStep

variable {choice choice' : G.PositionalStrategy} {mean bias mean' bias' : V → ℝ}

/-- In a bias step only vertices with a bias move switch. -/
theorem hasBiasMove_of_ne (hstep : IsBiasStep weight choice mean bias choice') {vertex : V}
    (hvertex : choice' vertex ≠ choice vertex) : HasBiasMove G weight mean bias vertex := by
  by_contra hnot
  exact hvertex (hstep.eq_of_not_hasBiasMove vertex hnot)

/-- In a bias step every move of the new strategy goes to a target of equal old mean. -/
theorem mean_next (h : IsMeanBias weight choice mean bias)
    (hstep : IsBiasStep weight choice mean bias choice') (vertex : V) :
    mean (choice'.next vertex) = mean vertex := by
  by_cases hvertex : HasBiasMove G weight mean bias vertex
  · exact hstep.mean_next_of_hasBiasMove vertex hvertex
  · change mean (G.target (choice' vertex).1) = mean vertex
    rw [hstep.eq_of_not_hasBiasMove vertex hvertex]
    exact h.mean_next vertex

/-- The old mean is constant along the plays of the new strategy of a bias step. -/
theorem mean_iterate (h : IsMeanBias weight choice mean bias)
    (hstep : IsBiasStep weight choice mean bias choice') (k : ℕ) (vertex : V) :
    mean (choice'.next^[k] vertex) = mean vertex := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', hstep.mean_next h, ih]

/-- A vertex with a bias move switches to a move of appraisal strictly above its bias. -/
theorem lt_appraisal_of_hasBiasMove (hstep : IsBiasStep weight choice mean bias choice')
    {vertex : V} (hvertex : HasBiasMove G weight mean bias vertex) :
    bias vertex < appraisal G weight mean bias (choice' vertex).1 := by
  obtain ⟨edge, hedge, hmean, hlt⟩ := hvertex
  exact hlt.trans_le
    (hstep.appraisal_le_of_hasBiasMove vertex ⟨edge, hedge, hmean, hlt⟩ edge hedge hmean)

/-- In a bias step the appraisal of every new move is at least the bias. -/
theorem le_appraisal (h : IsMeanBias weight choice mean bias)
    (hstep : IsBiasStep weight choice mean bias choice') (vertex : V) :
    bias vertex ≤ appraisal G weight mean bias (choice' vertex).1 := by
  by_cases hvertex : HasBiasMove G weight mean bias vertex
  · exact (hstep.lt_appraisal_of_hasBiasMove hvertex).le
  · rw [hstep.eq_of_not_hasBiasMove vertex hvertex, h.appraisal_self]

/-- In a bias step the appraisal of the move of a switched vertex is strictly above its bias. -/
theorem lt_appraisal_of_ne (hstep : IsBiasStep weight choice mean bias choice') {vertex : V}
    (hvertex : choice' vertex ≠ choice vertex) :
    bias vertex < appraisal G weight mean bias (choice' vertex).1 :=
  hstep.lt_appraisal_of_hasBiasMove (hstep.hasBiasMove_of_ne hvertex)

/-- The appraisal of a new move of a bias step, in terms of the old mean at its source. -/
theorem appraisal_eq (h : IsMeanBias weight choice mean bias)
    (hstep : IsBiasStep weight choice mean bias choice') (vertex : V) :
    appraisal G weight mean bias (choice' vertex).1 =
      weight (choice' vertex).1 - mean vertex + bias (choice'.next vertex) := by
  change weight (choice' vertex).1 - mean (choice'.next vertex) + bias (choice'.next vertex) = _
  rw [hstep.mean_next h]

/-- Around a periodic point of the new strategy of a bias step, the bias steps are bounded by the
weights minus the old mean. -/
private theorem sub_le_weight (h : IsMeanBias weight choice mean bias)
    (hstep : IsBiasStep weight choice mean bias choice') (vertex : V) (i : ℕ) :
    bias (choice'.next^[i] vertex) - bias (choice'.next^[i + 1] vertex) ≤
      weight (choice'.playEdge vertex i) - mean vertex := by
  have hle := hstep.le_appraisal h (choice'.next^[i] vertex)
  rw [hstep.appraisal_eq h, hstep.mean_iterate h] at hle
  rw [iterate_succ_apply']
  simp only [playEdge, playVertex]
  linarith

/-- On a closed walk of the new strategy of a bias step, the new mean is at least the old one. -/
theorem mean_le_of_isPeriodicPt (h : IsMeanBias weight choice mean bias)
    (h' : IsMeanBias weight choice' mean' bias')
    (hstep : IsBiasStep weight choice mean bias choice') {n : ℕ} (hn : 0 < n) {vertex : V}
    (hvertex : IsPeriodicPt choice'.next n vertex) : mean vertex ≤ mean' vertex := by
  have htel := sum_range_sub_iterate hvertex bias
  have hle : ∑ i ∈ range n, (bias (choice'.next^[i] vertex) -
      bias (choice'.next^[i + 1] vertex)) ≤
      ∑ i ∈ range n, (weight (choice'.playEdge vertex i) - mean vertex) :=
    sum_le_sum fun i _ => sub_le_weight h hstep vertex i
  rw [htel, sum_sub_distrib, h'.sum_weight_eq hvertex, sum_const, card_range,
    nsmul_eq_mul] at hle
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  exact le_of_mul_le_mul_left (by linarith) hn'

/-- On a closed walk of the new strategy of a bias step through a switched vertex, the new mean
is strictly above the old one. -/
theorem mean_lt_of_isPeriodicPt (h : IsMeanBias weight choice mean bias)
    (h' : IsMeanBias weight choice' mean' bias')
    (hstep : IsBiasStep weight choice mean bias choice') {n : ℕ} (hn : 0 < n) {vertex : V}
    (hvertex : IsPeriodicPt choice'.next n vertex) (hne : choice' vertex ≠ choice vertex) :
    mean vertex < mean' vertex := by
  have htel := sum_range_sub_iterate hvertex bias
  have hfirst : bias (choice'.next^[0] vertex) - bias (choice'.next^[0 + 1] vertex) <
      weight (choice'.playEdge vertex 0) - mean vertex := by
    have hlt := hstep.lt_appraisal_of_ne hne
    rw [hstep.appraisal_eq h] at hlt
    simp only [iterate_zero_apply, zero_add, iterate_one, playEdge, playVertex]
    linarith
  have hlt : ∑ i ∈ range n, (bias (choice'.next^[i] vertex) -
      bias (choice'.next^[i + 1] vertex)) <
      ∑ i ∈ range n, (weight (choice'.playEdge vertex i) - mean vertex) :=
    sum_lt_sum (fun i _ => sub_le_weight h hstep vertex i) ⟨0, mem_range.2 hn, hfirst⟩
  rw [htel, sum_sub_distrib, h'.sum_weight_eq hvertex, sum_const, card_range,
    nsmul_eq_mul] at hlt
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  exact lt_of_mul_lt_mul_left (by linarith) hn'.le

/-- **A bias step strictly raises the mean of every vertex reaching a created closed walk.** -/
theorem mean_lt_of_reachesCreatedClosedWalk (h : IsMeanBias weight choice mean bias)
    (h' : IsMeanBias weight choice' mean' bias')
    (hstep : IsBiasStep weight choice mean bias choice') {vertex : V}
    (hvertex : ReachesCreatedClosedWalk choice choice' vertex) : mean vertex < mean' vertex := by
  obtain ⟨k, ⟨n, hn, hper⟩, hne⟩ := hvertex
  have hlt := hstep.mean_lt_of_isPeriodicPt h h' hn hper hne
  rwa [h'.mean_iterate, hstep.mean_iterate h] at hlt

/-- **A bias step keeps the mean of every vertex not reaching a created closed walk.** -/
theorem mean_eq_of_not_reachesCreatedClosedWalk [Fintype V]
    (h : IsMeanBias weight choice mean bias) (h' : IsMeanBias weight choice' mean' bias')
    (hstep : IsBiasStep weight choice mean bias choice') {vertex : V}
    (hvertex : ¬ReachesCreatedClosedWalk choice choice' vertex) : mean' vertex = mean vertex := by
  have hu := iterate_card_sub_one_mem_periodicPts choice'.next vertex
  have hagree : ∀ k, choice' (choice'.next^[k] (choice'.next^[Fintype.card V - 1] vertex)) =
      choice (choice'.next^[k] (choice'.next^[Fintype.card V - 1] vertex)) := by
    intro k
    by_contra hne
    rw [← iterate_add_apply] at hne
    exact hvertex ⟨k + (Fintype.card V - 1), by
      rw [iterate_add_apply]
      exact iterate_mem_periodicPts hu k, hne⟩
  have hmean := h.mean_eq_of_agree h' hu hagree
  rwa [h'.mean_iterate, hstep.mean_iterate h] at hmean

/-- A bias step does not decrease any mean. -/
theorem mean_le [Fintype V] (h : IsMeanBias weight choice mean bias)
    (h' : IsMeanBias weight choice' mean' bias')
    (hstep : IsBiasStep weight choice mean bias choice') : mean ≤ mean' := fun vertex => by
  by_cases hvertex : ReachesCreatedClosedWalk choice choice' vertex
  · exact (hstep.mean_lt_of_reachesCreatedClosedWalk h h' hvertex).le
  · exact (hstep.mean_eq_of_not_reachesCreatedClosedWalk h h' hvertex).ge

/-- A bias step that creates no closed walk keeps every mean. -/
theorem mean_eq_of_not_createsClosedWalk [Fintype V] (h : IsMeanBias weight choice mean bias)
    (h' : IsMeanBias weight choice' mean' bias')
    (hstep : IsBiasStep weight choice mean bias choice')
    (hcreate : ¬CreatesClosedWalk choice choice') : mean' = mean :=
  funext fun _ => hstep.mean_eq_of_not_reachesCreatedClosedWalk h h'
    fun ⟨_, hk, hne⟩ => hcreate ⟨_, hk, hne⟩

end IsBiasStep

/-- **Means never decrease.** -/
theorem IsStep.mean_le [Fintype V] {choice choice' : G.PositionalStrategy}
    {mean bias mean' bias' : V → ℝ} (h : IsMeanBias weight choice mean bias)
    (h' : IsMeanBias weight choice' mean' bias') (hstep : IsStep weight choice mean bias choice') :
    mean ≤ mean' :=
  hstep.elim (fun hmean => hmean.mean_le h h') fun hbias => hbias.mean_le h h'

/-! ### Evaluation above the current iterate -/

variable (weight) in
/-- The step operator of a positional strategy with mean `mean` on `[-∞, ∞]^V`:
`B(y)_v = w(e_v) - η v + y (next v)`.  Its edge maps are translations along the reversed
moves. -/
def biasOperator (choice : G.PositionalStrategy) (mean : V → ℝ) :
    (V → EReal) →o (V → EReal) where
  toFun family vertex :=
    ((weight (choice vertex).1 - mean vertex : ℝ) : EReal) + family (choice.next vertex)
  monotone' _ _ hle vertex := by
    dsimp only
    gcongr
    exact hle _

/-- The step operator at a vertex. -/
theorem biasOperator_apply (choice : G.PositionalStrategy) (mean : V → ℝ)
    (family : V → EReal) (vertex : V) :
    biasOperator weight choice mean family vertex =
      ((weight (choice vertex).1 - mean vertex : ℝ) : EReal) + family (choice.next vertex) :=
  rfl

/-- **Evaluation above the current iterate.**  Let `bias'` be the bias of a mean–bias pair of a
positional strategy with mean `mean`, and `bias` a family below its step operator, `bias v ≤
w(e_v) - η v + bias (next v)`, that agrees with `bias'` on the closed walks of the strategy.  Then
`bias'` is the least fixed point of the step operator above `bias`, as a family of `[-∞, ∞]`. -/
theorem coe_bias_eq_lfpAbove [Fintype V] {choice : G.PositionalStrategy}
    {mean bias bias' : V → ℝ} (h' : IsMeanBias weight choice mean bias')
    (hpost : ∀ vertex,
      bias vertex ≤ weight (choice vertex).1 - mean vertex + bias (choice.next vertex))
    (hcycle : ∀ vertex ∈ periodicPts choice.next, bias' vertex = bias vertex) :
    (fun vertex => (bias' vertex : EReal)) =
      StrategyIteration.lfpAbove (biasOperator weight choice mean)
        fun vertex => (bias vertex : EReal) := by
  have hle : ∀ vertex, bias vertex ≤ bias' vertex := by
    refine forall_of_mem_periodicPts (f := choice.next) (fun vertex hvertex =>
      (hcycle vertex hvertex).ge) fun vertex hnext => ?_
    rw [h'.bias_eq vertex]
    linarith [hpost vertex]
  have hcoe : ∀ vertex, (bias' vertex : EReal) =
      ((weight (choice vertex).1 - mean vertex : ℝ) : EReal) +
        (bias' (choice.next vertex) : EReal) := fun vertex => by
    rw [h'.bias_eq vertex, EReal.coe_add]
  have hfix : biasOperator weight choice mean (fun vertex => (bias' vertex : EReal)) =
      fun vertex => (bias' vertex : EReal) :=
    funext fun vertex => (hcoe vertex).symm
  refine le_antisymm (fun vertex => ?_)
    (StrategyIteration.lfpAbove_le (fun vertex => EReal.coe_le_coe_iff.2 (hle vertex)) hfix.le)
  have hlow : (fun vertex => (bias vertex : EReal)) ≤
      StrategyIteration.lfpAbove (biasOperator weight choice mean)
        fun vertex => (bias vertex : EReal) :=
    StrategyIteration.le_lfpAbove
  have hpre := StrategyIteration.map_lfpAbove_le (f := biasOperator weight choice mean)
    (x := fun vertex => (bias vertex : EReal))
  have key : ∀ vertex, (bias' vertex : EReal) ≤
      StrategyIteration.lfpAbove (biasOperator weight choice mean)
        (fun vertex => (bias vertex : EReal)) vertex := by
    refine forall_of_mem_periodicPts (f := choice.next) (fun vertex hvertex => ?_)
      fun vertex hnext => ?_
    · rw [hcycle vertex hvertex]
      exact hlow vertex
    · rw [hcoe vertex]
      refine le_trans ?_ (hpre vertex)
      rw [biasOperator_apply]
      gcongr
  exact key vertex

/-- The old bias lies below the step operator of the new strategy of a bias step. -/
theorem IsBiasStep.le_weight_sub_add {choice choice' : G.PositionalStrategy}
    {mean bias : V → ℝ} (h : IsMeanBias weight choice mean bias)
    (hstep : IsBiasStep weight choice mean bias choice') (vertex : V) :
    bias vertex ≤ weight (choice' vertex).1 - mean vertex + bias (choice'.next vertex) := by
  rw [← hstep.appraisal_eq h]
  exact hstep.le_appraisal h vertex

/-- **Evaluation above the current iterate for a bias step.**  For a bias step that creates no
closed walk, with the new bias inherited on the closed walks of the new strategy, the new bias is
`Maths.StrategyIteration.lfpAbove` of the step operator of the new strategy at the old bias. -/
theorem IsBiasStep.coe_bias_eq_lfpAbove [Fintype V] {choice choice' : G.PositionalStrategy}
    {mean bias mean' bias' : V → ℝ} (h : IsMeanBias weight choice mean bias)
    (h' : IsMeanBias weight choice' mean' bias')
    (hstep : IsBiasStep weight choice mean bias choice')
    (hcreate : ¬CreatesClosedWalk choice choice')
    (hinherit : InheritsBias choice choice' bias bias') :
    (fun vertex => (bias' vertex : EReal)) =
      StrategyIteration.lfpAbove (biasOperator weight choice' mean)
        fun vertex => (bias vertex : EReal) := by
  have hmean := hstep.mean_eq_of_not_createsClosedWalk h h' hcreate
  subst hmean
  exact HowardIteration.coe_bias_eq_lfpAbove h' (hstep.le_weight_sub_add h) fun vertex hvertex =>
    hinherit vertex hvertex (agree_of_not_createsClosedWalk hcreate hvertex)

/-- **Monotonicity of the bias.**  A bias step that creates no closed walk, with the new bias
inherited on the closed walks it keeps, does not decrease the bias. -/
theorem IsBiasStep.bias_le [Fintype V] {choice choice' : G.PositionalStrategy}
    {mean bias mean' bias' : V → ℝ} (h : IsMeanBias weight choice mean bias)
    (h' : IsMeanBias weight choice' mean' bias')
    (hstep : IsBiasStep weight choice mean bias choice')
    (hcreate : ¬CreatesClosedWalk choice choice')
    (hinherit : InheritsBias choice choice' bias bias') :
    bias ≤ bias' := fun vertex => by
  have hlow := StrategyIteration.le_lfpAbove (f := biasOperator weight choice' mean)
    (x := fun vertex => (bias vertex : EReal)) vertex
  rw [← hstep.coe_bias_eq_lfpAbove h h' hcreate hinherit] at hlow
  exact EReal.coe_le_coe_iff.1 hlow

/-- In a bias step that creates no closed walk, with the new bias inherited on the closed walks
it keeps, the new bias dominates the old appraisal of the new move. -/
theorem IsBiasStep.appraisal_le_bias [Fintype V] {choice choice' : G.PositionalStrategy}
    {mean bias mean' bias' : V → ℝ} (h : IsMeanBias weight choice mean bias)
    (h' : IsMeanBias weight choice' mean' bias')
    (hstep : IsBiasStep weight choice mean bias choice')
    (hcreate : ¬CreatesClosedWalk choice choice')
    (hinherit : InheritsBias choice choice' bias bias')
    (vertex : V) : appraisal G weight mean bias (choice' vertex).1 ≤ bias' vertex := by
  have hmean := hstep.mean_eq_of_not_createsClosedWalk h h' hcreate
  have hle := hstep.bias_le h h' hcreate hinherit (choice'.next vertex)
  rw [hstep.appraisal_eq h, h'.bias_eq vertex, hmean]
  linarith

/-! ### Independence of the normalization -/

variable (weight) in
/-- The closed walks of a positional strategy have pairwise distinct means: two vertices on
closed walks with equal cycle means lie on the same closed walk. -/
def HasDistinctCycleMeans [Fintype V] (choice : G.PositionalStrategy) : Prop :=
  ∀ vertex ∈ periodicPts choice.next, ∀ vertex' ∈ periodicPts choice.next,
    choice.cycleMean weight vertex = choice.cycleMean weight vertex' →
      ∃ k, choice.next^[k] vertex = vertex'

/-- The closed walks of a positional strategy have distinct means when any two of its periodic
points lie on one closed walk. -/
theorem hasDistinctCycleMeans_of_forall_exists_iterate [Fintype V] {choice : G.PositionalStrategy}
    (h : ∀ vertex ∈ periodicPts choice.next, ∀ vertex' ∈ periodicPts choice.next,
      ∃ k, choice.next^[k] vertex = vertex') :
    HasDistinctCycleMeans weight choice :=
  fun vertex hvertex vertex' hvertex' _ => h vertex hvertex vertex' hvertex'

/-- **One terminal vertex.**  If the play of a positional strategy from every vertex reaches one
vertex, any two periodic points lie on one closed walk, so the closed walks have distinct
means. -/
theorem hasDistinctCycleMeans_of_forall_exists_iterate_eq [Fintype V]
    {choice : G.PositionalStrategy} (v₀ : V)
    (h : ∀ v, ∃ m, choice.next^[m] v = v₀) : HasDistinctCycleMeans weight choice := by
  refine hasDistinctCycleMeans_of_forall_exists_iterate fun v _ v' hv' => ?_
  obtain ⟨m, hm⟩ := h v
  obtain ⟨n, hn, hper⟩ := hv'
  obtain ⟨a, ha⟩ := h v'
  refine ⟨(n * a - a) + m, ?_⟩
  rw [iterate_add_apply, hm, ← ha, ← iterate_add_apply,
    Nat.sub_add_cancel (Nat.le_mul_of_pos_left a hn)]
  exact (hper.mul_const a).eq

variable (weight) in
/-- A bias step stays a bias step when the bias is shifted by an amount that is equal at the
endpoints of every move between vertices of equal mean. -/
theorem IsBiasStep.of_sub_eq {choice choice' : G.PositionalStrategy} {mean bias bias' : V → ℝ}
    (hshift : ∀ edge, mean (G.target edge) = mean (G.source edge) →
      bias' (G.target edge) - bias (G.target edge) = bias' (G.source edge) - bias (G.source edge))
    (hstep : IsBiasStep weight choice mean bias choice') :
    IsBiasStep weight choice mean bias' choice' := by
  have happ : ∀ edge, mean (G.target edge) = mean (G.source edge) →
      appraisal G weight mean bias' edge =
        appraisal G weight mean bias edge + (bias' (G.source edge) - bias (G.source edge)) := by
    intro edge hedge
    have := hshift edge hedge
    rw [appraisal, appraisal]
    linarith
  have hmove : ∀ vertex, HasBiasMove G weight mean bias' vertex ↔
      HasBiasMove G weight mean bias vertex := by
    intro vertex
    constructor
    · rintro ⟨edge, rfl, hmean, hlt⟩
      refine ⟨edge, rfl, hmean, ?_⟩
      have := happ edge hmean
      linarith
    · rintro ⟨edge, rfl, hmean, hlt⟩
      refine ⟨edge, rfl, hmean, ?_⟩
      have := happ edge hmean
      linarith
  refine ⟨hstep.not_hasMeanMove, ?_, fun vertex hvertex =>
    hstep.mean_next_of_hasBiasMove vertex ((hmove vertex).1 hvertex), ?_, fun vertex hvertex =>
    hstep.eq_of_not_hasBiasMove vertex fun hold => hvertex ((hmove vertex).2 hold)⟩
  · obtain ⟨vertex, hvertex⟩ := hstep.exists_hasBiasMove
    exact ⟨vertex, (hmove vertex).2 hvertex⟩
  · intro vertex hvertex edge hedge hmean
    have hold := (hmove vertex).1 hvertex
    have hle := hstep.appraisal_le_of_hasBiasMove vertex hold edge hedge hmean
    have hsource := (choice' vertex).2
    have h1 := happ edge (by rw [hedge]; exact hmean)
    have h2 := happ (choice' vertex).1
      (by rw [hsource]; exact hstep.mean_next_of_hasBiasMove vertex hold)
    rw [h1, h2, hedge, hsource]
    linarith

/-- **Independence of the normalization.**  If the closed walks of a positional strategy have
pairwise distinct means, the steps from it do not depend on which mean–bias pair is used. -/
theorem isStep_iff_of_hasDistinctCycleMeans [Fintype V] {choice choice' : G.PositionalStrategy}
    {mean bias mean' bias' : V → ℝ} (h : IsMeanBias weight choice mean bias)
    (h' : IsMeanBias weight choice mean' bias') (hdistinct : HasDistinctCycleMeans weight choice) :
    IsStep weight choice mean bias choice' ↔ IsStep weight choice mean' bias' choice' := by
  have hunique := h.mean_unique h'
  rw [hunique] at h' ⊢
  have hconst : ∀ vertex vertex', mean vertex = mean vertex' →
      bias' vertex - bias vertex = bias' vertex' - bias vertex' := by
    intro vertex vertex' hmean
    have hu := iterate_card_sub_one_mem_periodicPts choice.next vertex
    have hu' := iterate_card_sub_one_mem_periodicPts choice.next vertex'
    have hcycle : choice.cycleMean weight (choice.next^[Fintype.card V - 1] vertex) =
        choice.cycleMean weight (choice.next^[Fintype.card V - 1] vertex') := by
      rw [← h.mean_eq_cycleMean, ← h.mean_eq_cycleMean, h.mean_iterate, h.mean_iterate, hmean]
    obtain ⟨k, hk⟩ := hdistinct _ hu _ hu' hcycle
    rw [← h.sub_bias_iterate h' (Fintype.card V - 1) vertex,
      ← h.sub_bias_iterate h' (Fintype.card V - 1) vertex', ← hk, h.sub_bias_iterate h' k]
  have hshift : ∀ edge, mean (G.target edge) = mean (G.source edge) →
      bias' (G.target edge) - bias (G.target edge) =
        bias' (G.source edge) - bias (G.source edge) :=
    fun edge hedge => hconst _ _ hedge
  have hshift' : ∀ edge, mean (G.target edge) = mean (G.source edge) →
      bias (G.target edge) - bias' (G.target edge) =
        bias (G.source edge) - bias' (G.source edge) := fun edge hedge => by
    have := hshift edge hedge
    linarith
  exact or_congr Iff.rfl
    ⟨IsBiasStep.of_sub_eq weight hshift, IsBiasStep.of_sub_eq weight hshift'⟩

/-- **A run does not depend on the normalization.**  If every positional strategy of a run has
closed walks with pairwise distinct means, the same strategies form a run with any other
mean–bias pairs inherited on the closed walks each step keeps. -/
theorem IsRun.of_hasDistinctCycleMeans [Fintype V] {choice : ℕ → G.PositionalStrategy}
    {mean bias mean' bias' : ℕ → V → ℝ} {n : ℕ} (hrun : IsRun weight choice mean bias n)
    (h' : ∀ t ≤ n, IsMeanBias weight (choice t) (mean' t) (bias' t))
    (hinherit : ∀ t < n, InheritsBias (choice t) (choice (t + 1)) (bias' t) (bias' (t + 1)))
    (hdistinct : ∀ t < n, HasDistinctCycleMeans weight (choice t)) :
    IsRun weight choice mean' bias' n :=
  ⟨h', fun t ht => (isStep_iff_of_hasDistinctCycleMeans (hrun.isMeanBias t ht.le) (h' t ht.le)
    (hdistinct t ht)).1 (hrun.isStep t ht), hinherit⟩

/-! ### Optimality without improving moves -/

/-- **A strategy without improving moves is optimal.**  If a constant mean `η` and a bias `x`
leave no vertex a move to a target of its mean whose appraisal exceeds its bias, then every
positional strategy has cycle mean at most `η` at every vertex: every move `v → t` of weight `w`
satisfies `w ≤ η + x v - x t`, and the biases cancel around a closed walk. -/
theorem cycleMean_le_of_not_hasBiasMove [Fintype V] {η : ℝ} {bias : V → ℝ}
    (h : ∀ v, ¬HasBiasMove G weight (fun _ => η) bias v) (π : G.PositionalStrategy) (v : V) :
    π.cycleMean weight v ≤ η := by
  have hle : ∀ edge, weight edge - η + bias (G.target edge) ≤ bias (G.source edge) := by
    intro edge
    by_contra hlt
    exact h (G.source edge) ⟨edge, rfl, rfl, lt_of_not_ge hlt⟩
  have hL : (0 : ℝ) < π.cycleLength v := by exact_mod_cast π.cycleLength_pos v
  have hper : IsPeriodicPt π.next (π.cycleLength v) (π.cycleBase v) :=
    isPeriodicPt_minimalPeriod π.next (π.cycleBase v)
  have htel := sum_range_sub_iterate hper bias
  have hterm : ∀ i ∈ range (π.cycleLength v), weight (π.playEdge (π.cycleBase v) i) ≤
      η + (bias (π.next^[i] (π.cycleBase v)) - bias (π.next^[i + 1] (π.cycleBase v))) := by
    intro i _
    have h1 := hle (π.playEdge (π.cycleBase v) i)
    have hs : G.source (π.playEdge (π.cycleBase v) i) = π.next^[i] (π.cycleBase v) :=
      (π (π.playVertex (π.cycleBase v) i)).2
    have ht : G.target (π.playEdge (π.cycleBase v) i) = π.next^[i + 1] (π.cycleBase v) := by
      rw [iterate_succ_apply']
      rfl
    rw [hs, ht] at h1
    linarith
  have hsum : π.cycleWeight weight v ≤ π.cycleLength v * η := by
    calc π.cycleWeight weight v
        = ∑ i ∈ range (π.cycleLength v), weight (π.playEdge (π.cycleBase v) i) := rfl
      _ ≤ ∑ i ∈ range (π.cycleLength v),
          (η + (bias (π.next^[i] (π.cycleBase v)) - bias (π.next^[i + 1] (π.cycleBase v)))) :=
        sum_le_sum hterm
      _ = π.cycleLength v * η := by
        rw [sum_add_distrib, htel, sum_const, card_range, nsmul_eq_mul]
        ring
  rw [cycleMean, div_le_iff₀ hL]
  linarith

end Maths.HowardIteration
