/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Graph.PositionalStrategy
public import Maths.Networks.MinMaxDuality
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Order.Preorder.Finite
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Mean-payoff games and positive affine min-max networks

A finite directed multigraph in which every vertex has an edge out of it is read as a game graph:
a token moves along edges, chosen by the maximizer at maximizing vertices and by the minimizer at
the others.  A positional strategy (`Maths.EdgeGraph.PositionalStrategy`) chooses one edge out of
every vertex, and a pair of them, combined along the vertex partition
(`Maths.EdgeGraph.PositionalStrategy.combine`), determines from every vertex a play that reaches a
simple cycle within as many moves as there are vertices.  For real weights on the edges, the
positional value at a vertex (`Maths.EdgeGraph.positionalValue`) is the minimum over positional
strategies of the minimizer of the maximum over positional strategies of the maximizer of the mean
weight of the simple cycle reached.  By the theorem of Ehrenfeucht and Mycielski it is the value
of the mean-payoff game over all strategies; that theorem is not proved here, and nothing below
uses it.

**The network of a game.**  Reverse every edge and give it the affine map
`y ↦ slope e * y + shift e` of `[0, ∞]` (`Maths.Transport.reverseAffine`), so that the incoming
edges of a vertex are its moves.  The min-max Bellman operator with lower data `0` and upper data
`⊤` takes the join of the values of the moves at maximizing vertices and their meet elsewhere; its
least fixed point is `Maths.Transport.affineMinMaxValue`.  The least fixed point of the operator of
a pair of positional strategies (`Maths.Transport.affinePairValue`) is the value of the play, the
sum of the series `∑ⱼ (∏_{i < j} slope eᵢ) * shift eⱼ` along its edges
(`Maths.Transport.affinePairValue_eq_playValue`).

**Positional min-max form.**  With positive shifts, the least fixed point at a vertex is the
minimum over positional strategies of the minimizer of the maximum over positional strategies of
the maximizer of the pair value (`Maths.Transport.affineMinMaxValue_eq_iInf_iSup`).  The minimizer
plays a strategy tight at the least fixed point.  Against a fixed strategy of the minimizer, the
maximizer plays a strategy whose family of play values is maximal among the finitely many: switching
one move to a strictly better one raises every play value, and the one at the switched vertex
strictly (`Maths.EdgeGraph.PositionalStrategy.playValue_le_and_lt_of_lt`), so a maximal family is
a pre-fixed point of the min-max operator.  This is where positive shifts are used: when the play
from the new move returns to the switched vertex, the new simple cycle either does not contract,
and the value there becomes `⊤`, or contracts to a fixed point above the old value.  The pair
value is finite exactly when the slope product of the simple cycle reached is below `1`
(`Maths.Transport.affinePairValue_lt_top_iff`), by the formula for the play value at a periodic
point (`Maths.EdgeGraph.PositionalStrategy.playValue_of_isPeriodicPt`).

**The sign of the positional value.**  If the slope product of each simple cycle reached by a play
is below `1` exactly when its weight is negative, then the least fixed point is finite at a vertex
exactly when the positional value there is negative
(`Maths.Transport.affineMinMaxValue_lt_top_iff`).
Slopes that form a sign encoding up to the number of vertices (`Maths.IsSignEncoding`) have this
property.  Three sign encodings are given.

* Powers `λ ^ w` with `λ > 1`, at every length; so the set where the least fixed point is finite
  does not depend on `λ` (`Maths.Transport.affineMinMaxValue_zpow_lt_top_iff`).
* The tied encoding of integer weights: slopes `1 + ε w'` with tied weights `w' = (n + 1) w + 1`,
  `ε = 1 / (2 n W'²)` and `W'` the largest `|w'|`.  On at most `n` edges a nonnegative weight gives
  tied weight at least `1`, and `x - 2 x² ≤ log (1 + x)` for `|x| ≤ 1/2` gives slope product at
  least `1`; a negative weight gives tied weight at most `-1`, and `1 + x ≤ exp x` gives slope
  product below `1` (`Maths.isSignEncoding_encodingSlope`).  The slopes are fractions whose
  numerators and denominators are at most `4 n ((n + 1) W + 1)²` for weights bounded by `W`
  (`Maths.exists_encodingSlope_eq_div`).  The tie shift is needed: with slopes `1 + ε w`, the two
  moves of weights `1` and `-1` between two vertices have slope product `1 - ε² < 1`, so the least
  fixed point is finite although the positional value is `0`
  (`Maths.Transport.affineMinMaxValue_untied_lt_top_and_positionalValue_eq_zero`).
* Conversely, slopes that are fractions of positive integers with denominators at most `2 ^ β`
  are a sign encoding of the integer weights `round (K log g) + n` with
  `K = (n² + 1) 2^(β n + 2)` (`Maths.isSignEncoding_logWeight`).

The tied and the converse encodings reduce the finiteness of the least fixed point of positive
rational affine min-max networks and the sign of the positional value of mean-payoff games to each
other (`Maths.Transport.affineMinMaxValue_encodingSlope_lt_top_iff`,
`Maths.Transport.affineMinMaxValue_lt_top_iff_logWeight`).  Only the sizes of the tied slopes are
bounded; the cost of computing either encoding is not formalized.

## Main definitions

* `Maths.Transport.reverseAffine`: the affine transport on the reverse of a game graph.
* `Maths.Transport.affineMinMaxValue` and `Maths.Transport.affinePairValue`: the least fixed points
  of the min-max operator and of the operator of a pair of positional strategies.
* `Maths.IsSignEncoding`: slopes whose products decide the sign of weights.
* `Maths.tiedWeight`, `Maths.tiedWeightBound`, `Maths.encodingScale`, and `Maths.encodingSlope`:
  the tied encoding of integer weights.
* `Maths.logWeightScale` and `Maths.logWeight`: the converse encoding of rational slopes.

## Main results

* `Maths.Transport.affinePairValue_eq_playValue`: the pair value is the play value.
* `Maths.Transport.exists_affinePairValue_le` and `Maths.Transport.exists_le_affinePairValue`:
  optimal positional strategies of the minimizer, and best positional responses of the maximizer.
* `Maths.Transport.affineMinMaxValue_eq_iInf_iSup`: **positional min-max form of the least fixed
  point**.
* `Maths.Transport.affinePairValue_lt_top_iff`: **finiteness of a pair value**.
* `Maths.Transport.affineMinMaxValue_lt_top_iff`: **finiteness decides the sign of the positional
  value**.
* `Maths.IsSignEncoding.cycleSlope_lt_one_iff`: sign encodings classify simple cycles reached by
  plays.
* `Maths.isSignEncoding_zpow` and `Maths.Transport.affineMinMaxValue_zpow_lt_top_iff`: powers of a
  base above `1`.
* `Maths.sub_two_mul_sq_le_log_one_add`: a quadratic lower bound for the logarithm.
* `Maths.isSignEncoding_encodingSlope` and
  `Maths.Transport.affineMinMaxValue_encodingSlope_lt_top_iff`: **the tied encoding of
  mean-payoff games**.
* `Maths.exists_encodingSlope_eq_div`: the sizes of the tied slopes.
* `Maths.Transport.affineMinMaxValue_untied_lt_top_and_positionalValue_eq_zero`: the encoding
  without the tie shift fails.
* `Maths.isSignEncoding_logWeight` and `Maths.Transport.affineMinMaxValue_lt_top_iff_logWeight`:
  **the converse encoding**.

## Implementation notes

The game graph carries the moves on its edges and the network lives on its reverse, so the
incoming edges of a vertex in the network are its moves and a positional strategy is a strategy of
`Maths.Transport.strategyPairBellman` that never chooses the lower or upper data.  Positional
strategies, their plays and the positional value are defined in `Maths.Graph.PositionalStrategy`;
every result here about the positional value assumes that every vertex has a move.  The reduction
of the winner at one vertex to the winners at all vertices, by gating every move, is in
`Maths.Networks.MeanPayoffGate`.

## TODO

* Positional determinacy, identifying the positional value with the value of the game over all
  strategies.

## References

* A. Ehrenfeucht and J. Mycielski, *Positional strategies for mean payoff games*, Internat. J.
  Game Theory 8 (1979), 109-113.
* U. Zwick and M. Paterson, *The complexity of mean payoff games on graphs*, Theoret. Comput. Sci.
  158 (1996), 343-359.

## Tags

mean-payoff game, positional strategy, deterministic game, min-max function, affine map, least
fixed point, strategy improvement, policy iteration, polynomial reduction, cycle mean
-/

@[expose] public section

noncomputable section

namespace Maths

universe uV uE

variable {V : Type uV} {E : Type uE}

open Finset Function
open scoped ENNReal NNReal

namespace Transport

open EdgeGraph EdgeGraph.PositionalStrategy

/-! ### Positive affine min-max networks -/

variable (G : EdgeGraph V E) (slope shift : E → ℝ≥0)

/-- The transport on the reverse of a game graph whose edge maps are the affine maps
`y ↦ slope e * y + shift e` of `[0, ∞]`: a move along `e` becomes an edge from its target back to
its source. -/
def reverseAffine : Transport G.reverse fun _ => ℝ≥0∞ where
  edgeMap edge y := slope edge * y + shift edge

/-- The edge maps of the affine transport. -/
@[simp] theorem reverseAffine_edgeMap (edge : E) (y : ℝ≥0∞) :
    (reverseAffine G slope shift).edgeMap edge y = slope edge * y + shift edge := rfl

/-- The edge maps of the affine transport are monotone. -/
theorem isMonotone_reverseAffine : (reverseAffine G slope shift).IsMonotone :=
  fun _ _ _ hle => by
    simp only [reverseAffine_edgeMap]
    gcongr

/-- The least fixed point of the min-max Bellman operator of the affine transport, with lower
data `0` at maximizing vertices and upper data `⊤` at minimizing vertices. -/
def affineMinMaxValue (isMax : V → Prop) : V → ℝ≥0∞ :=
  OrderHom.lfp ((reverseAffine G slope shift).minMaxBellmanOrderHom
    (isMonotone_reverseAffine G slope shift) isMax 0 ⊤)

/-- The least fixed point of the operator of the pair of strategies of the affine transport that
choose the edges of two positional strategies. -/
def affinePairValue (isMax : V → Prop) (maxChoice minChoice : G.PositionalStrategy) :
    V → ℝ≥0∞ :=
  OrderHom.lfp ((reverseAffine G slope shift).strategyPairBellmanOrderHom
    (isMonotone_reverseAffine G slope shift) isMax 0 ⊤ (fun vertex => some (maxChoice vertex))
    (fun vertex => some (minChoice vertex)))

variable {G slope shift} {isMax : V → Prop}

/-- At each vertex, the operator of a pair of positional strategies applies the affine map of the
edge chosen there by the combined strategy to the value at the target of that edge. -/
theorem strategyPairBellman_reverseAffine (maxChoice minChoice : G.PositionalStrategy)
    (family : V → ℝ≥0∞) (vertex : V) :
    (reverseAffine G slope shift).strategyPairBellman isMax 0 ⊤
        (fun vertex => some (maxChoice vertex)) (fun vertex => some (minChoice vertex)) family
        vertex =
      slope (combine isMax maxChoice minChoice vertex).1 *
          family (next (combine isMax maxChoice minChoice) vertex) +
        shift (combine isMax maxChoice minChoice vertex).1 := by
  by_cases hvertex : isMax vertex
  · rw [strategyPairBellman_of_isMax _ _ hvertex]
    simp [combine, hvertex, next, minOptionValue]
  · rw [strategyPairBellman_of_not_isMax _ _ hvertex]
    simp [combine, hvertex, next, minOptionValue]

/-- **The value of a pair of positional strategies is the value of its play.** -/
theorem affinePairValue_eq_playValue (maxChoice minChoice : G.PositionalStrategy) :
    affinePairValue G slope shift isMax maxChoice minChoice =
      (combine isMax maxChoice minChoice).playValue slope shift := by
  refine le_antisymm (OrderHom.lfp_le _ fun vertex => ?_) fun vertex => playValue_le
    (fun vertex => ?_) vertex
  · exact ((strategyPairBellman_reverseAffine maxChoice minChoice _ vertex).trans
      (playValue_eq _ vertex).symm).le
  · rw [← strategyPairBellman_reverseAffine (shift := shift) maxChoice minChoice]
    exact (congrFun (OrderHom.map_lfp ((reverseAffine G slope shift).strategyPairBellmanOrderHom
      (isMonotone_reverseAffine G slope shift) isMax 0 ⊤ (fun vertex => some (maxChoice vertex))
      (fun vertex => some (minChoice vertex)))) vertex).le

/-- At a maximizing vertex every move contributes to the min-max operator. -/
theorem le_minMaxBellman_reverseAffine {vertex : V} (hvertex : isMax vertex)
    (edge : {edge : E // G.source edge = vertex}) (family : V → ℝ≥0∞) :
    slope edge.1 * family (G.target edge.1) + shift edge.1 ≤
      (reverseAffine G slope shift).minMaxBellman isMax 0 ⊤ family vertex := by
  obtain ⟨edge, rfl⟩ := edge
  rw [minMaxBellman_of_isMax hvertex]
  exact le_sup_of_le_right (edgeMap_le_incomingSup (T := reverseAffine G slope shift) family edge)

/-- At a minimizing vertex the min-max operator lies below every move. -/
theorem minMaxBellman_reverseAffine_le {vertex : V} (hvertex : ¬isMax vertex)
    (edge : {edge : E // G.source edge = vertex}) (family : V → ℝ≥0∞) :
    (reverseAffine G slope shift).minMaxBellman isMax 0 ⊤ family vertex ≤
      slope edge.1 * family (G.target edge.1) + shift edge.1 := by
  obtain ⟨edge, rfl⟩ := edge
  rw [minMaxBellman_of_not_isMax hvertex]
  exact inf_le_of_right_le (incomingInf_le_edgeMap (T := reverseAffine G slope shift) family edge)

/-- At a maximizing vertex the min-max operator lies below a bound on every move. -/
theorem minMaxBellman_reverseAffine_le_of_isMax {vertex : V} (hvertex : isMax vertex)
    {family : V → ℝ≥0∞} {bound : ℝ≥0∞}
    (hbound : ∀ edge : {edge : E // G.source edge = vertex},
      slope edge.1 * family (G.target edge.1) + shift edge.1 ≤ bound) :
    (reverseAffine G slope shift).minMaxBellman isMax 0 ⊤ family vertex ≤ bound := by
  rw [minMaxBellman_of_isMax hvertex]
  exact sup_le (by simp) (iSup_le fun edge => hbound ⟨edge.1, edge.2⟩)

/-- At a minimizing vertex with a move, some move attains the min-max operator. -/
theorem exists_minMaxBellman_reverseAffine_eq [Finite E] {vertex : V} (hvertex : ¬isMax vertex)
    (hmove : ∃ edge, G.source edge = vertex) (family : V → ℝ≥0∞) :
    ∃ edge : {edge : E // G.source edge = vertex},
      slope edge.1 * family (G.target edge.1) + shift edge.1 =
        (reverseAffine G slope shift).minMaxBellman isMax 0 ⊤ family vertex := by
  obtain ⟨edge, hedge⟩ := hmove
  have : Nonempty (IncomingAt (G := G.reverse) vertex) := ⟨⟨edge, hedge⟩⟩
  rw [minMaxBellman_of_not_isMax hvertex, Pi.top_apply, top_inf_eq]
  obtain ⟨edge, hedge⟩ := exists_eq_ciInf_of_finite (ι := IncomingAt (G := G.reverse) vertex)
    (f := fun edge => fiberCast (fun _ => ℝ≥0∞) edge.property
      ((reverseAffine G slope shift).edgeMap edge.1 (family (G.reverse.source edge.1))))
  exact ⟨⟨edge.1, edge.2⟩, hedge⟩

/-! ### Positional optimality -/

/-- **The minimizer's optimal positional strategy.**  If every vertex has a move, some positional
strategy of the minimizer holds the value of every pair below the least fixed point of the
min-max operator. -/
theorem exists_affinePairValue_le [Finite E] (hmove : ∀ vertex, ∃ edge, G.source edge = vertex) :
    ∃ minChoice : G.PositionalStrategy, ∀ maxChoice : G.PositionalStrategy,
      affinePairValue G slope shift isMax maxChoice minChoice ≤
        affineMinMaxValue G slope shift isMax := by
  classical
  have hfixed := OrderHom.map_lfp ((reverseAffine G slope shift).minMaxBellmanOrderHom
    (isMonotone_reverseAffine G slope shift) isMax 0 ⊤)
  set value := affineMinMaxValue G slope shift isMax
  have hchoice : ∀ vertex, ∃ edge : {edge : E // G.source edge = vertex},
      ¬isMax vertex → slope edge.1 * value (G.target edge.1) + shift edge.1 =
        (reverseAffine G slope shift).minMaxBellman isMax 0 ⊤ value vertex := by
    intro vertex
    by_cases hvertex : isMax vertex
    · obtain ⟨edge, hedge⟩ := hmove vertex
      exact ⟨⟨edge, hedge⟩, fun h => absurd hvertex h⟩
    · obtain ⟨edge, hedge⟩ := exists_minMaxBellman_reverseAffine_eq hvertex (hmove vertex) value
      exact ⟨edge, fun _ => hedge⟩
  choose minChoice hmin using hchoice
  refine ⟨minChoice, fun maxChoice => ?_⟩
  rw [affinePairValue_eq_playValue]
  refine fun vertex => playValue_le (fun vertex => ?_) vertex
  have hfix : (reverseAffine G slope shift).minMaxBellman isMax 0 ⊤ value vertex = value vertex :=
    congrFun hfixed vertex
  by_cases hvertex : isMax vertex
  · simp only [combine, hvertex, ↓reduceIte, next]
    exact (le_minMaxBellman_reverseAffine hvertex _ value).trans hfix.le
  · simp only [combine, hvertex, ↓reduceIte, next]
    exact ((hmin vertex hvertex).trans hfix).le

/-- **The maximizer's best positional response.**  With positive shifts, against every positional
strategy of the minimizer some positional strategy of the maximizer has pair value at least the
least fixed point of the min-max operator, at every vertex at once. -/
theorem exists_le_affinePairValue [Finite V] [Finite E] (hshift : ∀ edge, 0 < shift edge)
    (minChoice : G.PositionalStrategy) :
    ∃ maxChoice : G.PositionalStrategy, affineMinMaxValue G slope shift isMax ≤
      affinePairValue G slope shift isMax maxChoice minChoice := by
  classical
  obtain ⟨maxChoice, -, hmax⟩ := Set.Finite.exists_maximalFor
    (fun maxChoice : G.PositionalStrategy =>
      (combine isMax maxChoice minChoice).playValue slope shift)
    Set.univ Set.finite_univ ⟨minChoice, trivial⟩
  refine ⟨maxChoice, ?_⟩
  rw [affinePairValue_eq_playValue]
  refine OrderHom.lfp_le _ fun vertex => ?_
  change (reverseAffine G slope shift).minMaxBellman isMax 0 ⊤ _ vertex ≤ _
  by_cases hvertex : isMax vertex
  · refine minMaxBellman_reverseAffine_le_of_isMax hvertex fun edge => ?_
    by_contra hlt
    rw [not_le] at hlt
    have hagree : ∀ other, other ≠ vertex →
        combine isMax (Function.update maxChoice vertex edge) minChoice other =
          combine isMax maxChoice minChoice other := fun other hother => by
      simp [combine, Function.update_of_ne hother]
    have hnew : combine isMax (Function.update maxChoice vertex edge) minChoice vertex = edge := by
      simp [combine, hvertex]
    obtain ⟨hle, hlt'⟩ := playValue_le_and_lt_of_lt hshift hagree
      (by rw [next, hnew]; exact hlt)
    exact absurd (hmax trivial hle vertex) (not_le.2 hlt')
  · refine (minMaxBellman_reverseAffine_le hvertex (minChoice vertex) _).trans_eq ?_
    rw [playValue_eq (combine isMax maxChoice minChoice) vertex]
    simp [combine, hvertex, next]

/-- **Positional min-max form of the least fixed point.**  For a min-max network of affine
maps `y ↦ slope e * y + shift e` with positive shifts on a finite game graph in which every vertex
has a move, the least fixed point at a vertex is the minimum over positional strategies of the
minimizer of the maximum over positional strategies of the maximizer of the pair value. -/
theorem affineMinMaxValue_eq_iInf_iSup [Finite V] [Finite E] (hshift : ∀ edge, 0 < shift edge)
    (hmove : ∀ vertex, ∃ edge, G.source edge = vertex) (vertex : V) :
    affineMinMaxValue G slope shift isMax vertex =
      ⨅ minChoice : G.PositionalStrategy, ⨆ maxChoice : G.PositionalStrategy,
        affinePairValue G slope shift isMax maxChoice minChoice vertex := by
  refine le_antisymm (le_iInf fun minChoice => ?_) ?_
  · obtain ⟨maxChoice, hmax⟩ := exists_le_affinePairValue (isMax := isMax) hshift minChoice
    exact le_iSup_of_le maxChoice (hmax vertex)
  · obtain ⟨minChoice, hmin⟩ := exists_affinePairValue_le (slope := slope) (shift := shift)
      (isMax := isMax) hmove
    exact iInf_le_of_le minChoice (iSup_le fun maxChoice => hmin maxChoice vertex)

/-- **Finiteness of a pair value.**  With positive slopes and shifts, the value of a pair of
positional strategies is finite at a vertex exactly when the slope product of the simple cycle
reached by the play of the pair is below `1`. -/
theorem affinePairValue_lt_top_iff [Fintype V] (hslope : ∀ edge, 0 < slope edge)
    (hshift : ∀ edge, 0 < shift edge) (maxChoice minChoice : G.PositionalStrategy) (vertex : V) :
    affinePairValue G slope shift isMax maxChoice minChoice vertex < ⊤ ↔
      (combine isMax maxChoice minChoice).cycleSlope slope vertex < 1 := by
  rw [affinePairValue_eq_playValue]
  exact playValue_lt_top_iff hslope hshift _ vertex

/-- **Finiteness of the least fixed point decides the sign of the positional value.**  On a
finite game graph in which every vertex has a move, let a positive affine min-max network have
slopes that classify the simple cycles reached by plays: the slope product of each such cycle is
below `1` exactly when its weight is negative.  Then the least fixed point of the min-max operator
is finite at a vertex exactly when the positional value there is negative.

The positional value is the minimum over positional strategies of the minimizer of the maximum
over positional strategies of the maximizer of the mean weight of the simple cycle reached.  No
claim is made about the value of the game over strategies with memory: identifying it with the
positional value is positional determinacy, which is not used. -/
theorem affineMinMaxValue_lt_top_iff [Fintype V] [Finite E] (hslope : ∀ edge, 0 < slope edge)
    (hshift : ∀ edge, 0 < shift edge) (hmove : ∀ vertex, ∃ edge, G.source edge = vertex)
    {weight : E → ℝ} (hcycle : ∀ (choice : G.PositionalStrategy) (vertex : V),
      choice.cycleSlope slope vertex < 1 ↔ choice.cycleWeight weight vertex < 0) (vertex : V) :
    affineMinMaxValue G slope shift isMax vertex < ⊤ ↔
      G.positionalValue weight isMax vertex < 0 := by
  have key : ∀ maxChoice minChoice : G.PositionalStrategy,
      affinePairValue G slope shift isMax maxChoice minChoice vertex < ⊤ ↔
        (combine isMax maxChoice minChoice).cycleMean weight vertex < 0 := by
    intro maxChoice minChoice
    rw [affinePairValue_lt_top_iff hslope hshift, hcycle, cycleMean,
      div_lt_iff₀ (by exact_mod_cast cycleLength_pos _ _), zero_mul]
  have : Nonempty G.PositionalStrategy :=
    ⟨fun vertex => ⟨(hmove vertex).choose, (hmove vertex).choose_spec⟩⟩
  constructor
  · intro hfinite
    obtain ⟨minChoice, hmin⟩ := exists_affinePairValue_le (slope := slope) (shift := shift)
      (isMax := isMax) hmove
    have hneg : ∀ maxChoice, (combine isMax maxChoice minChoice).cycleMean weight vertex < 0 :=
      fun maxChoice => (key maxChoice minChoice).1 ((hmin maxChoice vertex).trans_lt hfinite)
    obtain ⟨maxChoice, hmax⟩ := exists_eq_ciSup_of_finite
      (f := fun maxChoice => (combine isMax maxChoice minChoice).cycleMean weight vertex)
    exact (ciInf_le (Set.finite_range _).bddBelow minChoice).trans_lt (hmax ▸ hneg maxChoice)
  · intro hneg
    obtain ⟨minChoice, hmin⟩ := exists_eq_ciInf_of_finite (f := fun minChoice =>
      ⨆ maxChoice : G.PositionalStrategy,
        (combine isMax maxChoice minChoice).cycleMean weight vertex)
    obtain ⟨maxChoice, hmax⟩ := exists_le_affinePairValue (slope := slope) (isMax := isMax) hshift
      minChoice
    refine (hmax vertex).trans_lt ((key maxChoice minChoice).2 ?_)
    exact ((le_ciSup (Set.finite_range _).bddAbove maxChoice).trans_eq hmin).trans_lt hneg

end Transport

/-! ### Sign encodings -/

/-- Slopes are a *sign encoding* of weights up to length `n` when, for every sequence of between
`1` and `n` edges, the product of the slopes is below `1` exactly when the sum of the weights is
negative. -/
def IsSignEncoding (n : ℕ) (slope : E → ℝ≥0) (weight : E → ℝ) : Prop :=
  ∀ length, 0 < length → length ≤ n → ∀ edges : ℕ → E,
    ∏ k ∈ range length, (slope (edges k) : ℝ) < 1 ↔ ∑ k ∈ range length, weight (edges k) < 0

/-- A sign encoding up to the number of vertices classifies the simple cycles reached by plays:
their slope product is below `1` exactly when their weight is negative. -/
theorem IsSignEncoding.cycleSlope_lt_one_iff [Fintype V] {G : EdgeGraph V E}
    {slope : E → ℝ≥0} {weight : E → ℝ} (hencode : IsSignEncoding (Fintype.card V) slope weight)
    (choice : G.PositionalStrategy) (vertex : V) :
    choice.cycleSlope slope vertex < 1 ↔ choice.cycleWeight weight vertex < 0 := by
  rw [choice.cycleSlope_lt_one_iff, hencode _ (choice.cycleLength_pos vertex)
    (choice.cycleLength_le_card vertex)]
  rfl

/-- Integer powers `λ ^ w` of a base `λ > 1` are a sign encoding of the weights `w` at every
length. -/
theorem isSignEncoding_zpow {base : ℝ} (hbase : 1 < base) (weight : E → ℤ) (n : ℕ) :
    IsSignEncoding n (fun edge => Real.toNNReal (base ^ weight edge))
      fun edge => (weight edge : ℝ) := by
  intro length _ _ edges
  have hpow : ∀ m, ∏ k ∈ range m, (Real.toNNReal (base ^ weight (edges k)) : ℝ) =
      base ^ ∑ k ∈ range m, weight (edges k) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [prod_range_succ, ih, sum_range_succ, zpow_add₀ (by positivity),
        Real.coe_toNNReal _ (by positivity)]
  rw [hpow, zpow_lt_one_iff_right₀ hbase]
  change _ ↔ ∑ k ∈ range length, (weight (edges k) : ℝ) < 0
  exact_mod_cast Iff.rfl

namespace Transport

variable {G : EdgeGraph V E} {shift : E → ℝ≥0} {isMax : V → Prop}

/-- **Independence of the base.**  With slopes `λ ^ w` for integer weights `w` and any base
`λ > 1`, the least fixed point of a positive affine min-max network is finite at a vertex exactly
when the positional value there is negative; so the set where it is finite does not depend on
`λ`. -/
theorem affineMinMaxValue_zpow_lt_top_iff [Fintype V] [Finite E]
    (hmove : ∀ vertex, ∃ edge, G.source edge = vertex) {base : ℝ} (hbase : 1 < base)
    (weight : E → ℤ) (hshift : ∀ edge, 0 < shift edge) (vertex : V) :
    affineMinMaxValue G (fun edge => Real.toNNReal (base ^ weight edge)) shift isMax vertex < ⊤ ↔
      G.positionalValue (fun edge => (weight edge : ℝ)) isMax vertex < 0 :=
  affineMinMaxValue_lt_top_iff (fun _ => Real.toNNReal_pos.2 (by positivity)) hshift hmove
    ((isSignEncoding_zpow hbase weight _).cycleSlope_lt_one_iff) vertex

end Transport

/-! ### The tied encoding of integer weights -/

/-- The tied weights `(n + 1) * w + 1` of an integer weighting, for games with at most `n`
vertices. -/
def tiedWeight (n : ℕ) (weight : E → ℤ) (edge : E) : ℤ :=
  (n + 1) * weight edge + 1

/-- The largest absolute value of a tied weight. -/
def tiedWeightBound [Fintype E] (n : ℕ) (weight : E → ℤ) : ℕ :=
  univ.sup fun edge => (tiedWeight n weight edge).natAbs

/-- The scale `1 / (2 n W'²)` of the encoding, where `W'` is the largest absolute tied weight. -/
def encodingScale [Fintype E] (n : ℕ) (weight : E → ℤ) : ℝ :=
  1 / (2 * n * (tiedWeightBound n weight : ℝ) ^ 2)

/-- The slopes `1 + ε w'` of the encoding, with `w'` the tied weights and `ε` the scale. -/
def encodingSlope [Fintype E] (n : ℕ) (weight : E → ℤ) (edge : E) : ℝ≥0 :=
  Real.toNNReal (1 + encodingScale n weight * tiedWeight n weight edge)

section Encoding

variable [Fintype E] {n : ℕ} {weight : E → ℤ}

/-- Every tied weight is bounded in absolute value by the largest one. -/
theorem abs_tiedWeight_le (edge : E) :
    |(tiedWeight n weight edge : ℝ)| ≤ tiedWeightBound n weight := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs]
  exact_mod_cast le_sup (f := fun edge => (tiedWeight n weight edge).natAbs) (mem_univ edge)

omit [Fintype E] in
/-- For games with at least one vertex, tied weights do not vanish. -/
theorem one_le_natAbs_tiedWeight (hn : 0 < n) (edge : E) :
    1 ≤ (tiedWeight n weight edge).natAbs := by
  rw [Nat.one_le_iff_ne_zero, Ne, Int.natAbs_eq_zero, tiedWeight]
  rcases le_or_gt 0 (weight edge) with h | h
  · nlinarith
  · have : (n : ℤ) ≥ 1 := by exact_mod_cast hn
    nlinarith

/-- The scaled tied weights lie in `[-1/2, 1/2]`. -/
theorem abs_encodingScale_mul_tiedWeight_le (edge : E) :
    |encodingScale n weight * tiedWeight n weight edge| ≤ 1 / 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [encodingScale]
  have hW : (1 : ℝ) ≤ tiedWeightBound n weight := by
    exact_mod_cast (one_le_natAbs_tiedWeight hn edge).trans
      (le_sup (f := fun edge => (tiedWeight n weight edge).natAbs) (mem_univ edge))
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [abs_mul, encodingScale, abs_of_pos (by positivity), one_div_mul_eq_div,
    div_le_iff₀ (by positivity)]
  have := abs_tiedWeight_le (n := n) (weight := weight) edge
  nlinarith

/-- The encoding slopes are `1 + ε w'`. -/
theorem coe_encodingSlope (edge : E) :
    (encodingSlope n weight edge : ℝ) = 1 + encodingScale n weight * tiedWeight n weight edge :=
  Real.coe_toNNReal _ (by linarith [(abs_le.1 (abs_encodingScale_mul_tiedWeight_le
    (n := n) (weight := weight) edge)).1])

/-- The encoding slopes are positive. -/
theorem encodingSlope_pos (edge : E) : 0 < encodingSlope n weight edge := by
  rw [← NNReal.coe_pos, coe_encodingSlope]
  linarith [(abs_le.1 (abs_encodingScale_mul_tiedWeight_le (n := n) (weight := weight) edge)).1]

end Encoding

/-- A quadratic lower bound for the logarithm: `x - 2 x² ≤ log (1 + x)` for `|x| ≤ 1/2`. -/
theorem sub_two_mul_sq_le_log_one_add {x : ℝ} (hx : |x| ≤ 1 / 2) :
    x - 2 * x ^ 2 ≤ Real.log (1 + x) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg]; linarith) 1
  simp only [range_one, sum_singleton, zero_add, pow_one, Nat.cast_zero, div_one, abs_neg,
    sub_neg_eq_add] at h
  have h1 : |x| ^ 2 / (1 - |x|) ≤ 2 * x ^ 2 := by
    rw [div_le_iff₀ (by linarith), sq_abs]
    nlinarith [sq_nonneg x, abs_nonneg x]
  have h2 := (abs_le.1 (h.trans h1)).1
  linarith

/-- **The core inequality of the tied encoding.**  For sequences of at most `n` edges with
integer weights, the slopes `1 + w' / (2 n W'²)` of the tied weights `w' = (n + 1) w + 1` have
product below `1` exactly when the weight is negative.  A nonnegative weight gives tied weight at
least `1` and product at least `1`; a negative weight, at most `-1`, gives tied weight at most
`-1` and product below `1`. -/
theorem isSignEncoding_encodingSlope [Fintype E] (n : ℕ) (weight : E → ℤ) :
    IsSignEncoding n (encodingSlope n weight) fun edge => (weight edge : ℝ) := by
  intro length hlength hle edges
  have hn : 0 < n := hlength.trans_le hle
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hW : (1 : ℝ) ≤ tiedWeightBound n weight := by
    exact_mod_cast (one_le_natAbs_tiedWeight (weight := weight) hn (edges 0)).trans
      (le_sup (f := fun edge => (tiedWeight n weight edge).natAbs) (mem_univ (edges 0)))
  set W : ℝ := (tiedWeightBound n weight : ℝ) with hWdef
  set ε := encodingScale n weight with hε
  have hεpos : 0 < ε := by rw [hε, encodingScale]; positivity
  have hW0 : (tiedWeightBound n weight : ℝ) ≠ 0 := by rw [← hWdef]; linarith
  have hεW : ε * (2 * n * W ^ 2) = 1 := by
    rw [hε, encodingScale, hWdef]
    field_simp
  set x : ℕ → ℝ := fun k => ε * tiedWeight n weight (edges k) with hx
  have hxabs : ∀ k, |x k| ≤ 1 / 2 := fun k => abs_encodingScale_mul_tiedWeight_le _
  have hpos : ∀ k, 0 < 1 + x k := fun k => by linarith [(abs_le.1 (hxabs k)).1]
  have hsum : ∑ k ∈ range length, (tiedWeight n weight (edges k) : ℝ) =
      (n + 1) * ∑ k ∈ range length, (weight (edges k) : ℝ) + length := by
    simp [tiedWeight, sum_add_distrib, mul_sum]
  have hxsum : ∑ k ∈ range length, x k =
      ε * ((n + 1) * ∑ k ∈ range length, (weight (edges k) : ℝ) + length) := by
    rw [← hsum, mul_sum]
  simp_rw [coe_encodingSlope]
  change ∏ k ∈ range length, (1 + x k) < 1 ↔ _
  have hlength' : (1 : ℝ) ≤ length := by exact_mod_cast hlength
  have hle' : (length : ℝ) ≤ n := by exact_mod_cast hle
  constructor
  · intro hprod
    by_contra hnonneg
    push Not at hnonneg
    have hsq : ∑ k ∈ range length, x k ^ 2 ≤ length * (ε * W) ^ 2 := by
      have : ∀ k ∈ range length, x k ^ 2 ≤ (ε * W) ^ 2 := fun k _ => by
        have habs : |x k| ≤ ε * W := by
          rw [hx]
          simp only
          rw [abs_mul, abs_of_pos hεpos]
          exact mul_le_mul_of_nonneg_left (abs_tiedWeight_le _) hεpos.le
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      simpa using sum_le_sum this
    have hlog : 0 ≤ ∑ k ∈ range length, Real.log (1 + x k) := by
      have hbound : 0 ≤ ∑ k ∈ range length, (x k - 2 * x k ^ 2) := by
        rw [sum_sub_distrib, hxsum, ← mul_sum]
        have h1 : ε * ((n + 1) * ∑ k ∈ range length, (weight (edges k) : ℝ) + length) ≥ ε := by
          have : (1 : ℝ) ≤ (n + 1) * ∑ k ∈ range length, (weight (edges k) : ℝ) + length := by
            nlinarith
          nlinarith
        have h2 : 2 * (length * (ε * W) ^ 2) ≤ ε := by
          have : 2 * (length * (ε * W) ^ 2) ≤ 2 * (n * (ε * W) ^ 2) := by gcongr
          nlinarith
        linarith
      exact hbound.trans (sum_le_sum fun k _ => sub_two_mul_sq_le_log_one_add (hxabs k))
    rw [← Real.log_prod (fun k _ => (hpos k).ne')] at hlog
    have := (Real.log_nonneg_iff (prod_pos fun k _ => hpos k)).1 hlog
    linarith
  · intro hneg
    have hint : ∑ k ∈ range length, weight (edges k) ≤ -1 := by
      have : ((∑ k ∈ range length, weight (edges k) : ℤ) : ℝ) < 0 := by
        push_cast
        exact hneg
      have : ∑ k ∈ range length, weight (edges k) < 0 := by exact_mod_cast this
      omega
    have hint' : ∑ k ∈ range length, (weight (edges k) : ℝ) ≤ -1 := by exact_mod_cast hint
    calc ∏ k ∈ range length, (1 + x k) ≤ ∏ k ∈ range length, Real.exp (x k) :=
          prod_le_prod₀ (fun k _ => (hpos k).le) fun k _ => by
            linarith [Real.add_one_le_exp (x k)]
      _ = Real.exp (∑ k ∈ range length, x k) := (Real.exp_sum _ _).symm
      _ < 1 := by
        rw [Real.exp_lt_one_iff, hxsum]
        have : (n + 1) * ∑ k ∈ range length, (weight (edges k) : ℝ) + length ≤ -1 := by
          nlinarith
        nlinarith

namespace Transport

variable {G : EdgeGraph V E} {shift : E → ℝ≥0} {isMax : V → Prop}

/-- **The tied encoding of mean-payoff games.**  Let a finite game graph in which
every vertex has a move carry integer weights, and give each move the slope `1 + ε w'` with tied
weight `w' = (n + 1) w + 1`, `n` the number of vertices, `ε = 1 / (2 n W'²)` and `W'` the largest
absolute tied weight, and any positive shift.  Then the least fixed point of the min-max operator
is finite at a vertex exactly when the positional value of the game there is negative. -/
theorem affineMinMaxValue_encodingSlope_lt_top_iff [Fintype V] [Fintype E]
    (hmove : ∀ vertex, ∃ edge, G.source edge = vertex) (weight : E → ℤ)
    (hshift : ∀ edge, 0 < shift edge) (vertex : V) :
    affineMinMaxValue G (encodingSlope (Fintype.card V) weight) shift isMax vertex < ⊤ ↔
      G.positionalValue (fun edge => (weight edge : ℝ)) isMax vertex < 0 :=
  affineMinMaxValue_lt_top_iff encodingSlope_pos hshift hmove
    (isSignEncoding_encodingSlope _ _).cycleSlope_lt_one_iff vertex

end Transport

/-- **Bit size of the encoding.**  For a game with `n ≥ 1` vertices and integer weights of absolute
value at most `W`, every slope of the encoding is a fraction `num / den` of positive integers at
most `4 n ((n + 1) W + 1)²`, so it has `O (log n + log W)` bits. -/
theorem exists_encodingSlope_eq_div [Fintype E] {n : ℕ} (hn : 0 < n) {weight : E → ℤ} {W : ℕ}
    (hW : ∀ edge, (weight edge).natAbs ≤ W) (edge : E) :
    ∃ (num : ℤ) (den : ℕ), (encodingSlope n weight edge : ℝ) = num / den ∧ 0 < num ∧ 0 < den ∧
      num ≤ 4 * n * ((n + 1) * W + 1) ^ 2 ∧ den ≤ 4 * n * ((n + 1) * W + 1) ^ 2 := by
  set B := tiedWeightBound n weight with hBdef
  have hB1 : 1 ≤ B := (one_le_natAbs_tiedWeight (weight := weight) hn edge).trans
    (le_sup (f := fun edge => (tiedWeight n weight edge).natAbs) (mem_univ edge))
  have hBW : B ≤ (n + 1) * W + 1 := by
    refine Finset.sup_le fun edge _ => ?_
    have h1 := Int.natAbs_add_le ((n + 1 : ℤ) * weight edge) 1
    have h2 : ((n + 1 : ℤ) * weight edge).natAbs = (n + 1) * (weight edge).natAbs := by
      rw [Int.natAbs_mul]
      norm_cast
    rw [tiedWeight]
    rw [h2] at h1
    have := Nat.mul_le_mul_left (n + 1) (hW edge)
    simp only [Int.natAbs_one] at h1
    omega
  have hw : |tiedWeight n weight edge| ≤ B := by
    have := abs_tiedWeight_le (n := n) (weight := weight) edge
    exact_mod_cast this
  refine ⟨2 * n * B ^ 2 + tiedWeight n weight edge, 2 * n * B ^ 2, ?_, ?_, by positivity, ?_, ?_⟩
  · rw [coe_encodingSlope, encodingScale, ← hBdef]
    have : (2 * n * (B : ℝ) ^ 2) ≠ 0 := by positivity
    push_cast
    field_simp
  · have hBsq : (B : ℤ) ≤ 2 * n * B ^ 2 - 1 := by
      have : (1 : ℤ) ≤ n := by exact_mod_cast hn
      have : (1 : ℤ) ≤ B := by exact_mod_cast hB1
      nlinarith
    linarith [(abs_le.1 hw).1]
  · have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
    have hB' : (1 : ℤ) ≤ B := by exact_mod_cast hB1
    have hBW' : (B : ℤ) ≤ (n + 1) * W + 1 := by exact_mod_cast hBW
    have hsq : (B : ℤ) ^ 2 ≤ ((n + 1) * W + 1) ^ 2 := pow_le_pow_left₀ (by positivity) hBW' 2
    nlinarith [(abs_le.1 hw).2]
  · have hsq : B ^ 2 ≤ ((n + 1) * W + 1) ^ 2 := Nat.pow_le_pow_left hBW 2
    nlinarith

namespace Transport

open EdgeGraph EdgeGraph.PositionalStrategy

/-- **The encoding without the tie shift fails.**  On the two-vertex game with moves `0 → 1` of
weight `1` and `1 → 0` of weight `-1`, the slopes `1 + ε w` with `0 < ε < 1` give a least fixed
point finite at every vertex, for every assignment of players and all positive shifts, since the
slope product `1 - ε²` of the simple cycle is below `1`; yet the positional value is `0`, not
negative. -/
theorem affineMinMaxValue_untied_lt_top_and_positionalValue_eq_zero {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε < 1) (isMax : Fin 2 → Prop) {shift : Fin 2 → ℝ≥0} (hshift : ∀ edge, 0 < shift edge)
    (vertex : Fin 2) :
    affineMinMaxValue (⟨id, (· + 1)⟩ : EdgeGraph (Fin 2) (Fin 2))
        (fun edge => Real.toNNReal (1 + ε * (![1, -1] edge : ℤ))) shift isMax vertex < ⊤ ∧
      EdgeGraph.positionalValue (⟨id, (· + 1)⟩ : EdgeGraph (Fin 2) (Fin 2))
        (fun edge => ((![1, -1] edge : ℤ) : ℝ)) isMax vertex = 0 := by
  set G : EdgeGraph (Fin 2) (Fin 2) := ⟨id, (· + 1)⟩ with hG
  set slope : Fin 2 → ℝ≥0 := fun edge => Real.toNNReal (1 + ε * (![1, -1] edge : ℤ))
  have hedge : ∀ (choice : G.PositionalStrategy) (v : Fin 2), (choice v).1 = v :=
    fun choice v => (choice v).2
  have hnext : ∀ (choice : G.PositionalStrategy) (v : Fin 2), next choice v = v + 1 :=
    fun choice v => by rw [next, hedge]
  have htwo : ∀ v : Fin 2, v + 1 + 1 = v := by decide
  have hperiod : ∀ (choice : G.PositionalStrategy) (v : Fin 2),
      IsPeriodicPt (next choice) 2 v := fun choice v => by
    change next choice (next choice v) = v
    rw [hnext, hnext, htwo]
  have hplayEdge : ∀ (choice : G.PositionalStrategy) (v : Fin 2) (k : ℕ),
      playEdge choice v (k + 1) = playEdge choice v k + 1 := fun choice v k => by
    rw [playEdge, playEdge, playVertex_succ, hedge, hedge, hnext]
  have hedge0 : ∀ (choice : G.PositionalStrategy) (v : Fin 2), playEdge choice v 0 = v :=
    fun choice v => hedge choice v
  refine ⟨?_, ?_⟩
  · have hnonempty : G.PositionalStrategy := fun v => ⟨v, rfl⟩
    obtain ⟨maxChoice, hmax⟩ := exists_le_affinePairValue (slope := slope) (isMax := isMax)
      hshift hnonempty
    refine (hmax vertex).trans_lt ?_
    rw [affinePairValue_eq_playValue, playValue_of_isPeriodicPt two_pos (hperiod _ vertex)]
    refine ENNReal.mul_lt_top (playSum_ne_top _).lt_top (ENNReal.inv_lt_top.2 ?_)
    refine tsub_pos_of_lt ?_
    have hprod : ∀ v : Fin 2, (slope v : ℝ) * slope (v + 1) = 1 - ε ^ 2 := by
      have h0 : (slope 0 : ℝ) = 1 + ε := by
        simp only [slope]
        rw [Real.coe_toNNReal _ (by norm_num; linarith)]
        norm_num
      have h1 : (slope 1 : ℝ) = 1 - ε := by
        simp only [slope]
        rw [Real.coe_toNNReal _ (by norm_num; linarith)]
        norm_num
        ring
      intro v
      fin_cases v
      · simp only [Fin.zero_eta, Fin.isValue, zero_add, h0, h1]
        ring
      · simp only [Fin.mk_one, Fin.isValue, show (1 : Fin 2) + 1 = 0 from rfl, h0, h1]
        ring
    rw [playSlope, show range 2 = range (1 + 1) from rfl, prod_range_succ, prod_range_one,
      hplayEdge, hedge0, ← ENNReal.coe_mul,
      ENNReal.coe_lt_one_iff, ← NNReal.coe_lt_one, NNReal.coe_mul, hprod]
    nlinarith
  · have hmean : ∀ choice : G.PositionalStrategy,
        choice.cycleMean (fun edge => ((![1, -1] edge : ℤ) : ℝ)) vertex = 0 := by
      intro choice
      have hbase : choice.cycleBase vertex = vertex := by
        change (next choice)^[Fintype.card (Fin 2)] vertex = vertex
        rw [Fintype.card_fin]
        exact hperiod choice vertex
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hlength : choice.cycleLength vertex = 2 := by
        rw [cycleLength, hbase]
        refine minimalPeriod_eq_prime (hperiod choice vertex) fun hfix => ?_
        have : vertex + 1 = vertex := (hnext choice vertex).symm.trans hfix
        revert this
        fin_cases vertex <;> decide
      rw [cycleMean, cycleWeight, hlength, hbase, sum_range_succ, sum_range_one, hplayEdge,
        hedge0]
      fin_cases vertex <;> norm_num
    have : Nonempty G.PositionalStrategy := ⟨fun v => ⟨v, rfl⟩⟩
    simp only [positionalValue, hmean, ciSup_const, ciInf_const]

end Transport

/-! ### The converse encoding of rational slopes -/

/-- The scale `K = (n² + 1) 2^(β n + 2)` of the converse encoding, for `n` vertices and slopes
whose denominators are at most `2^β`. -/
def logWeightScale (n β : ℕ) : ℝ :=
  (n ^ 2 + 1) * 2 ^ (β * n + 2)

/-- The integer weights `round (K log g) + n` of the converse encoding of slopes `g`. -/
def logWeight (n β : ℕ) (slope : E → ℝ≥0) (edge : E) : ℤ :=
  round (logWeightScale n β * Real.log (slope edge)) + n

/-- **The core inequality of the converse encoding.**  Let the slopes be fractions of positive
integers with denominators at most `2^β`.  For sequences of between `1` and `n` edges, the weights
`round (K log g) + n` with `K = (n² + 1) 2^(β n + 2)` have negative sum exactly when the slope
product is below `1`: a product at least `1` gives weight at least `n - 1/2` per edge, while a
product below `1` is at most `1 - 2^(-β n)`, and its logarithm times `K` outweighs the rounding
and the shift by `n`. -/
theorem isSignEncoding_logWeight {n β : ℕ} {slope : E → ℝ≥0} {num den : E → ℕ}
    (hnum : ∀ edge, 0 < num edge) (hden : ∀ edge, 0 < den edge)
    (hden' : ∀ edge, den edge ≤ 2 ^ β) (hslope : ∀ edge, (slope edge : ℝ) = num edge / den edge) :
    IsSignEncoding n slope fun edge => (logWeight n β slope edge : ℝ) := by
  intro length hlength hle edges
  have hpos : ∀ edge, 0 < (slope edge : ℝ) := fun edge => by
    rw [hslope]
    exact div_pos (by exact_mod_cast hnum edge) (by exact_mod_cast hden edge)
  set K := logWeightScale n β with hK
  have hKpos : 0 < K := by rw [hK, logWeightScale]; positivity
  set L := ∑ k ∈ range length, Real.log (slope (edges k)) with hL
  have hLprod : L = Real.log (∏ k ∈ range length, (slope (edges k) : ℝ)) := by
    rw [hL, Real.log_prod fun k _ => (hpos _).ne']
  have hround : ∀ k, |K * Real.log (slope (edges k)) -
      round (K * Real.log (slope (edges k)))| ≤ 1 / 2 := fun k => abs_sub_round _
  have hsum : ∑ k ∈ range length, (logWeight n β slope (edges k) : ℝ) =
      ∑ k ∈ range length, (round (K * Real.log (slope (edges k))) : ℝ) + length * n := by
    simp [logWeight, sum_add_distrib, hK]
  have hlow : K * L - length / 2 ≤
      ∑ k ∈ range length, (round (K * Real.log (slope (edges k))) : ℝ) := by
    have : ∀ k ∈ range length, K * Real.log (slope (edges k)) - 1 / 2 ≤
        (round (K * Real.log (slope (edges k))) : ℝ) := fun k _ => by
      linarith [(abs_le.1 (hround k)).2]
    have h := sum_le_sum this
    rw [sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at h
    linarith
  have hhigh : ∑ k ∈ range length, (round (K * Real.log (slope (edges k))) : ℝ) ≤
      K * L + length / 2 := by
    have : ∀ k ∈ range length, (round (K * Real.log (slope (edges k))) : ℝ) ≤
        K * Real.log (slope (edges k)) + 1 / 2 := fun k _ => by
      linarith [(abs_le.1 (hround k)).1]
    have h := sum_le_sum this
    rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at h
    linarith
  have hlength' : (1 : ℝ) ≤ length := by exact_mod_cast hlength
  have hle' : (length : ℝ) ≤ n := by exact_mod_cast hle
  rw [hsum]
  constructor
  · intro hprod
    -- the product is a fraction `P / Q` with `P < Q ≤ 2^(β n)`
    have hfrac : ∏ k ∈ range length, (slope (edges k) : ℝ) =
        (∏ k ∈ range length, num (edges k) : ℕ) / (∏ k ∈ range length, den (edges k) : ℕ) := by
      push_cast
      rw [← prod_div_distrib]
      exact prod_congr rfl fun k _ => hslope _
    set P := ∏ k ∈ range length, num (edges k) with hP
    set Q := ∏ k ∈ range length, den (edges k) with hQ
    have hQpos : 0 < Q := prod_pos fun k _ => hden _
    have hQle : Q ≤ 2 ^ (β * n) := by
      calc Q ≤ (2 ^ β) ^ length := by
            simpa using prod_le_pow_card (range length) (fun k => den (edges k)) (2 ^ β)
              fun k _ => hden' _
        _ ≤ (2 ^ β) ^ n := Nat.pow_le_pow_right (by positivity) hle
        _ = 2 ^ (β * n) := (pow_mul _ _ _).symm
    have hPQ : P < Q := by
      rw [hfrac, div_lt_one (by exact_mod_cast hQpos)] at hprod
      exact_mod_cast hprod
    have hLle : L ≤ -1 / (2 : ℝ) ^ (β * n) := by
      rw [hLprod, hfrac]
      have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQpos
      refine (Real.log_le_sub_one_of_pos (div_pos (by exact_mod_cast prod_pos fun k _ => hnum _)
        hQ')).trans ?_
      have hPQ' : (P : ℝ) + 1 ≤ Q := by exact_mod_cast hPQ
      have hQle' : (Q : ℝ) ≤ 2 ^ (β * n) := by exact_mod_cast hQle
      rw [div_sub_one hQ'.ne', div_le_div_iff₀ hQ' (by positivity)]
      nlinarith
    have hKL : K * L ≤ -(4 * (n ^ 2 + 1)) := by
      have h2 : (0 : ℝ) < 2 ^ (β * n) := by positivity
      calc K * L ≤ K * (-1 / 2 ^ (β * n)) := mul_le_mul_of_nonneg_left hLle hKpos.le
        _ = -(4 * (n ^ 2 + 1)) := by
          rw [hK, logWeightScale, pow_add]
          field_simp
          ring
    nlinarith
  · intro hneg
    by_contra hprod
    push Not at hprod
    have hL0 : 0 ≤ L := by
      rw [hLprod]
      exact Real.log_nonneg hprod
    nlinarith

namespace Transport

variable {G : EdgeGraph V E} {slope shift : E → ℝ≥0} {isMax : V → Prop}

/-- **The converse encoding.**  Let a positive affine min-max network on a finite game
graph, in which every vertex has a move, have slopes that are fractions of positive integers with
denominators at most `2^β`.  Give each move the integer weight `round (K log g) + n`, with `n` the
number of vertices and `K = (n² + 1) 2^(β n + 2)`.  Then the least fixed point of the min-max
operator is finite at a vertex exactly when the positional value of the weighted game there is
negative.  With the tied encoding, this makes finiteness of the least fixed point of positive
rational affine min-max networks and the sign of the positional mean-payoff value
interreducible. -/
theorem affineMinMaxValue_lt_top_iff_logWeight [Fintype V] [Finite E]
    (hmove : ∀ vertex, ∃ edge, G.source edge = vertex) (hshift : ∀ edge, 0 < shift edge)
    {β : ℕ} {num den : E → ℕ} (hnum : ∀ edge, 0 < num edge) (hden : ∀ edge, 0 < den edge)
    (hden' : ∀ edge, den edge ≤ 2 ^ β) (hslope : ∀ edge, (slope edge : ℝ) = num edge / den edge)
    (vertex : V) :
    affineMinMaxValue G slope shift isMax vertex < ⊤ ↔
      G.positionalValue (fun edge => (logWeight (Fintype.card V) β slope edge : ℝ)) isMax
        vertex < 0 := by
  refine affineMinMaxValue_lt_top_iff (fun edge => ?_) hshift hmove
    (isSignEncoding_logWeight hnum hden hden' hslope).cycleSlope_lt_one_iff vertex
  rw [← NNReal.coe_pos, hslope]
  exact div_pos (by exact_mod_cast hnum edge) (by exact_mod_cast hden edge)

end Transport

end Maths
