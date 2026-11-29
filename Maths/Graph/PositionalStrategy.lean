/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Graph.EdgeGraph
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Positional strategies and their plays

A positional strategy on a directed multigraph (`Maths.EdgeGraph.PositionalStrategy`) chooses one
edge out of every vertex, the move made there when the graph is read as a game graph.  Following
the chosen edges from a vertex gives its play, and two strategies, one for each player, combine
along a partition of the vertices into one (`Maths.EdgeGraph.PositionalStrategy.combine`).

With nonnegative slopes and shifts on the edges, the value of a play
(`Maths.EdgeGraph.PositionalStrategy.playValue`) is the sum of the series
`∑ⱼ (∏_{i < j} slope eᵢ) * shift eⱼ` along its edges `e₀, e₁, …`.  The family of play values is
the least pre-fixed point of the affine operator of the strategy, and at a periodic point of the
successor map it is the partial sum over one period divided by one minus the slope product of the
period.  Switching the move at one vertex to a strictly better one raises every play value, and
the one at the switched vertex strictly, provided the shifts are positive.

On a finite vertex set the play from a vertex reaches a simple cycle within as many moves as there
are vertices.  Its slope product decides finiteness of the play value, and the mean weight of the
simple cycle reached by the play of a pair of strategies defines the positional value of a
weighted game (`Maths.EdgeGraph.positionalValue`), a minimum over strategies of the minimizer of a
maximum over strategies of the maximizer.

## Main definitions

* `Maths.EdgeGraph.PositionalStrategy`: an edge out of every vertex.
* `Maths.EdgeGraph.PositionalStrategy.combine`: the strategy of the maximizer at maximizing
  vertices and of the minimizer elsewhere.
* `Maths.EdgeGraph.PositionalStrategy.playValue`: the value of the play of a positional strategy.
* `Maths.EdgeGraph.PositionalStrategy.cycleBase`, `Maths.EdgeGraph.PositionalStrategy.cycleLength`,
  `Maths.EdgeGraph.PositionalStrategy.cycleSlope`,
  `Maths.EdgeGraph.PositionalStrategy.cycleWeight`, and
  `Maths.EdgeGraph.PositionalStrategy.cycleMean`: the simple cycle reached by a play, its slope
  product, its weight and its mean weight.
* `Maths.EdgeGraph.positionalValue`: the positional value of a weighted game.

## Main results

* `Maths.EdgeGraph.PositionalStrategy.playValue_eq` and
  `Maths.EdgeGraph.PositionalStrategy.playValue_le`: the play value is the least pre-fixed point
  of the operator of the strategy.
* `Maths.EdgeGraph.PositionalStrategy.playValue_of_isPeriodicPt` and
  `Maths.EdgeGraph.PositionalStrategy.playValue_lt_top_iff`: the play value at a periodic point,
  and finiteness of play values.
* `Maths.EdgeGraph.PositionalStrategy.playValue_le_and_lt_of_lt`: strict improvement of play
  values by a single switch.

## Implementation notes

The simple cycle reached by a play is read off the successor map: its base is the vertex reached
after `Fintype.card V` moves, and its length is the minimal period of the base.  The positional
value is a real infimum of real suprema over the finite type of positional strategies; when some
vertex has no move there are no positional strategies and it is `0` by convention.

## Tags

positional strategy, play, game graph, simple cycle, cycle mean, strategy improvement
-/

@[expose] public section

noncomputable section

namespace Maths

universe uV uE

variable {V : Type uV} {E : Type uE}

open Finset Function
open scoped ENNReal NNReal

namespace EdgeGraph

variable (G : EdgeGraph V E)

/-- A positional strategy on a directed multigraph read as a game graph: an edge out of every
vertex, the move made there. -/
abbrev PositionalStrategy : Type (max uV uE) :=
  ∀ vertex : V, {edge : E // G.source edge = vertex}

variable {G}

namespace PositionalStrategy

/-- The successor map of a positional strategy: every vertex moves to the target of its edge. -/
def next (choice : G.PositionalStrategy) (vertex : V) : V :=
  G.target (choice vertex).1

/-- The vertex reached after `k` moves of the play of a positional strategy. -/
def playVertex (choice : G.PositionalStrategy) (vertex : V) (k : ℕ) : V :=
  (next choice)^[k] vertex

/-- The edge of the `k`-th move of the play of a positional strategy. -/
def playEdge (choice : G.PositionalStrategy) (vertex : V) (k : ℕ) : E :=
  (choice (playVertex choice vertex k)).1

open scoped Classical in
/-- The positional strategy following one strategy at maximizing vertices and another at the
other vertices. -/
def combine (isMax : V → Prop) (maxChoice minChoice : G.PositionalStrategy) :
    G.PositionalStrategy := fun vertex =>
  if isMax vertex then maxChoice vertex else minChoice vertex

/-! ### The play series -/

/-- The product of the slopes of the first `k` edges of the play. -/
def playSlope (slope : E → ℝ≥0) (choice : G.PositionalStrategy) (vertex : V) (k : ℕ) : ℝ≥0∞ :=
  ∏ j ∈ range k, (slope (playEdge choice vertex j) : ℝ≥0∞)

/-- The sum of the first `k` terms of the play series `∑ (∏_{i < j} slope eᵢ) * shift eⱼ`. -/
def playSum (slope shift : E → ℝ≥0) (choice : G.PositionalStrategy) (vertex : V) (k : ℕ) :
    ℝ≥0∞ :=
  ∑ j ∈ range k, playSlope slope choice vertex j * shift (playEdge choice vertex j)

/-- The value of the play of a positional strategy: the sum of the series
`∑ⱼ (∏_{i < j} slope eᵢ) * shift eⱼ` along its edges `e₀, e₁, …`. -/
def playValue (slope shift : E → ℝ≥0) (choice : G.PositionalStrategy) (vertex : V) : ℝ≥0∞ :=
  ⨆ k, playSum slope shift choice vertex k

variable {slope shift : E → ℝ≥0} {choice : G.PositionalStrategy} {vertex : V}

/-- Moves of the play compose. -/
theorem playVertex_add (a k : ℕ) :
    playVertex choice vertex (a + k) = playVertex choice (playVertex choice vertex a) k := by
  rw [playVertex, playVertex, playVertex, add_comm, iterate_add_apply]

/-- The play after one move is the play from the successor. -/
theorem playVertex_succ (k : ℕ) :
    playVertex choice vertex (k + 1) = next choice (playVertex choice vertex k) := by
  rw [playVertex, playVertex, iterate_succ_apply']

/-- Edges of the play compose. -/
theorem playEdge_add (a k : ℕ) :
    playEdge choice vertex (a + k) = playEdge choice (playVertex choice vertex a) k := by
  rw [playEdge, playEdge, playVertex_add]

/-- Slope products of the play compose. -/
theorem playSlope_add (a k : ℕ) :
    playSlope slope choice vertex (a + k) =
      playSlope slope choice vertex a * playSlope slope choice (playVertex choice vertex a) k := by
  simp only [playSlope, prod_range_add, playEdge_add]

/-- Partial sums of the play series compose. -/
theorem playSum_add (a k : ℕ) :
    playSum slope shift choice vertex (a + k) =
      playSum slope shift choice vertex a +
        playSlope slope choice vertex a *
          playSum slope shift choice (playVertex choice vertex a) k := by
  simp only [playSum, sum_range_add, playEdge_add, playSlope_add, mul_sum, mul_assoc]

/-- The first slope product of the play is the slope of its first edge. -/
theorem playSlope_one : playSlope slope choice vertex 1 = slope (choice vertex).1 := by
  simp [playSlope, playEdge, playVertex]

/-- The first partial sum of the play series is the shift of its first edge. -/
theorem playSum_one : playSum slope shift choice vertex 1 = shift (choice vertex).1 := by
  simp [playSum, playSlope, playEdge, playVertex]

/-- Partial sums of the play series increase. -/
theorem monotone_playSum : Monotone (playSum slope shift choice vertex) :=
  fun _ _ hle => sum_le_sum_of_subset (range_subset_range.2 hle)

/-- **The play value after a prefix.**  The value of a play is the partial sum over its first
`a` moves plus the slope product of those moves times the value of the play from the vertex
reached. -/
theorem playValue_add (a : ℕ) :
    playValue slope shift choice vertex =
      playSum slope shift choice vertex a +
        playSlope slope choice vertex a *
          playValue slope shift choice (playVertex choice vertex a) := by
  rw [playValue, playValue, ENNReal.mul_iSup, ENNReal.add_iSup]
  simp_rw [← playSum_add]
  exact le_antisymm (iSup_le fun k => le_iSup_of_le k (monotone_playSum (Nat.le_add_left k a)))
    (iSup_le fun k => le_iSup _ (a + k))

/-- **The play value is a fixed point of the operator of the strategy.** -/
theorem playValue_eq (choice : G.PositionalStrategy) (vertex : V) :
    playValue slope shift choice vertex =
      slope (choice vertex).1 * playValue slope shift choice (next choice vertex) +
        shift (choice vertex).1 := by
  rw [playValue_add 1, playSum_one, playSlope_one, add_comm]
  rfl

/-- Partial sums of the play series lie below every pre-fixed point of the operator of the
strategy. -/
theorem playSum_le {family : V → ℝ≥0∞}
    (hfamily : ∀ vertex, slope (choice vertex).1 * family (next choice vertex) +
      shift (choice vertex).1 ≤ family vertex) (k : ℕ) (vertex : V) :
    playSum slope shift choice vertex k ≤ family vertex := by
  induction k generalizing vertex with
  | zero => simp [playSum]
  | succ k ih =>
    rw [add_comm, playSum_add, playSum_one, playSlope_one, add_comm]
    refine le_trans ?_ (hfamily vertex)
    gcongr
    exact ih _

/-- **The play value is the least pre-fixed point of the operator of the strategy.** -/
theorem playValue_le {family : V → ℝ≥0∞}
    (hfamily : ∀ vertex, slope (choice vertex).1 * family (next choice vertex) +
      shift (choice vertex).1 ≤ family vertex) (vertex : V) :
    playValue slope shift choice vertex ≤ family vertex :=
  iSup_le fun k => playSum_le hfamily k vertex

/-- Partial sums over whole periods of a periodic play are geometric sums. -/
theorem playSum_mul_period {base : V} {period : ℕ}
    (hbase : IsPeriodicPt (next choice) period base) (m : ℕ) :
    playSum slope shift choice base (m * period) =
      playSum slope shift choice base period *
        ∑ i ∈ range m, playSlope slope choice base period ^ i := by
  induction m with
  | zero => simp [playSum]
  | succ m ih =>
    have hreturn : playVertex choice base period = base := hbase
    rw [Nat.succ_mul, add_comm, playSum_add, hreturn, ih, sum_range_succ', pow_zero]
    simp_rw [pow_succ']
    rw [← mul_sum]
    ring

/-- **The play value at a periodic point.**  At a periodic point of the successor map, the play
value is the partial sum over one period divided by one minus the slope product of the period. -/
theorem playValue_of_isPeriodicPt {base : V} {period : ℕ} (hperiod : 0 < period)
    (hbase : IsPeriodicPt (next choice) period base) :
    playValue slope shift choice base =
      playSum slope shift choice base period * (1 - playSlope slope choice base period)⁻¹ := by
  rw [← ENNReal.tsum_geometric, ENNReal.tsum_eq_iSup_nat, ENNReal.mul_iSup]
  simp_rw [← playSum_mul_period hbase]
  exact le_antisymm
    (iSup_le fun k => le_iSup_of_le k (monotone_playSum (Nat.le_mul_of_pos_right k hperiod)))
    (iSup_le fun m => le_iSup _ _)

/-- Slope products of the play are finite. -/
theorem playSlope_ne_top (k : ℕ) : playSlope slope choice vertex k ≠ ⊤ := by
  rw [playSlope, ← ENNReal.ofNNReal_finsetProd]
  exact ENNReal.coe_ne_top

/-- Partial sums of the play series are finite. -/
theorem playSum_ne_top (k : ℕ) : playSum slope shift choice vertex k ≠ ⊤ :=
  ENNReal.sum_ne_top.2 fun _ _ => ENNReal.mul_ne_top (playSlope_ne_top _) ENNReal.coe_ne_top

/-- With positive slopes, slope products of the play are positive. -/
theorem playSlope_ne_zero (hslope : ∀ edge, 0 < slope edge) (k : ℕ) :
    playSlope slope choice vertex k ≠ 0 :=
  prod_ne_zero_iff.2 fun _ _ => by simpa using (hslope _).ne'

/-- With positive shifts, nonempty partial sums of the play series are positive. -/
theorem playSum_ne_zero (hshift : ∀ edge, 0 < shift edge) {k : ℕ} (hk : 0 < k) :
    playSum slope shift choice vertex k ≠ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hk
  rw [zero_add, add_comm, playSum_add, playSum_one]
  intro hzero
  exact (hshift _).ne' (by exact_mod_cast (add_eq_zero.1 hzero).1)

/-! ### Agreement of plays -/

section Agreement

variable {choice' : G.PositionalStrategy} {u : V}

/-- Two strategies agreeing away from `u` have the same play until it first visits `u`. -/
theorem playVertex_eq_of_forall_lt_ne
    (hagree : ∀ vertex, vertex ≠ u → choice' vertex = choice vertex) {m : ℕ}
    (hm : ∀ k < m, playVertex choice vertex k ≠ u) {k : ℕ} (hk : k ≤ m) :
    playVertex choice' vertex k = playVertex choice vertex k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [playVertex_succ, playVertex_succ, ih (Nat.le_of_succ_le hk), next, next,
      hagree _ (hm k (Nat.lt_of_succ_le hk))]

/-- Two strategies agreeing away from `u` make the same moves until the play first visits `u`. -/
theorem playEdge_eq_of_forall_lt_ne
    (hagree : ∀ vertex, vertex ≠ u → choice' vertex = choice vertex) {m : ℕ}
    (hm : ∀ k < m, playVertex choice vertex k ≠ u) {k : ℕ} (hk : k < m) :
    playEdge choice' vertex k = playEdge choice vertex k := by
  rw [playEdge, playEdge, playVertex_eq_of_forall_lt_ne hagree hm hk.le, hagree _ (hm k hk)]

/-- Two strategies agreeing away from `u` have the same slope products until the play first
visits `u`. -/
theorem playSlope_eq_of_forall_lt_ne
    (hagree : ∀ vertex, vertex ≠ u → choice' vertex = choice vertex)
    {m : ℕ} (hm : ∀ k < m, playVertex choice vertex k ≠ u) {k : ℕ} (hk : k ≤ m) :
    playSlope slope choice' vertex k = playSlope slope choice vertex k :=
  prod_congr rfl fun _ hj => by
    rw [playEdge_eq_of_forall_lt_ne hagree hm ((mem_range.1 hj).trans_le hk)]

/-- Two strategies agreeing away from `u` have the same partial sums until the play first
visits `u`. -/
theorem playSum_eq_of_forall_lt_ne
    (hagree : ∀ vertex, vertex ≠ u → choice' vertex = choice vertex) {m : ℕ}
    (hm : ∀ k < m, playVertex choice vertex k ≠ u) :
    playSum slope shift choice' vertex m = playSum slope shift choice vertex m :=
  sum_congr rfl fun _ hj => by
    rw [playSlope_eq_of_forall_lt_ne hagree hm (mem_range.1 hj).le,
      playEdge_eq_of_forall_lt_ne hagree hm (mem_range.1 hj)]

/-- Two strategies agreeing away from `u` have the same play value from a vertex whose play
never visits `u`. -/
theorem playValue_eq_of_forall_ne
    (hagree : ∀ vertex, vertex ≠ u → choice' vertex = choice vertex)
    (hnever : ∀ k, playVertex choice vertex k ≠ u) :
    playValue slope shift choice' vertex = playValue slope shift choice vertex :=
  iSup_congr fun _ => playSum_eq_of_forall_lt_ne hagree fun k _ => hnever k

/-- If the play from a vertex first visits `u` after `m` moves, the play value of a strategy
agreeing away from `u` is the partial sum over those moves plus their slope product times its
value at `u`. -/
theorem playValue_eq_of_first_visit
    (hagree : ∀ vertex, vertex ≠ u → choice' vertex = choice vertex)
    {m : ℕ} (hm : ∀ k < m, playVertex choice vertex k ≠ u)
    (hvisit : playVertex choice vertex m = u) :
    playValue slope shift choice' vertex =
      playSum slope shift choice vertex m +
        playSlope slope choice vertex m * playValue slope shift choice' u := by
  rw [playValue_add m, playSum_eq_of_forall_lt_ne hagree hm,
    playSlope_eq_of_forall_lt_ne hagree hm le_rfl, playVertex_eq_of_forall_lt_ne hagree hm le_rfl,
    hvisit]

end Agreement

/-- The arithmetic of a strict improvement around a closed walk: if `x = a (s + p x) + b` with `b`
positive and finite, and `z < a (s + p z) + b`, then `z < x`. -/
private theorem lt_of_eq_mul_add_of_lt_mul_add {a b s p x z : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (hs : s ≠ ⊤) (hp : p ≠ ⊤) (hb0 : 0 < b) (hx : x = a * (s + p * x) + b)
    (hz : z < a * (s + p * z) + b) : z < x := by
  by_contra hle
  push Not at hle
  have hz_top : z ≠ ⊤ := ne_top_of_lt hz
  have hx_top : x ≠ ⊤ := ne_top_of_le_ne_top hz_top hle
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  lift s to ℝ≥0 using hs
  lift p to ℝ≥0 using hp
  lift x to ℝ≥0 using hx_top
  lift z to ℝ≥0 using hz_top
  norm_cast at hx hz hle hb0
  have hx' : (x : ℝ) = a * (s + p * x) + b := by exact_mod_cast hx
  have hz' : (z : ℝ) < a * (s + p * z) + b := by exact_mod_cast hz
  have hle' : (x : ℝ) ≤ z := by exact_mod_cast hle
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb0
  have ha0 : (0 : ℝ) ≤ a := a.coe_nonneg
  have hs0 : (0 : ℝ) ≤ s := s.coe_nonneg
  have hp0 : (0 : ℝ) ≤ p := p.coe_nonneg
  have hx0 : (0 : ℝ) < x := by
    nlinarith [mul_nonneg ha0 (add_nonneg hs0 (mul_nonneg hp0 x.coe_nonneg))]
  have h1 : 0 < 1 - (a : ℝ) * p := by nlinarith [mul_nonneg ha0 hs0]
  have h2 : (1 - (a : ℝ) * p) * (z - x) < 0 := by nlinarith
  have h3 : 0 ≤ (1 - (a : ℝ) * p) * (z - x) := mul_nonneg h1.le (by linarith)
  linarith

/-- **Strict improvement of a play value.**  Let `choice'` agree with `choice` away from `u`, and
suppose the move of `choice'` at `u` strictly improves on the play value of `choice` there.
Then with positive shifts the play values of `choice'` dominate those of `choice` everywhere,
strictly at `u`.  When the play of `choice` from the new successor returns to `u`, the new simple
cycle through `u` either does not contract, and the value at `u` becomes `⊤`, or contracts to a
fixed point above the old value. -/
theorem playValue_le_and_lt_of_lt (hshift : ∀ edge, 0 < shift edge)
    {choice' : G.PositionalStrategy} {u : V}
    (hagree : ∀ vertex, vertex ≠ u → choice' vertex = choice vertex)
    (hgain : playValue slope shift choice u <
      slope (choice' u).1 * playValue slope shift choice (next choice' u) + shift (choice' u).1) :
    playValue slope shift choice ≤ playValue slope shift choice' ∧
      playValue slope shift choice u < playValue slope shift choice' u := by
  classical
  have hu : playValue slope shift choice u < playValue slope shift choice' u := by
    by_cases hvisit : ∃ k, playVertex choice (next choice' u) k = u
    · have hm : ∀ k < Nat.find hvisit, playVertex choice (next choice' u) k ≠ u :=
        fun k hk => Nat.find_min hvisit hk
      have hfirst := Nat.find_spec hvisit
      have hold : playValue slope shift choice (next choice' u) =
          playSum slope shift choice (next choice' u) (Nat.find hvisit) +
            playSlope slope choice (next choice' u) (Nat.find hvisit) *
              playValue slope shift choice u := by
        rw [playValue_add (Nat.find hvisit), hfirst]
      have hnew := playValue_eq (slope := slope) (shift := shift) choice' u
      rw [playValue_eq_of_first_visit hagree hm hfirst] at hnew
      rw [hold] at hgain
      exact lt_of_eq_mul_add_of_lt_mul_add ENNReal.coe_ne_top ENNReal.coe_ne_top
        (playSum_ne_top _) (playSlope_ne_top _) (by exact_mod_cast hshift _) hnew hgain
    · push Not at hvisit
      rw [playValue_eq choice' u, playValue_eq_of_forall_ne hagree hvisit]
      exact hgain
  refine ⟨fun vertex => ?_, hu⟩
  by_cases hvisit : ∃ k, playVertex choice vertex k = u
  · have hm : ∀ k < Nat.find hvisit, playVertex choice vertex k ≠ u :=
      fun k hk => Nat.find_min hvisit hk
    have hfirst := Nat.find_spec hvisit
    rw [playValue_eq_of_first_visit hagree hm hfirst, playValue_add (Nat.find hvisit), hfirst]
    gcongr
  · push Not at hvisit
    rw [playValue_eq_of_forall_ne hagree hvisit]

/-! ### The simple cycle reached by a play -/

section Cycle

variable [Fintype V]

/-- The base of the simple cycle reached by the play from a vertex: the vertex reached after as many
moves as there are vertices. -/
def cycleBase (choice : G.PositionalStrategy) (vertex : V) : V :=
  playVertex choice vertex (Fintype.card V)

/-- The length of the simple cycle reached by the play: the minimal period of its base. -/
def cycleLength (choice : G.PositionalStrategy) (vertex : V) : ℕ :=
  minimalPeriod (next choice) (cycleBase choice vertex)

/-- The slope product of the simple cycle reached by the play. -/
def cycleSlope (slope : E → ℝ≥0) (choice : G.PositionalStrategy) (vertex : V) : ℝ≥0∞ :=
  playSlope slope choice (cycleBase choice vertex) (cycleLength choice vertex)

/-- The weight of the simple cycle reached by the play: the sum of the weights of its edges. -/
def cycleWeight (weight : E → ℝ) (choice : G.PositionalStrategy) (vertex : V) : ℝ :=
  ∑ k ∈ range (cycleLength choice vertex), weight (playEdge choice (cycleBase choice vertex) k)

/-- The mean weight of the simple cycle reached by the play. -/
def cycleMean (weight : E → ℝ) (choice : G.PositionalStrategy) (vertex : V) : ℝ :=
  cycleWeight weight choice vertex / cycleLength choice vertex

/-- The base of the simple cycle reached is a periodic point of the successor map. -/
theorem cycleBase_mem_periodicPts (choice : G.PositionalStrategy) (vertex : V) :
    cycleBase choice vertex ∈ periodicPts (next choice) := by
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card V + 1) => (next choice)^[i] vertex) (by simp)
  have key : ∀ i j : Fin (Fintype.card V + 1), (i : ℕ) < j →
      (next choice)^[i] vertex = (next choice)^[j] vertex →
        cycleBase choice vertex ∈ periodicPts (next choice) := by
    intro i j hij heq
    have hper : IsPeriodicPt (next choice) (j - i) ((next choice)^[i] vertex) := by
      change (next choice)^[j - i] ((next choice)^[i] vertex) = (next choice)^[i] vertex
      rw [← iterate_add_apply, Nat.sub_add_cancel hij.le]
      exact heq.symm
    have hbase := hper.apply_iterate (Fintype.card V - i)
    rw [← iterate_add_apply, Nat.sub_add_cancel (Nat.lt_succ_iff.1 i.isLt)] at hbase
    exact ⟨j - i, Nat.sub_pos_of_lt hij, hbase⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hij | hij
  · exact key i j hij heq
  · exact key j i hij heq.symm

/-- The simple cycle reached has positive length. -/
theorem cycleLength_pos (choice : G.PositionalStrategy) (vertex : V) :
    0 < cycleLength choice vertex :=
  minimalPeriod_pos_of_mem_periodicPts (cycleBase_mem_periodicPts choice vertex)

/-- The simple cycle reached has at most as many edges as there are vertices. -/
theorem cycleLength_le_card (choice : G.PositionalStrategy) (vertex : V) :
    cycleLength choice vertex ≤ Fintype.card V :=
  minimalPeriod_le_card

/-- **Finiteness of a play value.**  With positive slopes and shifts, the play value is finite
exactly when the slope product of the simple cycle reached is below `1`. -/
theorem playValue_lt_top_iff (hslope : ∀ edge, 0 < slope edge) (hshift : ∀ edge, 0 < shift edge)
    (choice : G.PositionalStrategy) (vertex : V) :
    playValue slope shift choice vertex < ⊤ ↔ cycleSlope slope choice vertex < 1 := by
  rw [playValue_add (Fintype.card V)]
  change _ + _ * playValue slope shift choice (cycleBase choice vertex) < ⊤ ↔ _
  rw [playValue_of_isPeriodicPt (cycleLength_pos choice vertex)
    (isPeriodicPt_minimalPeriod _ _)]
  change _ + _ * (_ * (1 - cycleSlope slope choice vertex)⁻¹) < ⊤ ↔ _
  constructor
  · intro hlt
    by_contra hge
    push Not at hge
    rw [tsub_eq_zero_of_le hge, ENNReal.inv_zero,
      ENNReal.mul_top (playSum_ne_zero hshift (cycleLength_pos choice vertex)),
      ENNReal.mul_top (playSlope_ne_zero hslope _)] at hlt
    simp at hlt
  · intro hlt
    refine ENNReal.add_lt_top.2 ⟨(playSum_ne_top _).lt_top, ENNReal.mul_lt_top
      (playSlope_ne_top _).lt_top (ENNReal.mul_lt_top (playSum_ne_top _).lt_top ?_)⟩
    exact ENNReal.inv_lt_top.2 (tsub_pos_of_lt hlt)

/-- The slope product of the simple cycle reached is below `1` exactly when the real product of
the slopes of its edges is. -/
theorem cycleSlope_lt_one_iff (choice : G.PositionalStrategy) (vertex : V) :
    choice.cycleSlope slope vertex < 1 ↔
      ∏ k ∈ range (choice.cycleLength vertex),
        (slope (choice.playEdge (choice.cycleBase vertex) k) : ℝ) < 1 := by
  rw [cycleSlope, playSlope, ← ENNReal.ofNNReal_finsetProd, ENNReal.coe_lt_one_iff,
    ← NNReal.coe_lt_one, NNReal.coe_prod]

end Cycle

end PositionalStrategy

variable (G) in
/-- The positional value of a weighted game at a vertex: the minimum over positional strategies
of the minimizer of the maximum over positional strategies of the maximizer of the mean weight of
the simple cycle reached by the play of the pair.  It is meaningful when every vertex has a move;
otherwise there are no positional strategies and it is `0`. -/
def positionalValue [Fintype V] (weight : E → ℝ) (isMax : V → Prop) (vertex : V) : ℝ :=
  ⨅ minChoice : G.PositionalStrategy, ⨆ maxChoice : G.PositionalStrategy,
    (PositionalStrategy.combine isMax maxChoice minChoice).cycleMean weight vertex

end EdgeGraph

end Maths
