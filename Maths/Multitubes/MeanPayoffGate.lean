/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.MeanPayoffEncoding

/-!
# Gated mean-payoff games: one vertex from all vertices

On a finite game graph in which every vertex has a move, the minimizer wins at a vertex when the
positional value there is negative (`Maths.EdgeGraph.positionalValue`): equivalently, some
positional strategy of the minimizer makes the simple cycle reached negative against every
positional strategy of the maximizer (`Maths.EdgeGraph.positionalValue_lt_zero_iff`).

**The gated game.**  For a game with `n` vertices, integer weights and a vertex `t`, the gated
game (`Maths.EdgeGraph.gated`) gives every vertex `x` a gate of the minimizer
(`Maths.EdgeGraph.gatedIsMax`).  Every move into `x` enters its gate, which passes on to `x` with
weight `0` or resets to `t` with weight `n W + 1` (`Maths.EdgeGraph.gatedWeight`).  It has `2 n`
vertices and `m + 2 n` edges, and weights of absolute value at most `n W + 1` when those of the
game are at most `W`.

**One vertex from all vertices.**  For weights bounded below by `-W`, the minimizer wins at `t`
exactly when it wins at every vertex of the gated game, and exactly when it wins at the copy of
`t` there (`Maths.EdgeGraph.forall_positionalValue_gated_lt_zero_iff`,
`Maths.EdgeGraph.positionalValue_gated_inl_lt_zero_iff`).

* *Forward.*  Let `τ` be a positional strategy of the minimizer winning at `t`.  The set of
  vertices from which `τ` wins against every positional strategy of the maximizer contains `t`
  and is closed under the moves of the maximizer and of `τ`
  (`Maths.EdgeGraph.PositionalStrategy.cycleWeight_target_lt_zero`).  A move from such a vertex
  `u` into a vertex whose play returns to `u` reaches the simple cycle reached from `u`;
  otherwise, switching the maximizer's move at `u` to it leaves the play from the target
  unchanged and makes the simple cycle reached from `u` the one reached from the target.  The
  gated strategy follows `τ`, passes at the gates of that set and resets at the others.  Every
  play enters the set within two moves and then passes every gate, so the simple cycle it reaches
  is a simple cycle of the game under `τ` with a pass of weight `0` after every move
  (`Maths.EdgeGraph.PositionalStrategy.cycleWeight_gated_inl_lt_zero_iff`), and it is negative.
  This direction uses no bound on the weights.
* *Backward.*  A positional strategy of the gated game winning at the copy of `t` plays a
  strategy `τ` of the game at the vertices.  Against a strategy of the maximizer, lifted to the
  gated game, a reset on the play from `t` returns the play to `t`, so the simple cycle reached
  from `t` passes through a reset.  That simple cycle visits at most `n` vertices of the game, so
  its weight is at least `n W + 1 - n W > 0`
  (`Maths.EdgeGraph.PositionalStrategy.cycleWeight_gated_pos`).  So the play passes every gate,
  and the simple cycle it reaches is the one reached under `τ` and the maximizer's strategy in the
  game, with passes inserted.

The closure of the winning set is the step that positional strategies make delicate: a strategy
winning at `t` controls directly only the simple cycles reached from `t`, and a simple cycle
reached from another vertex of its reachable set is reached from `t` only after the maximizer's
strategy is changed on the way to it.

**Finiteness everywhere decides one vertex.**  Give the gated game the tied encoding: slopes
`1 + ε w'` with tied weights for `2 n` vertices, and any positive shifts.  The least fixed point of
the min-max operator is finite at every vertex exactly when the minimizer wins at `t` in the game
(`Maths.Transport.forall_affineMinMaxValue_gated_lt_top_iff`), and finite at the copy of `t`
exactly then as well (`Maths.Transport.affineMinMaxValue_gated_inl_lt_top_iff`).  The network has
`2 n` vertices and `m + 2 n` edges, and its slopes are fractions of positive integers at most
`8 n ((2 n + 1) (n W + 1) + 1)²` (`Maths.exists_encodingSlope_gatedWeight_eq_div`).  So whether
the least fixed point of a positive rational affine min-max network is finite at every vertex
decides the winner at one vertex of a mean-payoff game, through a network of polynomial size.
The cost of computing the network is not formalized.

**Simple cycles along plays.**  The simple cycle reached by a play does not change along it
(`Maths.EdgeGraph.PositionalStrategy.cycleWeight_playVertex`); the weight of a periodic play over
any period has the sign of the weight of that simple cycle
(`Maths.EdgeGraph.PositionalStrategy.cycleLength_mul_sum_playEdge_of_isPeriodicPt`); and two
strategies agreeing away from a vertex that a play avoids reach the same simple cycle
(`Maths.EdgeGraph.PositionalStrategy.cycleWeight_eq_of_forall_ne`).

## Main definitions

* `Maths.EdgeGraph.gated`, `Maths.EdgeGraph.gatedIsMax`, and `Maths.EdgeGraph.gatedWeight`: the
  gated game at a vertex.
* `Maths.EdgeGraph.PositionalStrategy.gate` and `Maths.EdgeGraph.PositionalStrategy.ungate`: a
  strategy of the game with a choice of passes and resets as a strategy of the gated game, and the
  strategy that a strategy of the gated game plays at the vertices.

## Main results

* `Maths.EdgeGraph.PositionalStrategy.cycleWeight_playVertex`,
  `Maths.EdgeGraph.PositionalStrategy.cycleLength_playVertex`, and
  `Maths.EdgeGraph.PositionalStrategy.cycleMean_playVertex`: the simple cycle reached does not
  change along the play.
* `Maths.EdgeGraph.PositionalStrategy.cycleLength_mul_sum_playEdge_of_isPeriodicPt` and
  `Maths.EdgeGraph.PositionalStrategy.cycleWeight_lt_zero_iff_of_isPeriodicPt`: the weight of a
  period.
* `Maths.EdgeGraph.PositionalStrategy.cycleWeight_eq_of_forall_ne`: agreeing strategies reach the
  same simple cycle.
* `Maths.EdgeGraph.PositionalStrategy.cycleWeight_target_lt_zero`: the winning set of a
  positional strategy of the minimizer is closed under play.
* `Maths.EdgeGraph.positionalValue_lt_zero_iff`: the minimizer wins with a positional strategy.
* `Maths.EdgeGraph.card_gated_vertex`, `Maths.EdgeGraph.card_gated_edge`, and
  `Maths.EdgeGraph.natAbs_gatedWeight_le`: the size of the gated game.
* `Maths.EdgeGraph.PositionalStrategy.cycleWeight_gated_inl_lt_zero_iff`: plays passing every
  gate.
* `Maths.EdgeGraph.PositionalStrategy.cycleWeight_gated_pos`: cycles through a reset are positive.
* `Maths.EdgeGraph.positionalValue_gated_lt_zero` and
  `Maths.EdgeGraph.positionalValue_lt_zero_of_gated`: the two directions of gating.
* `Maths.EdgeGraph.positionalValue_gated_inl_lt_zero_iff` and
  `Maths.EdgeGraph.forall_positionalValue_gated_lt_zero_iff`: **one vertex from all vertices**.
* `Maths.exists_encodingSlope_gatedWeight_eq_div`: the sizes of the slopes of the gated encoding.
* `Maths.Transport.affineMinMaxValue_gated_inl_lt_top_iff` and
  `Maths.Transport.forall_affineMinMaxValue_gated_lt_top_iff`: **finiteness everywhere decides
  one vertex of a mean-payoff game**.

## Implementation notes

The vertices of the gated game are `V ⊕ V`, with `inl x` the vertex `x` and `inr x` its gate,
and its edges are `E ⊕ V ⊕ V`, with `inl e` the move `e`, `inr (inl x)` the pass and
`inr (inr x)` the reset of the gate of `x`.  That a strategy of the gated game plays a strategy of
the game at the vertices is the hypothesis `∀ u, (gatedChoice (inl u)).1 = inl (choice u).1`; the
gate choices are separate hypotheses, since they decide whether a play stays a play of the game.
Weights are integers so that the tied encoding applies; the gating results themselves need only
the lower bound `-W` on the weights.

## Tags

mean-payoff game, positional strategy, winning region, gadget, polynomial reduction, deterministic
game, min-max function, least fixed point
-/

@[expose] public section

noncomputable section

namespace Maths

universe uV uE

variable {V : Type uV} {E : Type uE}

open Finset Function
open scoped ENNReal NNReal

namespace EdgeGraph

variable {G : EdgeGraph V E}

namespace PositionalStrategy

variable {choice : G.PositionalStrategy} {weight : E → ℝ}

/-! ### Weights of periodic plays -/

/-- Over a period of a periodic point, the weight of the play does not depend on where the
period starts. -/
theorem sum_playEdge_playVertex_of_isPeriodicPt {base : V} {period : ℕ}
    (hbase : IsPeriodicPt (next choice) period base) (k : ℕ) :
    ∑ j ∈ range period, weight (playEdge choice (playVertex choice base k) j) =
      ∑ j ∈ range period, weight (playEdge choice base j) := by
  have hstep : ∀ {base : V}, IsPeriodicPt (next choice) period base →
      ∑ j ∈ range period, weight (playEdge choice (playVertex choice base 1) j) =
        ∑ j ∈ range period, weight (playEdge choice base j) := by
    intro base hbase
    have hp : playEdge choice base period = playEdge choice base 0 := by
      rw [show playEdge choice base period = playEdge choice (playVertex choice base period) 0
        from playEdge_add period 0, show playVertex choice base period = base from hbase.eq]
    have h1 := sum_range_succ' (fun j => weight (playEdge choice base j)) period
    have h2 := sum_range_succ (fun j => weight (playEdge choice base j)) period
    rw [hp] at h2
    calc ∑ j ∈ range period, weight (playEdge choice (playVertex choice base 1) j)
        = ∑ j ∈ range period, weight (playEdge choice base (j + 1)) :=
          sum_congr rfl fun j _ => by rw [add_comm, playEdge_add]
      _ = ∑ j ∈ range period, weight (playEdge choice base j) := by linarith
  induction k generalizing base with
  | zero => rfl
  | succ k ih =>
    rw [add_comm, playVertex_add 1 k]
    exact (ih (base := playVertex choice base 1) hbase.apply).trans (hstep hbase)

/-- Over whole periods of a periodic point, the weight of the play is a multiple of the weight
of one period. -/
theorem sum_playEdge_mul_of_isPeriodicPt {base : V} {period : ℕ}
    (hbase : IsPeriodicPt (next choice) period base) (m : ℕ) :
    ∑ j ∈ range (m * period), weight (playEdge choice base j) =
      m * ∑ j ∈ range period, weight (playEdge choice base j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hshift : ∀ j, playEdge choice base (m * period + j) = playEdge choice base j :=
      fun j => by
        rw [playEdge_add, show playVertex choice base (m * period) = base from
          (hbase.const_mul m).eq]
    rw [Nat.succ_mul, sum_range_add, ih]
    simp only [hshift]
    push_cast
    ring

section Cycle

variable [Fintype V]

/-- **The weight of a period.**  For any period `p` of a periodic point `b` of the successor
map, the weight of the play over `p` moves from `b`, times the length of the simple cycle
reached, is `p` times the weight of that simple cycle. -/
theorem cycleLength_mul_sum_playEdge_of_isPeriodicPt {base : V} {period : ℕ}
    (hbase : IsPeriodicPt (next choice) period base) :
    (choice.cycleLength base : ℝ) * ∑ j ∈ range period, weight (playEdge choice base j) =
      period * choice.cycleWeight weight base := by
  rcases Nat.eq_zero_or_pos period with rfl | hperiod
  · simp
  have hmem : base ∈ periodicPts (next choice) := mk_mem_periodicPts hperiod hbase
  have hlength : choice.cycleLength base = minimalPeriod (next choice) base :=
    minimalPeriod_apply_iterate hmem _
  have hweight : choice.cycleWeight weight base =
      ∑ j ∈ range (minimalPeriod (next choice) base), weight (playEdge choice base j) := by
    rw [cycleWeight, hlength]
    exact sum_playEdge_playVertex_of_isPeriodicPt (isPeriodicPt_minimalPeriod _ _) _
  obtain ⟨m, hm⟩ := hbase.minimalPeriod_dvd
  rw [hweight, hlength, hm, mul_comm (minimalPeriod _ _) m,
    sum_playEdge_mul_of_isPeriodicPt (isPeriodicPt_minimalPeriod _ _)]
  push_cast
  ring

/-- The sign of the weight of the simple cycle reached from a periodic point is the sign of the
weight of the play over any positive period. -/
theorem cycleWeight_lt_zero_iff_of_isPeriodicPt {base : V} {period : ℕ} (hperiod : 0 < period)
    (hbase : IsPeriodicPt (next choice) period base) :
    choice.cycleWeight weight base < 0 ↔
      ∑ j ∈ range period, weight (playEdge choice base j) < 0 := by
  have h := cycleLength_mul_sum_playEdge_of_isPeriodicPt (weight := weight) hbase
  have hq : (0 : ℝ) < choice.cycleLength base := by exact_mod_cast cycleLength_pos _ _
  have hp : (0 : ℝ) < period := by exact_mod_cast hperiod
  constructor <;> intro hneg <;> nlinarith

/-- The base of the simple cycle reached after `k` moves is reached `k` moves after the base. -/
theorem cycleBase_playVertex (vertex : V) (k : ℕ) :
    choice.cycleBase (playVertex choice vertex k) =
      playVertex choice (choice.cycleBase vertex) k := by
  rw [cycleBase, cycleBase, ← playVertex_add, ← playVertex_add, add_comm]

/-- The simple cycle reached does not change along the play: its length. -/
theorem cycleLength_playVertex (vertex : V) (k : ℕ) :
    choice.cycleLength (playVertex choice vertex k) = choice.cycleLength vertex := by
  rw [cycleLength, cycleLength, cycleBase_playVertex]
  exact minimalPeriod_apply_iterate (cycleBase_mem_periodicPts choice vertex) k

/-- The simple cycle reached does not change along the play: its weight. -/
theorem cycleWeight_playVertex (vertex : V) (k : ℕ) :
    choice.cycleWeight weight (playVertex choice vertex k) = choice.cycleWeight weight vertex := by
  rw [cycleWeight, cycleWeight, cycleLength_playVertex, cycleBase_playVertex]
  exact sum_playEdge_playVertex_of_isPeriodicPt (isPeriodicPt_minimalPeriod _ _) k

/-- The simple cycle reached does not change along the play: its mean weight. -/
theorem cycleMean_playVertex (vertex : V) (k : ℕ) :
    choice.cycleMean weight (playVertex choice vertex k) = choice.cycleMean weight vertex := by
  rw [cycleMean, cycleMean, cycleWeight_playVertex, cycleLength_playVertex]

/-- Two strategies agreeing away from `u` reach the same simple cycle, of the same weight, from
a vertex whose play never visits `u`. -/
theorem cycleWeight_eq_of_forall_ne {choice' : G.PositionalStrategy} {u : V}
    (hagree : ∀ vertex, vertex ≠ u → choice' vertex = choice vertex) {vertex : V}
    (hnever : ∀ k, playVertex choice vertex k ≠ u) :
    choice'.cycleWeight weight vertex = choice.cycleWeight weight vertex := by
  have hvertex : ∀ k, playVertex choice' vertex k = playVertex choice vertex k := fun k =>
    playVertex_eq_of_forall_lt_ne hagree (m := k) (fun j _ => hnever j) le_rfl
  have hedge : ∀ k, playEdge choice' vertex k = playEdge choice vertex k := fun k =>
    playEdge_eq_of_forall_lt_ne hagree (m := k + 1) (fun j _ => hnever j) (Nat.lt_succ_self k)
  have hbase : choice'.cycleBase vertex = choice.cycleBase vertex := hvertex _
  have hplay : ∀ k, playVertex choice' (choice'.cycleBase vertex) k =
      playVertex choice (choice.cycleBase vertex) k := fun k => by
    rw [cycleBase, cycleBase, ← playVertex_add, ← playVertex_add, hvertex]
  have hlength : choice'.cycleLength vertex = choice.cycleLength vertex := by
    refine minimalPeriod_eq_minimalPeriod_iff.2 fun k => ?_
    change playVertex choice' (choice'.cycleBase vertex) k = choice'.cycleBase vertex ↔
      playVertex choice (choice.cycleBase vertex) k = choice.cycleBase vertex
    rw [hplay, hbase]
  rw [cycleWeight, cycleWeight, hlength]
  refine sum_congr rfl fun k _ => ?_
  rw [cycleBase, cycleBase, ← playEdge_add, ← playEdge_add, hedge]

/-- **The winning set of a positional strategy of the minimizer is closed under play.**  If
against every positional strategy of the maximizer the simple cycle reached from `u` is
negative, then so is the simple cycle reached from the target of any move at `u` of the
maximizer, and of the move at `u` of the minimizer. -/
theorem cycleWeight_target_lt_zero {isMax : V → Prop} {minChoice : G.PositionalStrategy}
    {u : V} (hu : ∀ maxChoice : G.PositionalStrategy,
      (combine isMax maxChoice minChoice).cycleWeight weight u < 0)
    (edge : {edge : E // G.source edge = u}) (hedge : isMax u ∨ edge = minChoice u)
    (maxChoice : G.PositionalStrategy) :
    (combine isMax maxChoice minChoice).cycleWeight weight (G.target edge.1) < 0 := by
  classical
  by_cases hmax : isMax u
  · by_cases hvisit : ∃ k, playVertex (combine isMax maxChoice minChoice) (G.target edge.1) k = u
    · obtain ⟨k, hk⟩ := hvisit
      rw [← cycleWeight_playVertex _ k, hk]
      exact hu maxChoice
    · push Not at hvisit
      set choice' := combine isMax (Function.update maxChoice u edge) minChoice
      have hagree : ∀ vertex, vertex ≠ u →
          choice' vertex = combine isMax maxChoice minChoice vertex := fun vertex hvertex => by
        simp [choice', combine, Function.update_of_ne hvertex]
      have hnew : choice' u = edge := by simp [choice', combine, hmax]
      rw [← cycleWeight_eq_of_forall_ne hagree hvisit]
      have hnext : playVertex choice' u 1 = G.target edge.1 := by
        change G.target (choice' u).1 = _
        rw [hnew]
      rw [← hnext, cycleWeight_playVertex]
      exact hu _
  · have hchoice : combine isMax maxChoice minChoice u = edge := by
      simp [combine, hmax, hedge.resolve_left hmax]
    have hnext : playVertex (combine isMax maxChoice minChoice) u 1 = G.target edge.1 := by
      change G.target (combine isMax maxChoice minChoice u).1 = _
      rw [hchoice]
    rw [← hnext, cycleWeight_playVertex]
    exact hu maxChoice

end Cycle

end PositionalStrategy

open PositionalStrategy

/-- **The minimizer wins with a positional strategy.**  On a finite game graph in which every
vertex has a move, the positional value at a vertex is negative exactly when some positional
strategy of the minimizer makes the simple cycle reached negative against every positional
strategy of the maximizer. -/
theorem positionalValue_lt_zero_iff [Fintype V] [Finite E]
    (hmove : ∀ vertex, ∃ edge, G.source edge = vertex) {weight : E → ℝ} {isMax : V → Prop}
    {vertex : V} :
    G.positionalValue weight isMax vertex < 0 ↔
      ∃ minChoice : G.PositionalStrategy, ∀ maxChoice : G.PositionalStrategy,
        (combine isMax maxChoice minChoice).cycleWeight weight vertex < 0 := by
  have : Nonempty G.PositionalStrategy :=
    ⟨fun vertex => ⟨(hmove vertex).choose, (hmove vertex).choose_spec⟩⟩
  have hmean : ∀ choice : G.PositionalStrategy,
      choice.cycleMean weight vertex < 0 ↔ choice.cycleWeight weight vertex < 0 := fun choice => by
    rw [cycleMean, div_lt_iff₀ (by exact_mod_cast cycleLength_pos _ _), zero_mul]
  constructor
  · intro hneg
    obtain ⟨minChoice, hmin⟩ := exists_eq_ciInf_of_finite (f := fun minChoice =>
      ⨆ maxChoice : G.PositionalStrategy,
        (combine isMax maxChoice minChoice).cycleMean weight vertex)
    refine ⟨minChoice, fun maxChoice => (hmean _).1 ?_⟩
    exact ((le_ciSup (Set.finite_range _).bddAbove maxChoice).trans_eq hmin).trans_lt hneg
  · rintro ⟨minChoice, hmin⟩
    obtain ⟨maxChoice, hmax⟩ := exists_eq_ciSup_of_finite
      (f := fun maxChoice => (combine isMax maxChoice minChoice).cycleMean weight vertex)
    exact (ciInf_le (Set.finite_range _).bddBelow minChoice).trans_lt
      (hmax ▸ (hmean _).2 (hmin maxChoice))

/-! ### The gated game -/

variable (G) in
/-- The gated game graph at a vertex `t`.  Its vertices are the vertices `inl x` of the game and
their gates `inr x`.  A move `e` of the game becomes the edge `inl e` from `inl (source e)` to
the gate `inr (target e)` of its target, and the gate of `x` has two edges: the pass
`inr (inl x)` on to `inl x`, and the reset `inr (inr x)` to `inl t`. -/
def gated (t : V) : EdgeGraph (V ⊕ V) (E ⊕ V ⊕ V) where
  source
    | .inl edge => .inl (G.source edge)
    | .inr (.inl x) => .inr x
    | .inr (.inr x) => .inr x
  target
    | .inl edge => .inr (G.target edge)
    | .inr (.inl x) => .inl x
    | .inr (.inr _) => .inl t

/-- The players of the gated game: every vertex keeps its player, and the gates belong to the
minimizer. -/
def gatedIsMax (isMax : V → Prop) : V ⊕ V → Prop :=
  Sum.elim isMax fun _ => False

/-- The weights of the gated game for a game with `n` vertices: every move keeps its weight,
passes weigh `0`, and resets weigh `n W + 1`. -/
def gatedWeight [Fintype V] (W : ℕ) (weight : E → ℤ) : E ⊕ V ⊕ V → ℤ
  | .inl edge => weight edge
  | .inr (.inl _) => 0
  | .inr (.inr _) => (Fintype.card V * W + 1 : ℕ)

variable {t : V}

/-- A move of the game leaves its source in the gated game. -/
@[simp] theorem gated_source_inl (edge : E) :
    (G.gated t).source (.inl edge) = .inl (G.source edge) := rfl

/-- A move of the game enters the gate of its target in the gated game. -/
@[simp] theorem gated_target_inl (edge : E) :
    (G.gated t).target (.inl edge) = .inr (G.target edge) := rfl

/-- The pass of a gate leaves the gate. -/
@[simp] theorem gated_source_pass (x : V) : (G.gated t).source (.inr (.inl x)) = .inr x := rfl

/-- The pass of the gate of `x` moves on to `x`. -/
@[simp] theorem gated_target_pass (x : V) : (G.gated t).target (.inr (.inl x)) = .inl x := rfl

/-- The reset of a gate leaves the gate. -/
@[simp] theorem gated_source_reset (x : V) : (G.gated t).source (.inr (.inr x)) = .inr x := rfl

/-- The reset of a gate moves to `t`. -/
@[simp] theorem gated_target_reset (x : V) : (G.gated t).target (.inr (.inr x)) = .inl t := rfl

/-- The edges of the gated game out of a vertex are its moves in the game. -/
theorem gated_source_eq_inl_iff {edge : E ⊕ V ⊕ V} {u : V} :
    (G.gated t).source edge = .inl u ↔ ∃ move, G.source move = u ∧ edge = .inl move := by
  rcases edge with move | x | x <;> simp

/-- The edges of the gated game out of a gate are its pass and its reset. -/
theorem gated_source_eq_inr_iff {edge : E ⊕ V ⊕ V} {x : V} :
    (G.gated t).source edge = .inr x ↔ edge = .inr (.inl x) ∨ edge = .inr (.inr x) := by
  rcases edge with move | y | y <;> simp

/-- If every vertex of a game has a move, so does every vertex of its gated game. -/
theorem gated_exists_source_eq (hmove : ∀ vertex, ∃ edge, G.source edge = vertex)
    (vertex : V ⊕ V) : ∃ edge, (G.gated t).source edge = vertex := by
  rcases vertex with u | x
  · obtain ⟨edge, hedge⟩ := hmove u
    exact ⟨.inl edge, by simp [hedge]⟩
  · exact ⟨.inr (.inl x), rfl⟩

/-- The gated game has twice as many vertices as the game. -/
theorem card_gated_vertex [Fintype V] : Fintype.card (V ⊕ V) = 2 * Fintype.card V := by
  rw [Fintype.card_sum, two_mul]

/-- The gated game has two more edges than the game for every vertex of the game. -/
theorem card_gated_edge [Fintype V] [Fintype E] :
    Fintype.card (E ⊕ V ⊕ V) = Fintype.card E + 2 * Fintype.card V := by
  rw [Fintype.card_sum, Fintype.card_sum, two_mul]

/-- For a nonempty game with weights of absolute value at most `W`, the weights of the gated game
have absolute value at most `n W + 1`. -/
theorem natAbs_gatedWeight_le [Fintype V] [Nonempty V] {W : ℕ} {weight : E → ℤ}
    (hW : ∀ edge, (weight edge).natAbs ≤ W) (edge : E ⊕ V ⊕ V) :
    (gatedWeight W weight edge).natAbs ≤ Fintype.card V * W + 1 := by
  rcases edge with move | x | x
  · have : W ≤ Fintype.card V * W := Nat.le_mul_of_pos_left W Fintype.card_pos
    exact (hW move).trans (by omega)
  · simp [gatedWeight]
  · exact (Int.natAbs_natCast _).le

/-! ### Strategies of the gated game -/

namespace PositionalStrategy

open scoped Classical in
/-- The positional strategy of the gated game that follows a positional strategy of the game at
the vertices and, at the gate of `x`, passes when `x ∈ S` and resets otherwise. -/
def gate (t : V) (choice : G.PositionalStrategy) (S : Set V) : (G.gated t).PositionalStrategy
  | .inl u => ⟨.inl (choice u).1, congrArg Sum.inl (choice u).2⟩
  | .inr x => if x ∈ S then ⟨.inr (.inl x), rfl⟩ else ⟨.inr (.inr x), rfl⟩

/-- The positional strategy of the game that a positional strategy of the gated game plays at
the vertices. -/
def ungate (choice : (G.gated t).PositionalStrategy) : G.PositionalStrategy := fun u =>
  ⟨(gated_source_eq_inl_iff.1 (choice (.inl u)).2).choose,
    (gated_source_eq_inl_iff.1 (choice (.inl u)).2).choose_spec.1⟩

/-- At a vertex, the lifted strategy makes the move of the strategy of the game. -/
theorem gate_inl (choice : G.PositionalStrategy) (S : Set V) (u : V) :
    (gate t choice S (.inl u)).1 = .inl (choice u).1 := rfl

/-- At the gate of a vertex of `S`, the lifted strategy passes. -/
theorem gate_inr_of_mem (choice : G.PositionalStrategy) {S : Set V} {x : V} (hx : x ∈ S) :
    (gate t choice S (.inr x)).1 = .inr (.inl x) := by
  simp [gate, hx]

/-- At the gate of a vertex outside `S`, the lifted strategy resets. -/
theorem gate_inr_of_notMem (choice : G.PositionalStrategy) {S : Set V} {x : V} (hx : x ∉ S) :
    (gate t choice S (.inr x)).1 = .inr (.inr x) := by
  simp [gate, hx]

/-- A strategy of the gated game makes at each vertex the move of the strategy it induces on the
game. -/
theorem inl_ungate (choice : (G.gated t).PositionalStrategy) (u : V) :
    Sum.inl (ungate choice u).1 = (choice (.inl u)).1 :=
  (gated_source_eq_inl_iff.1 (choice (.inl u)).2).choose_spec.2.symm

/-- Combining strategies of the gated game that play given strategies of the game at the
vertices plays at the vertices the combination of those strategies. -/
theorem combine_gated_inl {isMax : V → Prop} {maxChoice minChoice : (G.gated t).PositionalStrategy}
    {maxChoice' minChoice' : G.PositionalStrategy}
    (hmax : ∀ u, (maxChoice (.inl u)).1 = .inl (maxChoice' u).1)
    (hmin : ∀ u, (minChoice (.inl u)).1 = .inl (minChoice' u).1) (u : V) :
    (combine (gatedIsMax isMax) maxChoice minChoice (.inl u)).1 =
      .inl (combine isMax maxChoice' minChoice' u).1 := by
  by_cases h : isMax u
  · simp [combine, gatedIsMax, h, hmax]
  · simp [combine, gatedIsMax, h, hmin]

/-- The gates belong to the minimizer. -/
theorem combine_gated_inr {isMax : V → Prop} (maxChoice minChoice : (G.gated t).PositionalStrategy)
    (x : V) : combine (gatedIsMax isMax) maxChoice minChoice (.inr x) = minChoice (.inr x) := by
  simp [combine, gatedIsMax]

/-! ### Plays of the gated game that pass every gate -/

section Simulation

variable {choice : G.PositionalStrategy} {gatedChoice : (G.gated t).PositionalStrategy}

/-- A strategy of the gated game playing a strategy of the game at the vertices moves from a
vertex to the gate of its successor. -/
theorem next_gated_inl (hlift : ∀ u, (gatedChoice (.inl u)).1 = .inl (choice u).1) (u : V) :
    next gatedChoice (.inl u) = .inr (next choice u) := by
  rw [next, hlift]
  rfl

/-- **Plays that pass every gate.**  If a strategy of the gated game plays a strategy of the game
at the vertices and passes the gates met in the first `k` moves of the play of the game, then
its play reaches after `2 k` moves the vertex reached by the game after `k`. -/
theorem playVertex_gated_two_mul (hlift : ∀ u, (gatedChoice (.inl u)).1 = .inl (choice u).1)
    {start : V} {k : ℕ}
    (hpass : ∀ j < k, (gatedChoice (.inr (playVertex choice start (j + 1)))).1 =
      .inr (.inl (playVertex choice start (j + 1)))) :
    playVertex gatedChoice (.inl start) (2 * k) = .inl (playVertex choice start k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, playVertex_succ, playVertex_succ,
      ih fun j hj => hpass j (by omega), next_gated_inl hlift, ← playVertex_succ, next,
      hpass k (by omega)]
    rfl

/-- The vertex after `2 k + 1` moves of a play passing every gate is the gate of the vertex
reached by the game after `k + 1` moves. -/
theorem playVertex_gated_two_mul_add_one
    (hlift : ∀ u, (gatedChoice (.inl u)).1 = .inl (choice u).1) {start : V} {k : ℕ}
    (hpass : ∀ j < k, (gatedChoice (.inr (playVertex choice start (j + 1)))).1 =
      .inr (.inl (playVertex choice start (j + 1)))) :
    playVertex gatedChoice (.inl start) (2 * k + 1) = .inr (playVertex choice start (k + 1)) := by
  rw [playVertex_succ, playVertex_gated_two_mul hlift hpass, next_gated_inl hlift,
    ← playVertex_succ]

/-- The move after `2 k` moves of a play passing every gate is the move of the game. -/
theorem playEdge_gated_two_mul (hlift : ∀ u, (gatedChoice (.inl u)).1 = .inl (choice u).1)
    {start : V} {k : ℕ}
    (hpass : ∀ j < k, (gatedChoice (.inr (playVertex choice start (j + 1)))).1 =
      .inr (.inl (playVertex choice start (j + 1)))) :
    playEdge gatedChoice (.inl start) (2 * k) = .inl (playEdge choice start k) := by
  rw [playEdge, playVertex_gated_two_mul hlift hpass, hlift]
  rfl

/-- The move after `2 k + 1` moves of a play passing every gate is a pass. -/
theorem playEdge_gated_two_mul_add_one
    (hlift : ∀ u, (gatedChoice (.inl u)).1 = .inl (choice u).1) {start : V} {k : ℕ}
    (hpass : ∀ j < k + 1, (gatedChoice (.inr (playVertex choice start (j + 1)))).1 =
      .inr (.inl (playVertex choice start (j + 1)))) :
    playEdge gatedChoice (.inl start) (2 * k + 1) =
      .inr (.inl (playVertex choice start (k + 1))) := by
  rw [playEdge, playVertex_gated_two_mul_add_one hlift fun j hj => hpass j (by omega),
    hpass k (by omega)]

/-- A sum over `2 q` terms is the sum over `q` consecutive pairs. -/
private theorem sum_range_two_mul (f : ℕ → ℝ) (q : ℕ) :
    ∑ j ∈ range (2 * q), f j = ∑ i ∈ range q, (f (2 * i) + f (2 * i + 1)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 2 * (q + 1) = 2 * q + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, add_assoc]

/-- **The simple cycle of a play passing every gate.**  If a strategy of the gated game plays a
strategy of the game at the vertices and passes every gate met by the play of the game from
`start`, then the simple cycle reached from `start` in the gated game is negative exactly when the
one reached in the game is, since it is that simple cycle with a pass of weight `0` after every
move. -/
theorem cycleWeight_gated_inl_lt_zero_iff [Fintype V] {W : ℕ} {weight : E → ℤ}
    (hlift : ∀ u, (gatedChoice (.inl u)).1 = .inl (choice u).1) {start : V}
    (hpass : ∀ k, (gatedChoice (.inr (playVertex choice start (k + 1)))).1 =
      .inr (.inl (playVertex choice start (k + 1)))) :
    gatedChoice.cycleWeight (fun edge => (gatedWeight W weight edge : ℝ)) (.inl start) < 0 ↔
      choice.cycleWeight (fun edge => (weight edge : ℝ)) start < 0 := by
  have hpass' : ∀ k, (gatedChoice (.inr (playVertex choice (choice.cycleBase start) (k + 1)))).1 =
      .inr (.inl (playVertex choice (choice.cycleBase start) (k + 1))) := fun k => by
    have h := hpass (Fintype.card V + k)
    rwa [add_assoc, playVertex_add] at h
  have hbase : playVertex gatedChoice (.inl start) (2 * Fintype.card V) =
      .inl (choice.cycleBase start) :=
    playVertex_gated_two_mul hlift fun j _ => hpass j
  have hperiod : IsPeriodicPt (next choice) (choice.cycleLength start) (choice.cycleBase start) :=
    isPeriodicPt_minimalPeriod _ _
  have hgated : IsPeriodicPt (next gatedChoice) (2 * choice.cycleLength start)
      (.inl (choice.cycleBase start)) := by
    change playVertex gatedChoice (.inl (choice.cycleBase start)) (2 * choice.cycleLength start) =
      _
    rw [playVertex_gated_two_mul hlift fun j _ => hpass' j]
    exact congrArg Sum.inl hperiod.eq
  have hq : 0 < choice.cycleLength start := cycleLength_pos _ _
  rw [← cycleWeight_playVertex (choice := gatedChoice) (Sum.inl start) (2 * Fintype.card V), hbase,
    cycleWeight_lt_zero_iff_of_isPeriodicPt (by omega) hgated, sum_range_two_mul, cycleWeight]
  refine iff_of_eq (congrArg (· < 0) (sum_congr rfl fun i _ => ?_))
  rw [playEdge_gated_two_mul hlift fun j _ => hpass' j,
    playEdge_gated_two_mul_add_one hlift fun j _ => hpass' j]
  simp [gatedWeight]

end Simulation

/-- **A simple cycle through a reset is positive.**  For weights bounded below by `-W`, a periodic
play of the gated game that uses a reset reaches a simple cycle of positive weight: the simple
cycle visits at most `n` vertices of the game, so it makes at most `n` moves of the game, each of
weight at least `-W`, and at least one reset, of weight `n W + 1`. -/
theorem cycleWeight_gated_pos [Fintype V] {W : ℕ} {weight : E → ℤ}
    (hW : ∀ edge, -(W : ℤ) ≤ weight edge) (gatedChoice : (G.gated t).PositionalStrategy)
    {vertex : V ⊕ V} {period : ℕ} (hperiod : 0 < period)
    (hvertex : IsPeriodicPt (next gatedChoice) period vertex) {k : ℕ} {x : V}
    (hreset : playEdge gatedChoice vertex k = .inr (.inr x)) :
    0 < gatedChoice.cycleWeight (fun edge => (gatedWeight W weight edge : ℝ)) vertex := by
  classical
  set q := minimalPeriod (next gatedChoice) vertex with hqdef
  have hq : 0 < q := hvertex.minimalPeriod_pos hperiod
  have hqper : IsPeriodicPt (next gatedChoice) q vertex := isPeriodicPt_minimalPeriod _ _
  have hr : playEdge gatedChoice vertex (k % q) = .inr (.inr x) := by
    have h := playEdge_add (choice := gatedChoice) (vertex := vertex) (q * (k / q)) (k % q)
    rw [Nat.div_add_mod, show playVertex gatedChoice vertex (q * (k / q)) = vertex from
      (hqper.mul_const _).eq] at h
    rw [← h, hreset]
  have hkq : k % q < q := Nat.mod_lt _ hq
  set r := k % q with hrdef
  have hsource : ∀ j, (G.gated t).source (playEdge gatedChoice vertex j) =
      playVertex gatedChoice vertex j := fun j => (gatedChoice _).2
  have hrv : playVertex gatedChoice vertex r = .inr x := by
    rw [← hsource, hr]
    rfl
  have hterm : ∀ j ∈ range q,
      ((if (playVertex gatedChoice vertex j).isLeft then -(W : ℝ) else 0) +
        if j = r then (Fintype.card V * W + 1 : ℝ) else 0) ≤
        (gatedWeight W weight (playEdge gatedChoice vertex j) : ℝ) := by
    intro j _
    rcases hv : playVertex gatedChoice vertex j with u | y
    · have hj : j ≠ r := fun h => by
        rw [h, hrv] at hv
        exact Sum.inr_ne_inl hv
      obtain ⟨move, -, hmove⟩ := gated_source_eq_inl_iff.1 ((hsource j).trans hv)
      rw [hmove]
      simp only [Sum.isLeft_inl, hj, ↓reduceIte, add_zero, gatedWeight]
      exact_mod_cast hW move
    · rcases gated_source_eq_inr_iff.1 ((hsource j).trans hv) with h | h
      · have hj : j ≠ r := fun hjr => by
          rw [hjr, hr] at h
          simp at h
        simp [h, hj, gatedWeight]
      · rw [h]
        by_cases hj : j = r
        · simp [hj, gatedWeight]
        · simp only [Sum.isLeft_inr, hj, ↓reduceIte, add_zero, gatedWeight]
          positivity
  have hcard : ((range q).filter fun j => (playVertex gatedChoice vertex j).isLeft).card ≤
      Fintype.card V := by
    calc _ ≤ (univ.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (V ⊕ V)).card := by
          refine card_le_card_of_injOn (fun j => playVertex gatedChoice vertex j)
            (fun j hj => ?_) ?_
          · obtain ⟨u, hu⟩ := Sum.isLeft_iff.1 (mem_filter.1 hj).2
            simp [hu]
          · exact iterate_injOn_Iio_minimalPeriod.mono fun j hj =>
              mem_range.1 (mem_filter.1 hj).1
      _ = Fintype.card V := by simp
  have hsum : 0 < ∑ j ∈ range q, (gatedWeight W weight (playEdge gatedChoice vertex j) : ℝ) := by
    refine lt_of_lt_of_le ?_ (sum_le_sum hterm)
    rw [sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const, sum_ite_eq',
      nsmul_eq_mul]
    simp only [mem_range.2 hkq, ↓reduceIte]
    have hcard' : ((((range q).filter fun j =>
        (playVertex gatedChoice vertex j).isLeft).card : ℕ) : ℝ) ≤ Fintype.card V := by
      exact_mod_cast hcard
    have hW0 : (0 : ℝ) ≤ W := W.cast_nonneg
    nlinarith
  have hD := cycleLength_mul_sum_playEdge_of_isPeriodicPt
    (weight := fun edge => (gatedWeight W weight edge : ℝ)) hqper
  have hl : (0 : ℝ) < gatedChoice.cycleLength vertex := by exact_mod_cast cycleLength_pos _ _
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  nlinarith

end PositionalStrategy

open PositionalStrategy

/-! ### One vertex from all vertices -/

/-- **Gating, forward.**  If the minimizer wins at `t`, that is, the positional value at `t` is
negative, then the minimizer wins at every vertex of the gated game, for every `W`.
The winning strategy follows a winning positional strategy `τ` of the game at the vertices,
passes at the gates of vertices from which `τ` wins against every positional strategy of the
maximizer, and resets at the others. -/
theorem positionalValue_gated_lt_zero [Fintype V] [Finite E]
    (hmove : ∀ vertex, ∃ edge, G.source edge = vertex) {W : ℕ} {weight : E → ℤ}
    {isMax : V → Prop} (hwin : G.positionalValue (fun edge => (weight edge : ℝ)) isMax t < 0)
    (vertex : V ⊕ V) :
    (G.gated t).positionalValue (fun edge => (gatedWeight W weight edge : ℝ)) (gatedIsMax isMax)
      vertex < 0 := by
  classical
  obtain ⟨minChoice, hmin⟩ := (positionalValue_lt_zero_iff hmove).1 hwin
  let win : Set V := {u | ∀ maxChoice : G.PositionalStrategy,
    (combine isMax maxChoice minChoice).cycleWeight (fun edge => (weight edge : ℝ)) u < 0}
  have ht : t ∈ win := hmin
  refine (positionalValue_lt_zero_iff (gated_exists_source_eq hmove)).2
    ⟨gate t minChoice win, fun maxChoice => ?_⟩
  set choice := combine isMax (ungate maxChoice) minChoice with hchoice
  set gatedChoice := combine (gatedIsMax isMax) maxChoice (gate t minChoice win) with hgatedChoice
  have hlift : ∀ u, (gatedChoice (.inl u)).1 = .inl (choice u).1 :=
    combine_gated_inl (fun u => (inl_ungate maxChoice u).symm) (gate_inl minChoice win)
  have hclosed : ∀ u ∈ win, next choice u ∈ win := by
    intro u hu
    refine cycleWeight_target_lt_zero hu (choice u) ?_
    by_cases hmax : isMax u
    · exact Or.inl hmax
    · exact Or.inr (by simp [hchoice, combine, hmax])
  have hstay : ∀ u ∈ win, ∀ k, playVertex choice u k ∈ win := by
    intro u hu k
    induction k with
    | zero => exact hu
    | succ k ih =>
      rw [playVertex_succ]
      exact hclosed _ ih
  have hgate : ∀ y, (gatedChoice (.inr y)).1 = (gate t minChoice win (.inr y)).1 := fun y => by
    rw [hgatedChoice, combine_gated_inr]
  have hpass : ∀ y ∈ win, (gatedChoice (.inr y)).1 = .inr (.inl y) := fun y hy => by
    rw [hgate, gate_inr_of_mem minChoice hy]
  have henter : ∀ y, ∃ u ∈ win, next gatedChoice (.inr y) = .inl u := by
    intro y
    by_cases hy : y ∈ win
    · exact ⟨y, hy, by rw [next, hpass y hy]; rfl⟩
    · exact ⟨t, ht, by rw [next, hgate, gate_inr_of_notMem minChoice hy]; rfl⟩
  have hreach : ∃ m, ∃ u ∈ win, playVertex gatedChoice vertex m = .inl u := by
    rcases vertex with u | y
    · obtain ⟨u', hu', h⟩ := henter (next choice u)
      refine ⟨2, u', hu', ?_⟩
      change next gatedChoice (next gatedChoice (.inl u)) = _
      rw [next_gated_inl hlift, h]
    · obtain ⟨u', hu', h⟩ := henter y
      exact ⟨1, u', hu', h⟩
  obtain ⟨m, u, hu, hm⟩ := hreach
  rw [← cycleWeight_playVertex vertex m, hm,
    cycleWeight_gated_inl_lt_zero_iff hlift fun k => hpass _ (hstay u hu (k + 1))]
  exact hu _

/-- **Gating, backward.**  For weights bounded below by `-W`, if the minimizer wins at the copy
of `t` in the gated game then the minimizer wins at `t` in the game.  Against a strategy of the
maximizer lifted to the gated game, a reset on the play from `t` would make that play return to
`t` and put a reset on the simple cycle reached, which is then positive; so the play passes every
gate, and the simple cycle it reaches is that of the game with passes of weight `0` inserted. -/
theorem positionalValue_lt_zero_of_gated [Fintype V] [Finite E]
    (hmove : ∀ vertex, ∃ edge, G.source edge = vertex) {W : ℕ} {weight : E → ℤ}
    (hW : ∀ edge, -(W : ℤ) ≤ weight edge) {isMax : V → Prop}
    (hwin : (G.gated t).positionalValue (fun edge => (gatedWeight W weight edge : ℝ))
      (gatedIsMax isMax) (.inl t) < 0) :
    G.positionalValue (fun edge => (weight edge : ℝ)) isMax t < 0 := by
  classical
  obtain ⟨minChoice, hmin⟩ := (positionalValue_lt_zero_iff (gated_exists_source_eq hmove)).1 hwin
  refine (positionalValue_lt_zero_iff hmove).2 ⟨ungate minChoice, fun maxChoice => ?_⟩
  set choice := combine isMax maxChoice (ungate minChoice) with hchoice
  set gatedChoice := combine (gatedIsMax isMax) (gate t maxChoice Set.univ) minChoice
    with hgatedChoice
  have hlift : ∀ u, (gatedChoice (.inl u)).1 = .inl (choice u).1 :=
    combine_gated_inl (gate_inl maxChoice Set.univ) fun u => (inl_ungate minChoice u).symm
  have hneg := hmin (gate t maxChoice Set.univ)
  have hpass : ∀ k, (gatedChoice (.inr (playVertex choice t (k + 1)))).1 =
      .inr (.inl (playVertex choice t (k + 1))) := by
    by_contra hfail
    push Not at hfail
    have hk := Nat.find_spec hfail
    have hlt : ∀ j < Nat.find hfail, (gatedChoice (.inr (playVertex choice t (j + 1)))).1 =
        .inr (.inl (playVertex choice t (j + 1))) := fun j hj =>
      not_not.1 (Nat.find_min hfail hj)
    have hreset : (gatedChoice (.inr (playVertex choice t (Nat.find hfail + 1)))).1 =
        .inr (.inr (playVertex choice t (Nat.find hfail + 1))) :=
      (gated_source_eq_inr_iff.1 (gatedChoice _).2).resolve_left hk
    have hvertex : playVertex gatedChoice (.inl t) (2 * Nat.find hfail + 1) =
        .inr (playVertex choice t (Nat.find hfail + 1)) :=
      playVertex_gated_two_mul_add_one hlift hlt
    have hedge : playEdge gatedChoice (.inl t) (2 * Nat.find hfail + 1) =
        .inr (.inr (playVertex choice t (Nat.find hfail + 1))) := by
      rw [playEdge, hvertex, hreset]
    have hperiod : IsPeriodicPt (next gatedChoice) (2 * Nat.find hfail + 1 + 1) (.inl t) := by
      change playVertex gatedChoice (.inl t) (2 * Nat.find hfail + 1 + 1) = .inl t
      rw [playVertex_succ, hvertex, next, hreset]
      rfl
    exact absurd hneg (not_lt.2 (cycleWeight_gated_pos hW gatedChoice (by omega) hperiod
      hedge).le)
  exact (cycleWeight_gated_inl_lt_zero_iff hlift hpass).1 hneg

/-- **Gating at one vertex.**  For weights bounded below by `-W`, the minimizer wins at `t` in
the game exactly when the minimizer wins at the copy of `t` in the gated game. -/
theorem positionalValue_gated_inl_lt_zero_iff [Fintype V] [Finite E]
    (hmove : ∀ vertex, ∃ edge, G.source edge = vertex) {W : ℕ} {weight : E → ℤ}
    (hW : ∀ edge, -(W : ℤ) ≤ weight edge) {isMax : V → Prop} :
    (G.gated t).positionalValue (fun edge => (gatedWeight W weight edge : ℝ))
        (gatedIsMax isMax) (.inl t) < 0 ↔
      G.positionalValue (fun edge => (weight edge : ℝ)) isMax t < 0 :=
  ⟨positionalValue_lt_zero_of_gated hmove hW,
    fun hwin => positionalValue_gated_lt_zero hmove hwin _⟩

/-- **One vertex from all vertices.**  On a finite game graph in which every vertex has a move,
with integer weights bounded below by `-W`, the minimizer wins at `t`, that is, the positional
value there is negative, exactly when the minimizer wins at every vertex of the gated game at
`t`: the game in which every move into a vertex `x` enters a gate of the minimizer, which moves
on to `x` with weight `0` or resets to `t` with weight `n W + 1`. -/
theorem forall_positionalValue_gated_lt_zero_iff [Fintype V] [Finite E]
    (hmove : ∀ vertex, ∃ edge, G.source edge = vertex) {W : ℕ} {weight : E → ℤ}
    (hW : ∀ edge, -(W : ℤ) ≤ weight edge) {isMax : V → Prop} :
    (∀ vertex, (G.gated t).positionalValue (fun edge => (gatedWeight W weight edge : ℝ))
        (gatedIsMax isMax) vertex < 0) ↔
      G.positionalValue (fun edge => (weight edge : ℝ)) isMax t < 0 :=
  ⟨fun hwin => positionalValue_lt_zero_of_gated hmove hW (hwin _),
    positionalValue_gated_lt_zero hmove⟩

end EdgeGraph

/-! ### Finiteness everywhere decides one vertex -/

/-- **Bit size of the encoding of the gated game.**  For a game with `n ≥ 1` vertices and integer
weights of absolute value at most `W`, every slope of the tied encoding of the gated game, which
has `2 n` vertices and weights of absolute value at most `n W + 1`, is a fraction `num / den` of
positive integers at most `8 n ((2 n + 1) (n W + 1) + 1)²`. -/
theorem exists_encodingSlope_gatedWeight_eq_div [Fintype V] [Nonempty V] [Fintype E] {W : ℕ}
    {weight : E → ℤ} (hW : ∀ edge, (weight edge).natAbs ≤ W) (edge : E ⊕ V ⊕ V) :
    ∃ (num : ℤ) (den : ℕ),
      (encodingSlope (2 * Fintype.card V) (EdgeGraph.gatedWeight W weight) edge : ℝ) = num / den ∧
        0 < num ∧ 0 < den ∧
        num ≤ 4 * (2 * Fintype.card V) *
          ((2 * Fintype.card V + 1) * (Fintype.card V * W + 1) + 1) ^ 2 ∧
        den ≤ 4 * (2 * Fintype.card V) *
          ((2 * Fintype.card V + 1) * (Fintype.card V * W + 1) + 1) ^ 2 := by
  obtain ⟨num, den, h, hnum, hden, hnum', hden'⟩ := exists_encodingSlope_eq_div
    (n := 2 * Fintype.card V) (Nat.mul_pos two_pos Fintype.card_pos)
    (EdgeGraph.natAbs_gatedWeight_le hW) edge
  refine ⟨num, den, h, hnum, hden, ?_, hden'⟩
  push_cast at hnum'
  exact hnum'

namespace Transport

open EdgeGraph

variable {G : EdgeGraph V E} {t : V}

/-- **Finiteness at one vertex of the gated encoding.**  On a finite game graph in which every
vertex has a move, with integer weights bounded below by `-W`, give the gated game at `t` the tied
encoding: slopes `1 + ε w'` for its `2 n` vertices and any positive shifts.  Then the least fixed
point of the min-max operator is finite at the copy of `t` exactly when the minimizer wins at `t`
in the game. -/
theorem affineMinMaxValue_gated_inl_lt_top_iff [Fintype V] [Fintype E]
    (hmove : ∀ vertex, ∃ edge, G.source edge = vertex) {W : ℕ} {weight : E → ℤ}
    (hW : ∀ edge, -(W : ℤ) ≤ weight edge) {isMax : V → Prop} {shift : E ⊕ V ⊕ V → ℝ≥0}
    (hshift : ∀ edge, 0 < shift edge) :
    affineMinMaxValue (G.gated t) (encodingSlope (2 * Fintype.card V) (gatedWeight W weight))
        shift (gatedIsMax isMax) (.inl t) < ⊤ ↔
      G.positionalValue (fun edge => (weight edge : ℝ)) isMax t < 0 := by
  rw [← card_gated_vertex (V := V),
    affineMinMaxValue_encodingSlope_lt_top_iff (gated_exists_source_eq hmove) _ hshift]
  exact positionalValue_gated_inl_lt_zero_iff hmove hW

/-- **Finiteness everywhere decides one vertex of a mean-payoff game.**  On a finite game graph
with `n` vertices in which every vertex has a move, with integer weights bounded below by `-W`,
give the gated game at `t` the tied encoding: slopes `1 + ε w'` with `w'` the tied weights for
`2 n` vertices, and any positive shifts.  Then the least fixed point of the min-max operator is
finite at every vertex exactly when the minimizer wins at `t` in the game.  The gated game has
`2 n` vertices and `m + 2 n` edges (`Maths.EdgeGraph.card_gated_vertex`,
`Maths.EdgeGraph.card_gated_edge`), and its slopes have numerators and denominators polynomial in
`n` and `W` (`Maths.exists_encodingSlope_gatedWeight_eq_div`). -/
theorem forall_affineMinMaxValue_gated_lt_top_iff [Fintype V] [Fintype E]
    (hmove : ∀ vertex, ∃ edge, G.source edge = vertex) {W : ℕ} {weight : E → ℤ}
    (hW : ∀ edge, -(W : ℤ) ≤ weight edge) {isMax : V → Prop} {shift : E ⊕ V ⊕ V → ℝ≥0}
    (hshift : ∀ edge, 0 < shift edge) :
    (∀ vertex, affineMinMaxValue (G.gated t)
        (encodingSlope (2 * Fintype.card V) (gatedWeight W weight)) shift (gatedIsMax isMax)
          vertex < ⊤) ↔
      G.positionalValue (fun edge => (weight edge : ℝ)) isMax t < 0 := by
  rw [← card_gated_vertex (V := V)]
  simp_rw [affineMinMaxValue_encodingSlope_lt_top_iff (gated_exists_source_eq hmove) _ hshift]
  exact forall_positionalValue_gated_lt_zero_iff hmove hW

end Transport

end Maths
