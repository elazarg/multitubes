/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.StrategyIteration.HowardForced
public import Maths.Networks.StrategyIteration.HowardGatedPassage

/-!
# The gated two-ring instance: forced steps, and the change of rings

This file applies vertex-by-vertex criteria for a step of Howard's algorithm
(`Maths.HowardIteration.IsStep`) to be forced to the third step of every passage of the run on
the gated two-ring instance (`Maths.HowardGated.runStrategy`).

**Forced steps vertex by vertex.**  For a positional strategy with a constant mean, suppose that
at every vertex either the new strategy takes a move whose appraisal strictly exceeds that of
every other move out of it, or the new strategy keeps the old move and no move out of the vertex
has a larger appraisal.  If the strategies differ, then the new strategy is a bias step from the
old one, and every step leads to it (`Maths.HowardIteration.isStep_and_forced_of_biasChoice`).
The ties allowed in the second case are those the rule resolves by keeping the current move.
Likewise for mean steps, with target means in place of appraisals
(`Maths.HowardIteration.isStep_and_forced_of_meanChoice`).  On the gated instance these criteria
are stated shape by shape (`Maths.HowardGated.BiasChoice`, `Maths.HowardGated.MeanChoice`), and
the moves out of each kind of vertex are listed (`Maths.HowardGated.forall_source_eq_lane` and
its companions), so that a criterion at a vertex becomes a few comparisons of appraisals
(`Maths.HowardGated.biasChoice_lane`, `Maths.HowardGated.biasChoice_head`, …).

**The change of rings.**  After `3n + 2` steps, `n < 2^(d+1) - 1`, both rings hold closed laps,
the old one of the mean `μ_n` and the new one of the mean `μ_(n+1) > μ_n`, and the private gates,
which move into ring `B`, have the mean of ring `B`.  Every lane vertex and head of the old ring
has exactly one move to a target of larger mean, its exit (into a private gate when the old ring
is `A`), and no other vertex has any.  So the third step of the passage is a mean step, it switches
exactly the vertices of the old ring to their exits, and it leads to the strategy after `3n + 3`
steps whatever choices the rule leaves open
(`Maths.HowardGated.isStep_runStrategy_three_mul_add_two`).

**Ties at kept moves.**  The bias step condition allows a move that ties with the kept move.  Its
refinement `Maths.HowardGated.BiasChoiceTie` records which ties occur: every move other than the
kept one has a strictly smaller appraisal or lies in a given set.  The ties met along the run are
of three kinds (`Maths.HowardGated.IsTie`): an advance into a vertex that resets, against the reset
of a vertex that resets (`Maths.HowardGated.ResetTie`), whose appraisals differ by the mean; the
second move of a private gate that takes its first move (`Maths.HowardGated.GateTie`); and the
entry into lane zero from a head entering lane one, both lanes of the next block advancing
throughout (`Maths.HowardGated.EntryTie`).

## Main definitions

* `Maths.HowardGated.constAppraisal`: appraisals for a constant mean.
* `Maths.HowardGated.BiasChoice`, `Maths.HowardGated.MeanChoice`: the vertex-by-vertex conditions
  of a forced bias step and of a forced mean step between two shapes.
* `Maths.HowardGated.ResetTie`, `Maths.HowardGated.GateTie`, `Maths.HowardGated.EntryTie`,
  `Maths.HowardGated.IsTie`: the ties at kept moves.
* `Maths.HowardGated.BiasChoiceTie`: the bias step condition with its ties in a given set.

## Main results

* `Maths.HowardGated.isStep_and_forced_of_forall_biasChoice`,
  `Maths.HowardGated.isStep_and_forced_of_forall_meanChoice`: the same for shapes.
* `Maths.HowardGated.BiasChoiceTie.biasChoice`: the refinement implies the bias step condition.
* `Maths.HowardGated.isStep_runStrategy_three_mul_add_two`: **the third step of every passage is
  forced**.

## Tags

Howard's algorithm, policy iteration, forced run, mean step, binary counter
-/

@[expose] public section

noncomputable section

namespace Maths.HowardGated

open Finset Function EdgeGraph EdgeGraph.PositionalStrategy HowardIteration

variable {d : ℕ}

/-! ### The moves out of a vertex -/

/-- The moves out of a lane vertex: its reset, its advance and its exit. -/
theorem forall_source_eq_lane {P : Move d → Prop} {r : Side} {k : Fin (r.size d)} {p : Bool}
    {j : Fin 5} :
    (∀ e, (graph d).source e = .lane r k p j → P e) ↔
      P (.reset r k p j) ∧ P (.advance r k p j) ∧ P (.exit r k p j) := by
  refine ⟨fun h => ⟨h _ rfl, h _ rfl, h _ rfl⟩, fun ⟨h1, h2, h3⟩ e he => ?_⟩
  cases e <;> cases he <;> assumption

/-- The moves out of a head: its two entries and its exit. -/
theorem forall_source_eq_head {P : Move d → Prop} {r : Side} {k : Fin (r.size d)} :
    (∀ e, (graph d).source e = .head r k → P e) ↔
      P (.enter r k false) ∧ P (.enter r k true) ∧ P (.headExit r k) := by
  refine ⟨fun h => ⟨h _ rfl, h _ rfl, h _ rfl⟩, fun ⟨h1, h2, h3⟩ e he => ?_⟩
  cases e <;> cases he
  all_goals first | assumption | (cases ‹Bool› <;> assumption)

/-- The moves out of the private gate of a lane vertex. -/
theorem forall_source_eq_laneGate {P : Move d → Prop} {i : Fin d} {p : Bool} {j : Fin 5} :
    (∀ e, (graph d).source e = .laneGate i p j → P e) ↔
      P (.laneGateMove i p j false) ∧ P (.laneGateMove i p j true) := by
  refine ⟨fun h => ⟨h _ rfl, h _ rfl⟩, fun ⟨h1, h2⟩ e he => ?_⟩
  cases e <;> cases he
  cases ‹Bool› <;> assumption

/-- The moves out of the private gate of a head. -/
theorem forall_source_eq_headGate {P : Move d → Prop} {i : Fin d} :
    (∀ e, (graph d).source e = .headGate i → P e) ↔
      P (.headGateMove i false) ∧ P (.headGateMove i true) := by
  refine ⟨fun h => ⟨h _ rfl, h _ rfl⟩, fun ⟨h1, h2⟩ e he => ?_⟩
  cases e <;> cases he
  cases ‹Bool› <;> assumption

/-! ### Forced bias steps between shapes -/

variable (d) in
/-- The appraisal `w - μ + x t` of a move to `t` of weight `w`, for a constant mean `μ` and a
bias `x`. -/
def constAppraisal (μ : ℝ) (bias : Vertex d → ℝ) (e : Move d) : ℝ :=
  appraisal (graph d) (weight d) (fun _ => μ) bias e

/-- The appraisal for a constant mean, computed. -/
theorem constAppraisal_eq (μ : ℝ) (bias : Vertex d → ℝ) (e : Move d) :
    constAppraisal d μ bias e = weight d e - μ + bias e.target := rfl

/-- The condition of a forced bias step at a vertex, from the shape `σ` to the shape `σ'`, for a
constant mean `μ` and a bias: the move of `σ'` has a strictly larger appraisal than every other
move out of the vertex, or `σ'` keeps the move of `σ` and no move has a larger appraisal. -/
def BiasChoice (μ : ℝ) (bias : Vertex d → ℝ) (σ σ' : Shape d) (vertex : Vertex d) : Prop :=
  (∀ e, (graph d).source e = vertex → e ≠ σ'.move vertex →
    constAppraisal d μ bias e < constAppraisal d μ bias (σ'.move vertex)) ∨
  (σ'.move vertex = σ.move vertex ∧ ∀ e, (graph d).source e = vertex →
    constAppraisal d μ bias e ≤ constAppraisal d μ bias (σ.move vertex))

/-- **A forced bias step between shapes.**  If the bias step condition holds at every vertex and
the shapes differ at some vertex, the strategy of `σ'` is a bias step from that of `σ`, and every
step from it leads to the strategy of `σ'`. -/
theorem isStep_and_forced_of_forall_biasChoice {σ σ' : Shape d} {μ : ℝ} {bias : Vertex d → ℝ}
    (h : IsMeanBias (weight d) σ.strategy (fun _ => μ) bias)
    (hv : ∀ vertex, BiasChoice μ bias σ σ' vertex)
    (hne : ∃ vertex, σ'.move vertex ≠ σ.move vertex) :
    IsStep (weight d) σ.strategy (fun _ => μ) bias σ'.strategy ∧
      ∀ choice', IsStep (weight d) σ.strategy (fun _ => μ) bias choice' →
        choice' = σ'.strategy := by
  refine isStep_and_forced_of_biasChoice h (fun vertex => ?_) ?_
  · rcases hv vertex with hbest | ⟨heq, hle⟩
    · exact Or.inl hbest
    · exact Or.inr ⟨Subtype.ext heq, fun e he =>
        (hle e he).trans_eq (h.appraisal_self vertex)⟩
  · obtain ⟨vertex, hvertex⟩ := hne
    intro heq
    exact hvertex (congrArg (fun choice => (choice vertex).1) heq)

/-! ### Ties at kept moves -/

/-- A *reset tie* of a positional strategy: the advance of a lane vertex that resets, into a lane
vertex that resets as well.  For a constant mean its appraisal lies below that of the reset by the
mean. -/
def ResetTie (π : (graph d).PositionalStrategy) (e : Move d) : Prop :=
  ∃ r k p j j', e = .advance r k p j ∧ (graph d).target e = .lane r k p j' ∧
    (π (.lane r k p j)).1 = .reset r k p j ∧ (π (.lane r k p j')).1 = .reset r k p j'

/-- A *gate tie* of a positional strategy: the second move of a private gate of a lane vertex
that takes its first move. -/
def GateTie (π : (graph d).PositionalStrategy) (e : Move d) : Prop :=
  ∃ i p j, e = .laneGateMove i p j true ∧ (π (.laneGate i p j)).1 = .laneGateMove i p j false

/-- An *entry tie* of a positional strategy: the entry into lane zero from a head that enters lane
one, where both lanes of the next block advance throughout. -/
def EntryTie (π : (graph d).PositionalStrategy) (e : Move d) : Prop :=
  ∃ r k, e = .enter r k false ∧ (π (.head r k)).1 = .enter r k true ∧
    ∀ q j, (π (.lane r (cyclicSucc k) q j)).1 = .advance r (cyclicSucc k) q j

/-- An entry tie stays an entry tie for a strategy with the same moves at the heads that keeps
every advance of a lane vertex. -/
theorem EntryTie.of_imp {π π' : (graph d).PositionalStrategy} {e : Move d} (h : EntryTie π e)
    (hhead : ∀ r k, (π' (.head r k)).1 = (π (.head r k)).1)
    (hlane : ∀ r k q j, (π (.lane r k q j)).1 = .advance r k q j →
      (π' (.lane r k q j)).1 = .advance r k q j) : EntryTie π' e := by
  obtain ⟨r, k, rfl, h1, h2⟩ := h
  exact ⟨r, k, rfl, (hhead r k).trans h1, fun q j => hlane _ _ _ _ (h2 q j)⟩

/-- The ties at kept moves for a positional strategy with constant mean `μ`: reset ties and gate
ties when `μ = 0`, and entry ties. -/
def IsTie (μ : ℝ) (π : (graph d).PositionalStrategy) (e : Move d) : Prop :=
  μ = 0 ∧ (ResetTie π e ∨ GateTie π e) ∨ EntryTie π e

/-- The bias step condition at a vertex with its ties in `T`: the move of `σ'` has a strictly
larger appraisal than every other move out of the vertex, or `σ'` keeps the move of `σ` and every
other move out of the vertex has a smaller appraisal, or the same appraisal and lies in `T`. -/
def BiasChoiceTie (T : Move d → Prop) (μ : ℝ) (bias : Vertex d → ℝ) (σ σ' : Shape d)
    (vertex : Vertex d) : Prop :=
  (∀ e, (graph d).source e = vertex → e ≠ σ'.move vertex →
    constAppraisal d μ bias e < constAppraisal d μ bias (σ'.move vertex)) ∨
  (σ'.move vertex = σ.move vertex ∧ ∀ e, (graph d).source e = vertex → e ≠ σ.move vertex →
    constAppraisal d μ bias e < constAppraisal d μ bias (σ.move vertex) ∨
      constAppraisal d μ bias e = constAppraisal d μ bias (σ.move vertex) ∧ T e)

/-- The bias step condition with ties in a set implies the bias step condition. -/
theorem BiasChoiceTie.biasChoice {T : Move d → Prop} {σ σ' : Shape d} {μ : ℝ}
    {bias : Vertex d → ℝ} {vertex : Vertex d} (h : BiasChoiceTie T μ bias σ σ' vertex) :
    BiasChoice μ bias σ σ' vertex := by
  rcases h with h | ⟨heq, h⟩
  · exact Or.inl h
  · refine Or.inr ⟨heq, fun e he => ?_⟩
    by_cases hne : e = σ.move vertex
    · rw [hne]
    · rcases h e he hne with h | ⟨h, -⟩
      · exact h.le
      · exact h.le

/-- A comparison that is strict at every positive mean holds strictly, or as an equality at the
mean `0`. -/
theorem lt_or_eq_and_of_le_of_pos {a b μ : ℝ} {P : Prop} (hμ : 0 ≤ μ) (hle : a ≤ b)
    (hlt : 0 < μ → a < b) (hP : μ = 0 → P) : a < b ∨ a = b ∧ P := by
  rcases hle.lt_or_eq with h | h
  · exact Or.inl h
  · rcases hμ.lt_or_eq with hpos | hzero
    · exact absurd h (hlt hpos).ne
    · exact Or.inr ⟨h, hP hzero.symm⟩

/-- The bias step condition with ties in a set holds with ties in any larger set. -/
theorem BiasChoiceTie.mono {T T' : Move d → Prop} {σ σ' : Shape d} {μ : ℝ}
    {bias : Vertex d → ℝ} {vertex : Vertex d} (hT : ∀ e, T e → T' e)
    (h : BiasChoiceTie T μ bias σ σ' vertex) : BiasChoiceTie T' μ bias σ σ' vertex := by
  rcases h with h | ⟨heq, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨heq, fun e he hne => (h e he hne).imp_right fun h' => ⟨h'.1, hT e h'.2⟩⟩

section BiasChoice

variable {σ σ' : Shape d} {μ : ℝ} {bias : Vertex d → ℝ}

/-- The bias step condition at a lane vertex whose new move `m` beats its other moves. -/
theorem biasChoice_lane {r : Side} {k : Fin (r.size d)} {p : Bool} {j : Fin 5} {m : Move d}
    (h' : σ'.move (.lane r k p j) = m)
    (h1 : Move.reset r k p j ≠ m →
      constAppraisal d μ bias (.reset r k p j) < constAppraisal d μ bias m)
    (h2 : Move.advance r k p j ≠ m →
      constAppraisal d μ bias (.advance r k p j) < constAppraisal d μ bias m)
    (h3 : Move.exit r k p j ≠ m →
      constAppraisal d μ bias (.exit r k p j) < constAppraisal d μ bias m) :
    BiasChoice μ bias σ σ' (.lane r k p j) := by
  refine Or.inl ?_
  rw [h']
  exact forall_source_eq_lane.2 ⟨h1, h2, h3⟩

/-- The bias step condition at a lane vertex that keeps its move `m`, which no move beats. -/
theorem biasChoice_lane_keep {r : Side} {k : Fin (r.size d)} {p : Bool} {j : Fin 5} {m : Move d}
    (h' : σ'.move (.lane r k p j) = m) (h : σ.move (.lane r k p j) = m)
    (h1 : constAppraisal d μ bias (.reset r k p j) ≤ constAppraisal d μ bias m)
    (h2 : constAppraisal d μ bias (.advance r k p j) ≤ constAppraisal d μ bias m)
    (h3 : constAppraisal d μ bias (.exit r k p j) ≤ constAppraisal d μ bias m) :
    BiasChoice μ bias σ σ' (.lane r k p j) := by
  refine Or.inr ⟨h'.trans h.symm, ?_⟩
  rw [h]
  exact forall_source_eq_lane.2 ⟨h1, h2, h3⟩

/-- The bias step condition at a head whose new move `m` beats its other moves. -/
theorem biasChoice_head {r : Side} {k : Fin (r.size d)} {m : Move d}
    (h' : σ'.move (.head r k) = m)
    (h1 : Move.enter r k false ≠ m →
      constAppraisal d μ bias (.enter r k false) < constAppraisal d μ bias m)
    (h2 : Move.enter r k true ≠ m →
      constAppraisal d μ bias (.enter r k true) < constAppraisal d μ bias m)
    (h3 : Move.headExit r k ≠ m →
      constAppraisal d μ bias (.headExit r k) < constAppraisal d μ bias m) :
    BiasChoice μ bias σ σ' (.head r k) := by
  refine Or.inl ?_
  rw [h']
  exact forall_source_eq_head.2 ⟨h1, h2, h3⟩

/-- The bias step condition at a head whose new move enters root `q` of the next block and beats
the other entry and the exit. -/
theorem biasChoice_head_enter {r : Side} {k : Fin (r.size d)} {q : Bool}
    (h' : σ'.move (.head r k) = .enter r k q)
    (h1 : constAppraisal d μ bias (.enter r k (!q)) < constAppraisal d μ bias (.enter r k q))
    (h2 : constAppraisal d μ bias (.headExit r k) < constAppraisal d μ bias (.enter r k q)) :
    BiasChoice μ bias σ σ' (.head r k) := by
  cases q
  · exact biasChoice_head h' (fun h => absurd rfl h) (fun _ => h1) (fun _ => h2)
  · exact biasChoice_head h' (fun _ => h1) (fun h => absurd rfl h) (fun _ => h2)

/-- The bias step condition at a head whose new move is its exit, which beats both entries. -/
theorem biasChoice_head_exit {r : Side} {k : Fin (r.size d)}
    (h' : σ'.move (.head r k) = .headExit r k)
    (h1 : constAppraisal d μ bias (.enter r k false) < constAppraisal d μ bias (.headExit r k))
    (h2 : constAppraisal d μ bias (.enter r k true) < constAppraisal d μ bias (.headExit r k)) :
    BiasChoice μ bias σ σ' (.head r k) :=
  biasChoice_head h' (fun _ => h1) (fun _ => h2) (fun h => absurd rfl h)

/-- The bias step condition at the private gate of a lane vertex whose new move beats the other
one. -/
theorem biasChoice_laneGate {i : Fin d} {p : Bool} {j : Fin 5} {c : Bool}
    (h' : σ'.move (.laneGate i p j) = .laneGateMove i p j c)
    (h : constAppraisal d μ bias (.laneGateMove i p j (!c)) <
      constAppraisal d μ bias (.laneGateMove i p j c)) :
    BiasChoice μ bias σ σ' (.laneGate i p j) := by
  refine Or.inl ?_
  rw [h']
  refine forall_source_eq_laneGate.2 ⟨fun hne => ?_, fun hne => ?_⟩ <;> cases c
  · exact absurd rfl hne
  · exact h
  · exact h
  · exact absurd rfl hne

/-- The bias step condition at the private gate of a lane vertex that keeps its move, which the
other one does not beat. -/
theorem biasChoice_laneGate_keep {i : Fin d} {p : Bool} {j : Fin 5} {c : Bool}
    (h' : σ'.move (.laneGate i p j) = .laneGateMove i p j c)
    (hσ : σ.move (.laneGate i p j) = .laneGateMove i p j c)
    (h : constAppraisal d μ bias (.laneGateMove i p j (!c)) ≤
      constAppraisal d μ bias (.laneGateMove i p j c)) :
    BiasChoice μ bias σ σ' (.laneGate i p j) := by
  refine Or.inr ⟨h'.trans hσ.symm, ?_⟩
  rw [hσ]
  refine forall_source_eq_laneGate.2 ⟨?_, ?_⟩ <;> cases c
  · exact le_rfl
  · exact h
  · exact h
  · exact le_rfl

/-- The bias step condition at the private gate of a head whose new move beats the other one. -/
theorem biasChoice_headGate {i : Fin d} {c : Bool}
    (h' : σ'.move (.headGate i) = .headGateMove i c)
    (h : constAppraisal d μ bias (.headGateMove i (!c)) <
      constAppraisal d μ bias (.headGateMove i c)) :
    BiasChoice μ bias σ σ' (.headGate i) := by
  refine Or.inl ?_
  rw [h']
  refine forall_source_eq_headGate.2 ⟨fun hne => ?_, fun hne => ?_⟩ <;> cases c
  · exact absurd rfl hne
  · exact h
  · exact h
  · exact absurd rfl hne

/-- The bias step condition at the private gate of a head that keeps its move, which the other
one does not beat. -/
theorem biasChoice_headGate_keep {i : Fin d} {c : Bool}
    (h' : σ'.move (.headGate i) = .headGateMove i c)
    (hσ : σ.move (.headGate i) = .headGateMove i c)
    (h : constAppraisal d μ bias (.headGateMove i (!c)) ≤
      constAppraisal d μ bias (.headGateMove i c)) :
    BiasChoice μ bias σ σ' (.headGate i) := by
  refine Or.inr ⟨h'.trans hσ.symm, ?_⟩
  rw [hσ]
  refine forall_source_eq_headGate.2 ⟨?_, ?_⟩ <;> cases c
  · exact le_rfl
  · exact h
  · exact h
  · exact le_rfl

/-! #### The bias step condition with ties, vertex by vertex -/

variable {T : Move d → Prop}

/-- The bias step condition with ties at a lane vertex whose new move `m` beats its other
moves. -/
theorem biasChoiceTie_lane {r : Side} {k : Fin (r.size d)} {p : Bool} {j : Fin 5} {m : Move d}
    (h' : σ'.move (.lane r k p j) = m)
    (h1 : Move.reset r k p j ≠ m →
      constAppraisal d μ bias (.reset r k p j) < constAppraisal d μ bias m)
    (h2 : Move.advance r k p j ≠ m →
      constAppraisal d μ bias (.advance r k p j) < constAppraisal d μ bias m)
    (h3 : Move.exit r k p j ≠ m →
      constAppraisal d μ bias (.exit r k p j) < constAppraisal d μ bias m) :
    BiasChoiceTie T μ bias σ σ' (.lane r k p j) := by
  refine Or.inl ?_
  rw [h']
  exact forall_source_eq_lane.2 ⟨h1, h2, h3⟩

/-- The bias step condition with ties at a lane vertex that keeps its move `m`: every other move
is worse, or ties and lies in `T`. -/
theorem biasChoiceTie_lane_keep {r : Side} {k : Fin (r.size d)} {p : Bool} {j : Fin 5}
    {m : Move d} (h' : σ'.move (.lane r k p j) = m) (h : σ.move (.lane r k p j) = m)
    (h1 : Move.reset r k p j ≠ m →
      constAppraisal d μ bias (.reset r k p j) < constAppraisal d μ bias m ∨
        constAppraisal d μ bias (.reset r k p j) = constAppraisal d μ bias m ∧
          T (.reset r k p j))
    (h2 : Move.advance r k p j ≠ m →
      constAppraisal d μ bias (.advance r k p j) < constAppraisal d μ bias m ∨
        constAppraisal d μ bias (.advance r k p j) = constAppraisal d μ bias m ∧
          T (.advance r k p j))
    (h3 : Move.exit r k p j ≠ m →
      constAppraisal d μ bias (.exit r k p j) < constAppraisal d μ bias m ∨
        constAppraisal d μ bias (.exit r k p j) = constAppraisal d μ bias m ∧
          T (.exit r k p j)) :
    BiasChoiceTie T μ bias σ σ' (.lane r k p j) := by
  refine Or.inr ⟨h'.trans h.symm, ?_⟩
  rw [h]
  exact forall_source_eq_lane.2 ⟨h1, h2, h3⟩

/-- The bias step condition with ties at a head whose new move `m` beats its other moves. -/
theorem biasChoiceTie_head {r : Side} {k : Fin (r.size d)} {m : Move d}
    (h' : σ'.move (.head r k) = m)
    (h1 : Move.enter r k false ≠ m →
      constAppraisal d μ bias (.enter r k false) < constAppraisal d μ bias m)
    (h2 : Move.enter r k true ≠ m →
      constAppraisal d μ bias (.enter r k true) < constAppraisal d μ bias m)
    (h3 : Move.headExit r k ≠ m →
      constAppraisal d μ bias (.headExit r k) < constAppraisal d μ bias m) :
    BiasChoiceTie T μ bias σ σ' (.head r k) := by
  refine Or.inl ?_
  rw [h']
  exact forall_source_eq_head.2 ⟨h1, h2, h3⟩

/-- The bias step condition with ties at a head whose new move enters root `q` of the next block
and beats the other entry and the exit. -/
theorem biasChoiceTie_head_enter {r : Side} {k : Fin (r.size d)} {q : Bool}
    (h' : σ'.move (.head r k) = .enter r k q)
    (h1 : constAppraisal d μ bias (.enter r k (!q)) < constAppraisal d μ bias (.enter r k q))
    (h2 : constAppraisal d μ bias (.headExit r k) < constAppraisal d μ bias (.enter r k q)) :
    BiasChoiceTie T μ bias σ σ' (.head r k) := by
  cases q
  · exact biasChoiceTie_head h' (fun h => absurd rfl h) (fun _ => h1) (fun _ => h2)
  · exact biasChoiceTie_head h' (fun _ => h1) (fun h => absurd rfl h) (fun _ => h2)

/-- The bias step condition with ties at a head whose new move is its exit, which beats both
entries. -/
theorem biasChoiceTie_head_exit {r : Side} {k : Fin (r.size d)}
    (h' : σ'.move (.head r k) = .headExit r k)
    (h1 : constAppraisal d μ bias (.enter r k false) < constAppraisal d μ bias (.headExit r k))
    (h2 : constAppraisal d μ bias (.enter r k true) < constAppraisal d μ bias (.headExit r k)) :
    BiasChoiceTie T μ bias σ σ' (.head r k) :=
  biasChoiceTie_head h' (fun _ => h1) (fun _ => h2) (fun h => absurd rfl h)

/-- The bias step condition with ties at a head that keeps its move `m`: every other move is
worse, or ties and lies in `T`. -/
theorem biasChoiceTie_head_keep {r : Side} {k : Fin (r.size d)} {m : Move d}
    (h' : σ'.move (.head r k) = m) (h : σ.move (.head r k) = m)
    (h1 : Move.enter r k false ≠ m →
      constAppraisal d μ bias (.enter r k false) < constAppraisal d μ bias m ∨
        constAppraisal d μ bias (.enter r k false) = constAppraisal d μ bias m ∧
          T (.enter r k false))
    (h2 : Move.enter r k true ≠ m →
      constAppraisal d μ bias (.enter r k true) < constAppraisal d μ bias m ∨
        constAppraisal d μ bias (.enter r k true) = constAppraisal d μ bias m ∧
          T (.enter r k true))
    (h3 : Move.headExit r k ≠ m →
      constAppraisal d μ bias (.headExit r k) < constAppraisal d μ bias m ∨
        constAppraisal d μ bias (.headExit r k) = constAppraisal d μ bias m ∧
          T (.headExit r k)) :
    BiasChoiceTie T μ bias σ σ' (.head r k) := by
  refine Or.inr ⟨h'.trans h.symm, ?_⟩
  rw [h]
  exact forall_source_eq_head.2 ⟨h1, h2, h3⟩

/-- The bias step condition with ties at the private gate of a lane vertex whose new move beats
the other one. -/
theorem biasChoiceTie_laneGate {i : Fin d} {p : Bool} {j : Fin 5} {c : Bool}
    (h' : σ'.move (.laneGate i p j) = .laneGateMove i p j c)
    (h : constAppraisal d μ bias (.laneGateMove i p j (!c)) <
      constAppraisal d μ bias (.laneGateMove i p j c)) :
    BiasChoiceTie T μ bias σ σ' (.laneGate i p j) := by
  refine Or.inl ?_
  rw [h']
  refine forall_source_eq_laneGate.2 ⟨fun hne => ?_, fun hne => ?_⟩ <;> cases c
  · exact absurd rfl hne
  · exact h
  · exact h
  · exact absurd rfl hne

/-- The bias step condition with ties at the private gate of a lane vertex that keeps its move:
the other move is worse, or ties and lies in `T`. -/
theorem biasChoiceTie_laneGate_keep {i : Fin d} {p : Bool} {j : Fin 5} {c : Bool}
    (h' : σ'.move (.laneGate i p j) = .laneGateMove i p j c)
    (hσ : σ.move (.laneGate i p j) = .laneGateMove i p j c)
    (h : constAppraisal d μ bias (.laneGateMove i p j (!c)) <
        constAppraisal d μ bias (.laneGateMove i p j c) ∨
      constAppraisal d μ bias (.laneGateMove i p j (!c)) =
        constAppraisal d μ bias (.laneGateMove i p j c) ∧ T (.laneGateMove i p j (!c))) :
    BiasChoiceTie T μ bias σ σ' (.laneGate i p j) := by
  refine Or.inr ⟨h'.trans hσ.symm, ?_⟩
  rw [hσ]
  refine forall_source_eq_laneGate.2 ⟨fun hne => ?_, fun hne => ?_⟩ <;> cases c
  · exact absurd rfl hne
  · exact h
  · exact h
  · exact absurd rfl hne

/-- The bias step condition with ties at the private gate of a head whose new move beats the
other one. -/
theorem biasChoiceTie_headGate {i : Fin d} {c : Bool}
    (h' : σ'.move (.headGate i) = .headGateMove i c)
    (h : constAppraisal d μ bias (.headGateMove i (!c)) <
      constAppraisal d μ bias (.headGateMove i c)) :
    BiasChoiceTie T μ bias σ σ' (.headGate i) := by
  refine Or.inl ?_
  rw [h']
  refine forall_source_eq_headGate.2 ⟨fun hne => ?_, fun hne => ?_⟩ <;> cases c
  · exact absurd rfl hne
  · exact h
  · exact h
  · exact absurd rfl hne

end BiasChoice

/-! ### Forced mean steps between shapes -/

/-- The condition of a forced mean step at a vertex, from the shape `σ` to the shape `σ'`: the
move of `σ'` goes to a target of larger mean, of strictly larger mean than the target of every
other move out of the vertex, or `σ'` keeps the move of `σ` and no move goes to a target of
larger mean. -/
def MeanChoice (mean : Vertex d → ℝ) (σ σ' : Shape d) (vertex : Vertex d) : Prop :=
  (mean vertex < mean (σ'.move vertex).target ∧ ∀ e, (graph d).source e = vertex →
    e ≠ σ'.move vertex → mean e.target < mean (σ'.move vertex).target) ∨
  (σ'.move vertex = σ.move vertex ∧ ∀ e, (graph d).source e = vertex → mean e.target ≤ mean vertex)

/-- **A forced mean step between shapes.**  If the mean step condition holds at every vertex and
some vertex has a move to a target of larger mean, the strategy of `σ'` is a mean step from that
of `σ`, and every step from it leads to the strategy of `σ'`. -/
theorem isStep_and_forced_of_forall_meanChoice {σ σ' : Shape d} {mean bias : Vertex d → ℝ}
    (hv : ∀ vertex, MeanChoice mean σ σ' vertex)
    (hex : ∃ vertex, mean vertex < mean (σ'.move vertex).target) :
    IsStep (weight d) σ.strategy mean bias σ'.strategy ∧
      ∀ choice', IsStep (weight d) σ.strategy mean bias choice' → choice' = σ'.strategy := by
  refine isStep_and_forced_of_meanChoice (fun vertex => ?_) hex
  rcases hv vertex with hup | ⟨heq, hle⟩
  · exact Or.inl hup
  · exact Or.inr ⟨Subtype.ext heq, hle⟩

/-! ### The change of rings -/

section ChangeOfRings

variable {bA bB : ℕ → Bool} {sA sB : ℕ} {g : GateShape d}

/-- With two closed laps, an advance in ring `A` stays in ring `A`. -/
theorem twoLapMean_advanceTarget_a {k : Fin (Side.a.size d)} {p : Bool} {j : Fin 5} :
    twoLapMean d bA bB (advanceTarget .a k p j) = lapMean d .a bA := by
  unfold advanceTarget
  split <;> rfl

/-- With two closed laps, an advance in ring `B` stays in ring `B`. -/
theorem twoLapMean_advanceTarget_b {k : Fin (Side.b.size d)} {p : Bool} {j : Fin 5} :
    twoLapMean d bA bB (advanceTarget .b k p j) = lapMean d .b bB := by
  unfold advanceTarget
  split <;> rfl

/-- **The change of rings into `B`.**  With two closed laps, the one of `A` of smaller mean, the
mean step condition towards the closed lap of `B` with every vertex of `A` exiting holds at every
vertex. -/
theorem meanChoice_toB (hlt : lapMean d .a bA < lapMean d .b bB) (vertex : Vertex d) :
    MeanChoice (twoLapMean d bA bB) (pairShape bA sA true bB sB true g) (lapShape .b bB sB g)
      vertex := by
  have hA : (lapShape .b bB sB g).ring .a = .exits := rfl
  have hB : (lapShape .b bB sB g).ring .b = (pairShape bA sA true bB sB true g).ring .b := rfl
  cases vertex with
  | lane r k p j =>
    cases r with
    | a =>
      refine Or.inl ⟨?_, ?_⟩
      · rw [Shape.move_lane_of_exits hA]
        exact hlt
      · rw [Shape.move_lane_of_exits hA]
        refine forall_source_eq_lane.2 ⟨fun _ => hlt, fun _ => ?_, fun h => absurd rfl h⟩
        simp only [Move.target, twoLapMean_advanceTarget_a]
        exact hlt
    | b =>
      have hadv : twoLapMean d bA bB (advanceTarget .b k p j) ≤ lapMean d .b bB :=
        twoLapMean_advanceTarget_b.le
      exact Or.inr ⟨Shape.move_lane_congr hB _ _ _,
        forall_source_eq_lane.2 ⟨le_rfl, hadv, hlt.le⟩⟩
  | head r k =>
    cases r with
    | a =>
      refine Or.inl ⟨?_, ?_⟩
      · rw [Shape.move_head_of_exits hA]
        exact hlt
      · rw [Shape.move_head_of_exits hA]
        exact forall_source_eq_head.2 ⟨fun _ => hlt, fun _ => hlt, fun h => absurd rfl h⟩
    | b =>
      exact Or.inr ⟨Shape.move_head_congr hB _,
        forall_source_eq_head.2 ⟨le_rfl, le_rfl, hlt.le⟩⟩
  | laneGate i p j => exact Or.inr ⟨rfl, forall_source_eq_laneGate.2 ⟨le_rfl, le_rfl⟩⟩
  | headGate i => exact Or.inr ⟨rfl, forall_source_eq_headGate.2 ⟨le_rfl, le_rfl⟩⟩

/-- **The change of rings into `A`.**  With two closed laps, the one of `B` of smaller mean, the
mean step condition towards the closed lap of `A` with every vertex of `B` exiting holds at every
vertex. -/
theorem meanChoice_toA (hlt : lapMean d .b bB < lapMean d .a bA) (vertex : Vertex d) :
    MeanChoice (twoLapMean d bA bB) (pairShape bA sA true bB sB true g) (lapShape .a bA sA g)
      vertex := by
  have hA : (lapShape .a bA sA g).ring .a = (pairShape bA sA true bB sB true g).ring .a := rfl
  have hB : (lapShape .a bA sA g).ring .b = .exits := rfl
  cases vertex with
  | lane r k p j =>
    cases r with
    | a =>
      have hadv : twoLapMean d bA bB (advanceTarget .a k p j) ≤ lapMean d .a bA :=
        twoLapMean_advanceTarget_a.le
      exact Or.inr ⟨Shape.move_lane_congr hA _ _ _,
        forall_source_eq_lane.2 ⟨le_rfl, hadv, hlt.le⟩⟩
    | b =>
      refine Or.inl ⟨?_, ?_⟩
      · rw [Shape.move_lane_of_exits hB]
        exact hlt
      · rw [Shape.move_lane_of_exits hB]
        refine forall_source_eq_lane.2 ⟨fun _ => hlt, fun _ => ?_, fun h => absurd rfl h⟩
        simp only [Move.target, twoLapMean_advanceTarget_b]
        exact hlt
  | head r k =>
    cases r with
    | a =>
      exact Or.inr ⟨Shape.move_head_congr hA _,
        forall_source_eq_head.2 ⟨le_rfl, le_rfl, hlt.le⟩⟩
    | b =>
      refine Or.inl ⟨?_, ?_⟩
      · rw [Shape.move_head_of_exits hB]
        exact hlt
      · rw [Shape.move_head_of_exits hB]
        exact forall_source_eq_head.2 ⟨fun _ => hlt, fun _ => hlt, fun h => absurd rfl h⟩
  | laneGate i p j => exact Or.inr ⟨rfl, forall_source_eq_laneGate.2 ⟨le_rfl, le_rfl⟩⟩
  | headGate i => exact Or.inr ⟨rfl, forall_source_eq_headGate.2 ⟨le_rfl, le_rfl⟩⟩

/-- The change of rings into `B` is a forced mean step. -/
theorem isStep_toB (hd : d ≠ 0) (hlt : lapMean d .a bA < lapMean d .b bB) (bias : Vertex d → ℝ) :
    IsStep (weight d) (pairShape bA sA true bB sB true g).strategy (twoLapMean d bA bB) bias
        (lapShape .b bB sB g).strategy ∧
      ∀ choice', IsStep (weight d) (pairShape bA sA true bB sB true g).strategy
        (twoLapMean d bA bB) bias choice' → choice' = (lapShape .b bB sB g).strategy :=
  isStep_and_forced_of_forall_meanChoice (meanChoice_toB hlt)
    ⟨.lane .a ⟨0, Nat.pos_of_ne_zero hd⟩ false 0, by
      rw [Shape.move_lane_of_exits rfl]
      exact hlt⟩

/-- The change of rings into `A` is a forced mean step. -/
theorem isStep_toA (hd : d ≠ 0) (hlt : lapMean d .b bB < lapMean d .a bA) (bias : Vertex d → ℝ) :
    IsStep (weight d) (pairShape bA sA true bB sB true g).strategy (twoLapMean d bA bB) bias
        (lapShape .a bA sA g).strategy ∧
      ∀ choice', IsStep (weight d) (pairShape bA sA true bB sB true g).strategy
        (twoLapMean d bA bB) bias choice' → choice' = (lapShape .a bA sA g).strategy :=
  isStep_and_forced_of_forall_meanChoice (meanChoice_toA hlt)
    ⟨.lane .b ⟨0, by simp only [Side.size_b]; omega⟩ false 0, by
      rw [Shape.move_lane_of_exits rfl]
      exact hlt⟩

end ChangeOfRings

/-- After `3n + 3` steps the run is at the closed lap of `word (n + 1)` on the new ring, with the
private gates of `word n`. -/
theorem runStrategy_three_mul_add_three {n : ℕ} (hn : n < passages d) :
    runStrategy d (3 * n + 3) =
      (lapShape (activeSide (n + 1)) (word (n + 1)) 2 (.ofWord (word n))).strategy := by
  rw [show 3 * n + 3 = 3 * (n + 1) by ring, runStrategy_three_mul (by omega), baseGate_succ]
  rfl

/-- **The third step of every passage is forced**: after `3n + 2` steps, `n < 2^(d+1) - 1`, the
step is a mean step that sends every lane vertex and head of the old ring to its exit, and every
step leads to the strategy after `3n + 3` steps. -/
theorem isStep_runStrategy_three_mul_add_two (hd : d ≠ 0) {n : ℕ} (hn : n < passages d) :
    IsStep (weight d) (runStrategy d (3 * n + 2)) (passMean d n) (passBias' d n)
        (runStrategy d (3 * n + 3)) ∧
      ∀ choice', IsStep (weight d) (runStrategy d (3 * n + 2)) (passMean d n) (passBias' d n)
        choice' → choice' = runStrategy d (3 * n + 3) := by
  have hlt := baseMean_lt_succ hd hn
  rw [runStrategy_three_mul_add_three hn]
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · obtain ⟨h1, h2⟩ := lapMean_of_even (d := d) he
    rw [runStrategy_three_mul_add_two_of_even hn he, passMean, passBias', ite_eq_left he,
      ite_eq_left he, activeSide, ite_eq_right (by omega), word_succ_of_even he]
    exact isStep_toB hd (by rw [h1, h2]; exact hlt) _
  · obtain ⟨h1, h2⟩ := lapMean_of_odd (d := d) ho
    rw [runStrategy_three_mul_add_two_of_odd hn ho, passMean, passBias', ite_eq_right (by omega),
      ite_eq_right (by omega), activeSide, ite_eq_left (by omega)]
    exact isStep_toA hd (by rw [h1, h2]; exact hlt) _

end Maths.HowardGated
