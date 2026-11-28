/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.MinMaxBellman
public import Maths.Recursion.StrategyIteration

/-!
# Strategy iteration for Bellman operators

A strategy of the maximizer (`Maths.Transport.MaxStrategy`) picks, at every vertex, either the
lower data or one incoming edge.  Its strategy operator `Maths.Transport.maxStrategyBellman` is
the Bellman operator of the edge subgraph keeping the chosen edges, with the lower data where it
is chosen and `⊥` elsewhere; at each vertex it is the value of the chosen option.  Every strategy
operator lies below the Bellman operator, and the Bellman operator is their pointwise join.  On
chains with finitely many edges a tight strategy attains the join at any given family.

The value of a strategy above a family `x` (`Maths.Transport.maxStrategyValue`) is the least lax
majorant, in the strategy subgraph, of the strategy lower data joined with `x`.  When `x` is a
post-fixed point of the strategy operator it is the least fixed point of the strategy operator
above `x`.  Strategy iteration (`Maths.Transport.maxStrategyIterate`) alternates the choice of a
strategy tight at the current iterate with evaluation above the current iterate; it is
`Maths.StrategyIteration.iterate` for these operators.  Started at a post-fixed point of the
Bellman operator below the least lax majorant, for instance the lower data, its iterates are
fixed points of their strategy operators, increase, stay below the least lax majorant, and
dominate Kleene iteration.  A step leaves an iterate unchanged exactly when it is the least lax
majorant.  These facts use only monotone edge maps.

**Evaluation above the current iterate.**  The least fixed point of the operator of an improving
strategy may lie strictly below the current iterate
(`Maths.Transport.exists_maxStrategyValue_bot_lt`): a vertex with lower data `1` and a one-edge
closed walk doubling values has the strategy keeping the lower data, with least fixed point `1`,
and the strategy keeping the edge, which is tight and strictly improving at `1` but has least
fixed point `0`.  So the improvement lemma holds for the least fixed point above the current
iterate, not for the least fixed point outright.

**Termination.**  For concave transports on `[0, ∞]` whose real holonomies `h` satisfy
`0 < h 0`, or have no positive fixed point, each strategy operator has at most one finite fixed
point.  When the least lax majorant is finite, distinct iterates therefore have distinct
strategies, and strategy iteration reaches the least lax majorant after at most as many steps as
there are strategies (`Maths.Transport.IsConcaveOnFinite.maxStrategyIterate_eq_leastLaxMajorant`).
Under the same hypothesis a finite value of a strategy above a post-fixed point is the least
fixed point of its operator.

**Min-max operators.**  For the min-max Bellman operator a strategy of the maximizer fixes an
option at every maximizing vertex and keeps every edge into a minimizing vertex
(`Maths.Transport.maxStrategyMinMaxBellman`).  The resulting operators lie below the min-max
operator and agree with it at families where the strategy is tight at maximizing vertices.
Strategy iteration with evaluation above the current iterate has the same invariants, the same
optimality at termination, and, under the uniqueness hypothesis for concave min-max networks,
the same bound on the number of steps.

## Main definitions

* `Maths.Transport.MaxStrategy`: a strategy of the maximizer, an option at every vertex.
* `Maths.Transport.maxStrategyEdges` and `Maths.Transport.maxStrategyLower`: the edges and the
  lower data of the Bellman operator a strategy of the maximizer induces.
* `Maths.Transport.maxStrategyBellman` and `Maths.Transport.maxStrategyBellmanOrderHom`: the
  strategy operator.
* `Maths.Transport.IsTightMaxStrategy`: a strategy of the maximizer whose options attain the
  Bellman operator at a family.
* `Maths.Transport.maxStrategyValue`: the value of a strategy above a family.
* `Maths.Transport.maxStrategyIterate`: strategy iteration for the Bellman operator.
* `Maths.Transport.maxStrategyMinMaxEdges`, `Maths.Transport.maxStrategyMinMaxBellman`, and
  `Maths.Transport.maxStrategyMinMaxIterate`: the same for the min-max Bellman operator.

## Main results

* `Maths.Transport.maxStrategyBellman_apply`: a strategy operator is the value of the chosen
  option.
* `Maths.Transport.maxStrategyBellman_le_bellman` and
  `Maths.Transport.bellman_eq_iSup_maxStrategyBellman`: the Bellman operator is the pointwise
  join of the strategy operators.
* `Maths.Transport.exists_isTightMaxStrategy` and
  `Maths.Transport.maxStrategyBellman_eq_of_isTightMaxStrategy`: tight strategies exist on chains
  with finitely many edges and attain the Bellman operator.
* `Maths.Transport.maxStrategyValue_eq_lfpAbove`, `Maths.Transport.isLeast_maxStrategyValue`, and
  `Maths.Transport.maxStrategyValue_le`: the value above a post-fixed point is the least fixed
  point of the strategy operator above it, and lies below every pre-fixed point of the Bellman
  operator above it.
* `Maths.Transport.IsTightMaxStrategy.le_maxStrategyBellman`,
  `Maths.Transport.IsTightMaxStrategy.maxStrategyValue_eq_self_iff`, and
  `Maths.Transport.IsTightMaxStrategy.eq_leastLaxMajorant_of_maxStrategyValue_eq`: **strategy
  improvement and optimality at termination**.
* `Maths.Transport.exists_maxStrategyValue_bot_lt`: the least fixed point of an improving
  strategy operator can drop.
* `Maths.Transport.maxStrategyBellman_maxStrategyIterate_succ`,
  `Maths.Transport.monotone_maxStrategyIterate`,
  `Maths.Transport.bellman_le_maxStrategyIterate_succ`,
  `Maths.Transport.maxStrategyIterate_le_leastLaxMajorant`, and
  `Maths.Transport.maxStrategyIterate_succ_eq_iff`: the invariants of strategy iteration.
* `Maths.Transport.IsConcaveOnFinite.restrictEdges`,
  `Maths.Transport.IsConcaveOnFinite.eq_of_maxStrategyBellman_eq`,
  `Maths.Transport.IsConcaveOnFinite.maxStrategyValue_eq_maxStrategyValue_bot`, and
  `Maths.Transport.IsConcaveOnFinite.maxStrategyIterate_eq_leastLaxMajorant`: **termination**
  for concave networks.
* `Maths.Transport.maxStrategyMinMaxBellman_le_minMaxBellman`,
  `Maths.Transport.maxStrategyMinMaxBellman_eq_of_isTight`,
  `Maths.Transport.maxStrategyMinMaxIterate_succ_eq_iff`, and
  `Maths.Transport.IsConcaveOnFinite.maxStrategyMinMaxIterate_eq_lfp`: the min-max version.

## Implementation notes

A strategy of the maximizer has the same data as a strategy of the minimizer, and the value of
an option is `Maths.Transport.minOptionValue` with the lower data in place of the upper data.
The strategy operator is encoded as the Bellman operator of an edge subgraph, so the least lax
majorant, holonomy generation, and the uniqueness theorems apply to it without restatement.
Strategy iteration is stated for an arbitrary improvement rule `next`, required only to return
strategies tight at the current iterate; the rule that switches only at strictly improving
vertices is one such rule.

## References

* R. A. Howard, *Dynamic Programming and Markov Processes*, MIT Press, 1960.
* T. Gawlitza and H. Seidl, *Precise fixpoint computation through strategy iteration*, ESOP 2007,
  LNCS 4421, 300-315.
* J. Cochet-Terrasson, S. Gaubert and J. Gunawardena, *A constructive fixed point theorem for
  min-max functions*, Dynam. Stability Systems 14 (1999), 407-433.

## Tags

strategy iteration, policy iteration, max-strategy improvement, Howard's algorithm, Bellman
operator, least lax majorant, min-max function, concave map, max-coupled network
-/

@[expose] public section

noncomputable section

namespace Maths

universe uV uE uF

variable {V : Type uV} {E : Type uE}

namespace Transport

open Set ConcaveCrossing StrategyIteration
open scoped ENNReal

variable {G : EdgeGraph V E} {Fiber : V → Type uF} {T : Transport G Fiber}

/-! ### Strategies of the maximizer -/

variable (G) in
/-- A strategy of the maximizer: at every vertex either no edge, standing for the lower data, or
one incoming edge. -/
abbrev MaxStrategy : Type (max uV uE) := ∀ vertex : V, Option (IncomingAt (G := G) vertex)

/-- The edges kept by a strategy of the maximizer: the chosen edge into each vertex. -/
def maxStrategyEdges (strategy : MaxStrategy G) : Set E :=
  {edge | strategy (G.target edge) = some ⟨edge, rfl⟩}

section CompleteLattice

variable [∀ vertex : V, CompleteLattice (Fiber vertex)]

/-- The lower data of the Bellman operator induced by a strategy of the maximizer: the lower data
at vertices choosing it, and `⊥` at vertices choosing an edge. -/
def maxStrategyLower (lower : ∀ vertex, Fiber vertex) (strategy : MaxStrategy G)
    (vertex : V) : Fiber vertex :=
  (strategy vertex).elim (lower vertex) fun _ => ⊥

variable (T) in
/-- The Bellman operator induced by a strategy of the maximizer: the Bellman operator of the
edge subgraph `Maths.Transport.maxStrategyEdges` with lower data
`Maths.Transport.maxStrategyLower`. -/
def maxStrategyBellman (lower : ∀ vertex, Fiber vertex) (strategy : MaxStrategy G) :
    (∀ vertex, Fiber vertex) → ∀ vertex, Fiber vertex :=
  (T.restrictEdges (maxStrategyEdges strategy)).bellman (maxStrategyLower lower strategy)

variable (T) in
/-- A strategy of the maximizer is tight at a family when at every vertex its option attains the
Bellman operator. -/
def IsTightMaxStrategy (lower : ∀ vertex, Fiber vertex) (strategy : MaxStrategy G)
    (family : ∀ vertex, Fiber vertex) : Prop :=
  ∀ vertex, T.minOptionValue lower family vertex (strategy vertex) = T.bellman lower family vertex

variable (T) in
/-- The value of a strategy of the maximizer above a family `x`: the least lax majorant, in the
strategy subgraph, of the strategy lower data joined with `x`.  Above a post-fixed point of the
strategy operator it is the least fixed point of the strategy operator above `x`
(`Maths.Transport.isLeast_maxStrategyValue`). -/
def maxStrategyValue (lower : ∀ vertex, Fiber vertex) (strategy : MaxStrategy G)
    (family : ∀ vertex, Fiber vertex) : ∀ vertex, Fiber vertex :=
  (T.restrictEdges (maxStrategyEdges strategy)).leastLaxMajorant
    (maxStrategyLower lower strategy ⊔ family)

variable {lower : ∀ vertex, Fiber vertex} {vertex : V}

/-- At a vertex whose kept edges are exactly the edge chosen by a strategy of the maximizer, the
Bellman operator of the edge subgraph with the strategy lower data is the value of the chosen
option. -/
theorem bellman_restrictEdges_maxStrategyLower_of_forall {S : Set E}
    {strategy : MaxStrategy G}
    (hS : ∀ edge (hedge : G.target edge = vertex), edge ∈ S ↔ strategy vertex = some ⟨edge, hedge⟩)
    (family : ∀ vertex, Fiber vertex) :
    (T.restrictEdges S).bellman (maxStrategyLower lower strategy) family vertex =
      T.minOptionValue lower family vertex (strategy vertex) := by
  change maxStrategyLower lower strategy vertex ⊔
    (T.restrictEdges S).incomingSup family vertex = _
  rcases hchoice : strategy vertex with _ | ⟨chosen, hchosen⟩
  · have hbot : (T.restrictEdges S).incomingSup family vertex = ⊥ :=
      iSup_eq_bot.2 fun ⟨⟨edge, hmem⟩, hedge⟩ => by
        change G.target edge = vertex at hedge
        rw [hS edge hedge, hchoice] at hmem
        exact absurd hmem.symm (Option.some_ne_none _)
    simp [maxStrategyLower, hchoice, hbot, minOptionValue]
  · have hval : (T.restrictEdges S).incomingSup family vertex =
        fiberCast Fiber hchosen (T.edgeMap chosen (family (G.source chosen))) := by
      refine le_antisymm (iSup_le fun ⟨⟨edge, hmem⟩, hedge⟩ => ?_)
        (le_iSup_of_le ⟨⟨chosen, (hS chosen hchosen).2 hchoice⟩, hchosen⟩ le_rfl)
      change G.target edge = vertex at hedge
      rw [hS edge hedge, hchoice, Option.some_inj, Subtype.mk.injEq] at hmem
      subst hmem
      exact le_rfl
    simp [maxStrategyLower, hchoice, hval, minOptionValue]

/-- **A strategy operator is the value of the chosen option.** -/
theorem maxStrategyBellman_apply (strategy : MaxStrategy G) (family : ∀ vertex, Fiber vertex)
    (vertex : V) :
    T.maxStrategyBellman lower strategy family vertex =
      T.minOptionValue lower family vertex (strategy vertex) :=
  bellman_restrictEdges_maxStrategyLower_of_forall
    (fun edge hedge => by subst hedge; exact Iff.rfl) family

/-- The value of every option lies below the Bellman operator. -/
theorem minOptionValue_le_bellman (family : ∀ vertex, Fiber vertex) (vertex : V)
    (option : Option (IncomingAt (G := G) vertex)) :
    T.minOptionValue lower family vertex option ≤ T.bellman lower family vertex := by
  change _ ≤ lower vertex ⊔ T.incomingSup family vertex
  rcases option with _ | ⟨edge, hedge⟩
  · exact le_sup_left
  · subst hedge
    exact le_sup_of_le_right (edgeMap_le_incomingSup family edge)

/-- **Every strategy operator lies below the Bellman operator.** -/
theorem maxStrategyBellman_le_bellman (strategy : MaxStrategy G)
    (family : ∀ vertex, Fiber vertex) :
    T.maxStrategyBellman lower strategy family ≤ T.bellman lower family := fun vertex => by
  rw [maxStrategyBellman_apply]
  exact minOptionValue_le_bellman family vertex _

/-- **The Bellman operator is the pointwise join of the strategy operators.** -/
theorem bellman_eq_iSup_maxStrategyBellman (lower family : ∀ vertex, Fiber vertex) :
    T.bellman lower family = ⨆ strategy : MaxStrategy G, T.maxStrategyBellman lower strategy family
    := by
  classical
  refine le_antisymm (fun vertex => ?_)
    (iSup_le fun strategy => maxStrategyBellman_le_bellman strategy family)
  rw [iSup_apply]
  change lower vertex ⊔ (⨆ edge : IncomingAt (G := G) vertex,
    fiberCast Fiber edge.property (T.edgeMap edge.1 (family (G.source edge.1)))) ≤ _
  refine sup_le (le_iSup_of_le (fun _ => none) ?_) (iSup_le fun edge => ?_)
  · rw [maxStrategyBellman_apply]
    exact le_rfl
  · refine le_iSup_of_le (Function.update (fun _ => none) vertex (some edge)) ?_
    rw [maxStrategyBellman_apply, Function.update_self]
    exact le_rfl

/-- The operator of a strategy tight at a family agrees with the Bellman operator there. -/
theorem maxStrategyBellman_eq_of_isTightMaxStrategy {strategy : MaxStrategy G}
    {family : ∀ vertex, Fiber vertex} (hstrategy : T.IsTightMaxStrategy lower strategy family) :
    T.maxStrategyBellman lower strategy family = T.bellman lower family :=
  funext fun vertex => (maxStrategyBellman_apply strategy family vertex).trans (hstrategy vertex)

/-- The strategy operator of a transport with monotone edge maps, as an order homomorphism. -/
def maxStrategyBellmanOrderHom (hmono : T.IsMonotone) (lower : ∀ vertex, Fiber vertex)
    (strategy : MaxStrategy G) : (∀ vertex, Fiber vertex) →o (∀ vertex, Fiber vertex) :=
  bellmanOrderHom (T := T.restrictEdges (maxStrategyEdges strategy)) (fun edge => hmono edge.1)
    (maxStrategyLower lower strategy)

/-! ### The value of a strategy above a family -/

/-- The value above `⊥` is the least lax majorant of the strategy lower data in the strategy
subgraph, the least fixed point of the strategy operator. -/
theorem maxStrategyValue_bot (strategy : MaxStrategy G) :
    T.maxStrategyValue lower strategy ⊥ =
      (T.restrictEdges (maxStrategyEdges strategy)).leastLaxMajorant
        (maxStrategyLower lower strategy) := by
  rw [maxStrategyValue, sup_bot_eq]

/-- The value of a strategy above a family is the least fixed point of the strategy operator
above it, in the sense of `Maths.StrategyIteration.lfpAbove`. -/
theorem maxStrategyValue_eq_lfpAbove (hmono : T.IsMonotone) (strategy : MaxStrategy G)
    (family : ∀ vertex, Fiber vertex) :
    T.maxStrategyValue lower strategy family =
      lfpAbove (T.maxStrategyBellmanOrderHom hmono lower strategy) family := by
  rw [maxStrategyValue, leastLaxMajorant_eq_lfp (fun edge => hmono edge.1)]
  refine congrArg OrderHom.lfp (OrderHom.ext _ _ (funext fun other => funext fun vertex => ?_))
  change (maxStrategyLower lower strategy vertex ⊔ family vertex) ⊔ _ =
    family vertex ⊔ (maxStrategyLower lower strategy vertex ⊔ _)
  rw [sup_comm (maxStrategyLower lower strategy vertex), sup_assoc]

/-- The value of a strategy above a family lies above it. -/
theorem le_maxStrategyValue (strategy : MaxStrategy G) (family : ∀ vertex, Fiber vertex) :
    family ≤ T.maxStrategyValue lower strategy family :=
  le_sup_right.trans (le_leastLaxMajorant _)

/-- The value of a strategy above a family dominates the strategy operator at that family; in
particular it is strictly larger than the family wherever the strategy operator is. -/
theorem maxStrategyBellman_le_maxStrategyValue (hmono : T.IsMonotone) (strategy : MaxStrategy G)
    (family : ∀ vertex, Fiber vertex) :
    T.maxStrategyBellman lower strategy family ≤ T.maxStrategyValue lower strategy family := by
  rw [maxStrategyValue_eq_lfpAbove hmono]
  exact map_le_lfpAbove (f := T.maxStrategyBellmanOrderHom hmono lower strategy)

/-- Above a post-fixed point of the strategy operator, the value of the strategy is a fixed point
of the strategy operator. -/
theorem maxStrategyBellman_maxStrategyValue (hmono : T.IsMonotone) {strategy : MaxStrategy G}
    {family : ∀ vertex, Fiber vertex}
    (hfamily : family ≤ T.maxStrategyBellman lower strategy family) :
    T.maxStrategyBellman lower strategy (T.maxStrategyValue lower strategy family) =
      T.maxStrategyValue lower strategy family := by
  rw [maxStrategyValue_eq_lfpAbove hmono]
  exact map_lfpAbove (f := T.maxStrategyBellmanOrderHom hmono lower strategy) hfamily

/-- Above a post-fixed point of the strategy operator, the value of the strategy is the least
fixed point of the strategy operator above it. -/
theorem isLeast_maxStrategyValue (hmono : T.IsMonotone) {strategy : MaxStrategy G}
    {family : ∀ vertex, Fiber vertex}
    (hfamily : family ≤ T.maxStrategyBellman lower strategy family) :
    IsLeast {other | family ≤ other ∧ T.maxStrategyBellman lower strategy other = other}
      (T.maxStrategyValue lower strategy family) := by
  rw [maxStrategyValue_eq_lfpAbove hmono]
  exact isLeast_lfpAbove (f := T.maxStrategyBellmanOrderHom hmono lower strategy) hfamily

/-- The value of a strategy above a family lies below every pre-fixed point of the strategy
operator above the family. -/
theorem maxStrategyValue_le_of_maxStrategyBellman_le {strategy : MaxStrategy G}
    {family other : ∀ vertex, Fiber vertex} (hle : family ≤ other)
    (hother : T.maxStrategyBellman lower strategy other ≤ other) :
    T.maxStrategyValue lower strategy family ≤ other :=
  have h := bellman_le_iff.1 hother
  leastLaxMajorant_le (sup_le h.1 hle) h.2

/-- The value of a strategy above a family lies below every pre-fixed point of the Bellman
operator above the family. -/
theorem maxStrategyValue_le {strategy : MaxStrategy G} {family other : ∀ vertex, Fiber vertex}
    (hle : family ≤ other) (hother : T.bellman lower other ≤ other) :
    T.maxStrategyValue lower strategy family ≤ other :=
  maxStrategyValue_le_of_maxStrategyBellman_le hle
    ((maxStrategyBellman_le_bellman strategy other).trans hother)

/-- Below the least lax majorant of the lower data, the value of every strategy stays below the
least lax majorant. -/
theorem maxStrategyValue_le_leastLaxMajorant (hmono : T.IsMonotone) (strategy : MaxStrategy G)
    {family : ∀ vertex, Fiber vertex} (hfamily : family ≤ T.leastLaxMajorant lower) :
    T.maxStrategyValue lower strategy family ≤ T.leastLaxMajorant lower :=
  maxStrategyValue_le hfamily (bellman_leastLaxMajorant hmono lower).le

/-! ### Strategy improvement -/

/-- **Strategy improvement.**  At a post-fixed point of the Bellman operator, for instance a
fixed point of some strategy operator, every tight strategy is improving: the family is a
post-fixed point of its operator. -/
theorem IsTightMaxStrategy.le_maxStrategyBellman {strategy : MaxStrategy G}
    {family : ∀ vertex, Fiber vertex} (hstrategy : T.IsTightMaxStrategy lower strategy family)
    (hfamily : family ≤ T.bellman lower family) :
    family ≤ T.maxStrategyBellman lower strategy family :=
  (maxStrategyBellman_eq_of_isTightMaxStrategy hstrategy).symm ▸ hfamily

/-- **No improvement means a fixed point.**  At a post-fixed point of the Bellman operator, the
value above it of a tight strategy is the family itself exactly when the family is a fixed point
of the Bellman operator. -/
theorem IsTightMaxStrategy.maxStrategyValue_eq_self_iff (hmono : T.IsMonotone)
    {strategy : MaxStrategy G} {family : ∀ vertex, Fiber vertex}
    (hstrategy : T.IsTightMaxStrategy lower strategy family)
    (hfamily : family ≤ T.bellman lower family) :
    T.maxStrategyValue lower strategy family = family ↔ T.bellman lower family = family := by
  rw [maxStrategyValue_eq_lfpAbove hmono, lfpAbove_eq_self_iff
    (hstrategy.le_maxStrategyBellman hfamily)]
  exact Iff.of_eq (congrArg (· = family) (maxStrategyBellman_eq_of_isTightMaxStrategy hstrategy))

/-- **Optimality at termination.**  Let `family` be a post-fixed point of the Bellman operator
below the least lax majorant of the lower data.  If the value above it of a tight strategy is
the family itself, the family is the least lax majorant. -/
theorem IsTightMaxStrategy.eq_leastLaxMajorant_of_maxStrategyValue_eq (hmono : T.IsMonotone)
    {strategy : MaxStrategy G} {family : ∀ vertex, Fiber vertex}
    (hstrategy : T.IsTightMaxStrategy lower strategy family)
    (hfamily : family ≤ T.bellman lower family) (hle : family ≤ T.leastLaxMajorant lower)
    (heq : T.maxStrategyValue lower strategy family = family) :
    family = T.leastLaxMajorant lower := by
  have hfix := (hstrategy.maxStrategyValue_eq_self_iff hmono hfamily).1 heq
  obtain ⟨hlower, hlax⟩ := bellman_le_iff.1 hfix.le
  exact le_antisymm hle (leastLaxMajorant_le hlower hlax)

/-! ### Strategy iteration -/

variable (T) in
/-- Strategy iteration for the Bellman operator: `Maths.StrategyIteration.iterate` for the
strategy operators, with improvement rule `next`. -/
def maxStrategyIterate (hmono : T.IsMonotone) (lower : ∀ vertex, Fiber vertex)
    (next : MaxStrategy G → (∀ vertex, Fiber vertex) → MaxStrategy G)
    (start : MaxStrategy G × ∀ vertex, Fiber vertex) :
    ℕ → MaxStrategy G × ∀ vertex, Fiber vertex :=
  iterate (fun strategy => T.maxStrategyBellmanOrderHom hmono lower strategy) next start

variable {next : MaxStrategy G → (∀ vertex, Fiber vertex) → MaxStrategy G}
  {start : MaxStrategy G × ∀ vertex, Fiber vertex}

/-- One step of strategy iteration: improvement by `next`, then the value of the new strategy
above the current iterate. -/
theorem maxStrategyIterate_succ (hmono : T.IsMonotone) (k : ℕ) :
    T.maxStrategyIterate hmono lower next start (k + 1) =
      (next (T.maxStrategyIterate hmono lower next start k).1
          (T.maxStrategyIterate hmono lower next start k).2,
        T.maxStrategyValue lower
          (next (T.maxStrategyIterate hmono lower next start k).1
            (T.maxStrategyIterate hmono lower next start k).2)
          (T.maxStrategyIterate hmono lower next start k).2) := by
  rw [maxStrategyIterate, iterate_succ, maxStrategyValue_eq_lfpAbove hmono]

/-- The order-theoretic hypothesis of `Maths.StrategyIteration` for tight improvement rules. -/
theorem maxStrategyBellmanOrderHom_next (hmono : T.IsMonotone)
    (hnext : ∀ strategy family, T.IsTightMaxStrategy lower (next strategy family) family)
    (strategy : MaxStrategy G) (family : ∀ vertex, Fiber vertex) :
    T.maxStrategyBellmanOrderHom hmono lower (next strategy family) family =
      bellmanOrderHom hmono lower family :=
  maxStrategyBellman_eq_of_isTightMaxStrategy (hnext strategy family)

/-- Every iterate after the first is a fixed point of its strategy operator. -/
theorem maxStrategyBellman_maxStrategyIterate_succ (hmono : T.IsMonotone)
    (hnext : ∀ strategy family, T.IsTightMaxStrategy lower (next strategy family) family)
    (hstart : start.2 ≤ T.bellman lower start.2) (k : ℕ) :
    T.maxStrategyBellman lower (T.maxStrategyIterate hmono lower next start (k + 1)).1
        (T.maxStrategyIterate hmono lower next start (k + 1)).2 =
      (T.maxStrategyIterate hmono lower next start (k + 1)).2 :=
  map_iterate_succ (F := bellmanOrderHom hmono lower)
    (fun strategy family => maxStrategyBellman_le_bellman strategy family)
    (maxStrategyBellmanOrderHom_next hmono hnext) hstart k

/-- The iterates of strategy iteration increase. -/
theorem monotone_maxStrategyIterate (hmono : T.IsMonotone) :
    Monotone fun k => (T.maxStrategyIterate hmono lower next start k).2 :=
  monotone_iterate

/-- Each step of strategy iteration dominates one step of Kleene iteration. -/
theorem bellman_le_maxStrategyIterate_succ (hmono : T.IsMonotone)
    (hnext : ∀ strategy family, T.IsTightMaxStrategy lower (next strategy family) family)
    (k : ℕ) :
    T.bellman lower (T.maxStrategyIterate hmono lower next start k).2 ≤
      (T.maxStrategyIterate hmono lower next start (k + 1)).2 :=
  map_le_iterate_succ (F := bellmanOrderHom hmono lower)
    (maxStrategyBellmanOrderHom_next hmono hnext) k

/-- Started below the least lax majorant, the iterates of strategy iteration stay below it. -/
theorem maxStrategyIterate_le_leastLaxMajorant (hmono : T.IsMonotone)
    (hstart' : start.2 ≤ T.leastLaxMajorant lower) (k : ℕ) :
    (T.maxStrategyIterate hmono lower next start k).2 ≤ T.leastLaxMajorant lower :=
  iterate_le (F := bellmanOrderHom hmono lower)
    (fun strategy family => maxStrategyBellman_le_bellman strategy family)
    (bellman_leastLaxMajorant hmono lower).le hstart' k

/-- **Optimality at termination.**  Started at a post-fixed point of the Bellman operator below
the least lax majorant, a step of strategy iteration leaves an iterate unchanged exactly when the
iterate is the least lax majorant. -/
theorem maxStrategyIterate_succ_eq_iff (hmono : T.IsMonotone)
    (hnext : ∀ strategy family, T.IsTightMaxStrategy lower (next strategy family) family)
    (hstart : start.2 ≤ T.bellman lower start.2) (hstart' : start.2 ≤ T.leastLaxMajorant lower)
    (k : ℕ) :
    (T.maxStrategyIterate hmono lower next start (k + 1)).2 =
        (T.maxStrategyIterate hmono lower next start k).2 ↔
      (T.maxStrategyIterate hmono lower next start k).2 = T.leastLaxMajorant lower := by
  rw [leastLaxMajorant_eq_lfp hmono] at hstart' ⊢
  exact iterate_succ_eq_iff_eq_lfp (F := bellmanOrderHom hmono lower)
    (fun strategy family => maxStrategyBellman_le_bellman strategy family)
    (maxStrategyBellmanOrderHom_next hmono hnext) hstart hstart' k

end CompleteLattice

section CompleteLinearOrder

variable [∀ vertex : V, CompleteLinearOrder (Fiber vertex)] {lower : ∀ vertex, Fiber vertex}

/-- On chains with finitely many edges, the Bellman operator at a vertex is attained by an
option. -/
theorem exists_minOptionValue_eq_bellman [Finite E] (lower family : ∀ vertex, Fiber vertex)
    (vertex : V) :
    ∃ option, T.minOptionValue lower family vertex option = T.bellman lower family vertex := by
  change ∃ option, _ = lower vertex ⊔ T.incomingSup family vertex
  cases isEmpty_or_nonempty (IncomingAt (G := G) vertex) with
  | inl hempty =>
      have hbot : T.incomingSup family vertex = ⊥ := iSup_of_empty _
      exact ⟨none, by simp [minOptionValue, hbot]⟩
  | inr hne =>
      obtain ⟨edge, hedge⟩ := exists_edgeMap_eq_incomingSup (T := T) family vertex
      rcases le_total (lower vertex) (T.incomingSup family vertex) with hle | hle
      · exact ⟨some edge, hedge.trans (sup_eq_right.2 hle).symm⟩
      · exact ⟨none, (sup_eq_left.2 hle).symm⟩

variable (T) in
/-- On chains with finitely many edges, every family admits a strategy of the maximizer tight at
it. -/
theorem exists_isTightMaxStrategy [Finite E] (lower family : ∀ vertex, Fiber vertex) :
    ∃ strategy : MaxStrategy G, T.IsTightMaxStrategy lower strategy family := by
  choose strategy hstrategy using T.exists_minOptionValue_eq_bellman lower family
  exact ⟨strategy, hstrategy⟩

end CompleteLinearOrder

/-! ### Counterexample: the least fixed point of an improving strategy can drop -/

/-- **Evaluation must be above the current iterate.**  There is a monotone transport with one
vertex, lower data `1`, and a one-edge closed walk doubling values, with two strategies: the
first keeps the lower data and has least fixed point `x = 1`; the second keeps the edge, is tight
at `x` and strictly improving there, yet the least fixed point of its operator lies strictly
below `x`.  The value of the second strategy above `x` is not below `x`
(`Maths.Transport.le_maxStrategyValue`). -/
theorem exists_maxStrategyValue_bot_lt :
    ∃ (G : EdgeGraph Unit Unit) (T : Transport G fun _ => ℝ≥0∞) (lower : Unit → ℝ≥0∞)
      (strategy other : MaxStrategy G), T.IsMonotone ∧
      T.IsTightMaxStrategy lower other (T.maxStrategyValue lower strategy ⊥) ∧
      T.maxStrategyValue lower strategy ⊥ <
        T.maxStrategyBellman lower other (T.maxStrategyValue lower strategy ⊥) ∧
      T.maxStrategyValue lower other ⊥ < T.maxStrategyValue lower strategy ⊥ := by
  let G : EdgeGraph Unit Unit := ⟨fun _ => (), fun _ => ()⟩
  let T : Transport G fun _ => ℝ≥0∞ := ⟨fun _ x => 2 * x⟩
  let strategy : MaxStrategy G := fun _ => none
  let other : MaxStrategy G := fun _ => some ⟨(), rfl⟩
  have hmono : T.IsMonotone := fun _ _ _ hle => mul_le_mul' le_rfl hle
  have hsup : ∀ family : Unit → ℝ≥0∞, T.incomingSup family () = 2 * family () := fun family =>
    le_antisymm (iSup_le fun ⟨(), _⟩ => le_rfl) (edgeMap_le_incomingSup (T := T) family ())
  have hstrategy : ∀ family : Unit → ℝ≥0∞, T.maxStrategyBellman 1 strategy family = 1 :=
    fun family => funext fun vertex => maxStrategyBellman_apply strategy family vertex
  have hother : ∀ family : Unit → ℝ≥0∞,
      T.maxStrategyBellman 1 other family = fun _ => 2 * family () :=
    fun family => funext fun vertex => maxStrategyBellman_apply other family vertex
  have hvalue : T.maxStrategyValue 1 strategy ⊥ = 1 :=
    le_antisymm (maxStrategyValue_le_of_maxStrategyBellman_le bot_le (hstrategy 1).le)
      ((hstrategy _).symm.trans_le (maxStrategyBellman_le_maxStrategyValue hmono strategy ⊥))
  have hzero : T.maxStrategyValue 1 other ⊥ ≤ 0 :=
    maxStrategyValue_le_of_maxStrategyBellman_le bot_le (by rw [hother]; intro; simp)
  refine ⟨G, T, 1, strategy, other, hmono, fun vertex => ?_, ?_, ?_⟩
  · rw [hvalue]
    change 2 * (1 : ℝ≥0∞) = (1 : ℝ≥0∞) ⊔ T.incomingSup 1 ()
    rw [hsup]
    exact (sup_eq_right.2 (by norm_num)).symm
  · rw [hvalue, hother, Pi.lt_def]
    refine ⟨fun _ => ?_, (), ?_⟩ <;> norm_num
  · rw [hvalue, Pi.lt_def]
    exact ⟨hzero.trans zero_le_one, (), (hzero ()).trans_lt zero_lt_one⟩

/-! ### Termination for concave networks -/

namespace IsConcaveOnFinite

variable {T : Transport G fun _ : V => ℝ≥0∞} {R : Transport G fun _ : V => ℝ}
variable {lower : ∀ _ : V, ℝ≥0∞}

/-- Restricting to an edge subgraph preserves concavity on finite values. -/
theorem restrictEdges (hT : IsConcaveOnFinite T R) (S : Set E) :
    IsConcaveOnFinite (T.restrictEdges S) (R.restrictEdges S) :=
  ⟨fun edge => hT.isConcaveMonotoneSelfMap edge.1, fun edge _ hx => hT.edgeMap_ofReal edge.1 hx⟩

/-- **Uniqueness for strategy operators.**  If the real holonomy `h` of every nonempty closed
walk has `0 < h 0`, or has no positive fixed point, then two finite fixed points of the operator
of a strategy of the maximizer coincide. -/
theorem eq_of_maxStrategyBellman_eq [Finite E] (hmono : T.IsMonotone)
    (hT : IsConcaveOnFinite T R)
    (hcycle : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      0 < R.holonomy cycle 0 ∨ ∀ p : ℝ, 0 < p → R.holonomy cycle p ≠ p)
    (strategy : MaxStrategy G) {y w : ∀ _ : V, ℝ≥0∞}
    (hy : T.maxStrategyBellman lower strategy y = y) (hyfin : ∀ vertex, y vertex ≠ ∞)
    (hw : T.maxStrategyBellman lower strategy w = w) (hwfin : ∀ vertex, w vertex ≠ ∞) :
    y = w :=
  (hT.restrictEdges _).eq_of_bellman_eq (fun edge => hmono edge.1)
    (fun base cycle hpos => by
      simp only [holonomy, walkMap_restrictEdges]
      exact hcycle base cycle.ofRestrictEdges (by rwa [EdgeGraph.Walk.length_ofRestrictEdges]))
    hy hyfin hw hwfin

/-- Under the hypothesis of `Maths.Transport.IsConcaveOnFinite.eq_of_maxStrategyBellman_eq`, a
finite value of a strategy above a post-fixed point of its operator is the least fixed point of
its operator. -/
theorem maxStrategyValue_eq_maxStrategyValue_bot [Finite E] (hmono : T.IsMonotone)
    (hT : IsConcaveOnFinite T R)
    (hcycle : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      0 < R.holonomy cycle 0 ∨ ∀ p : ℝ, 0 < p → R.holonomy cycle p ≠ p)
    {strategy : MaxStrategy G} {family : ∀ _ : V, ℝ≥0∞}
    (hfamily : family ≤ T.maxStrategyBellman lower strategy family)
    (hfin : ∀ vertex, T.maxStrategyValue lower strategy family vertex ≠ ∞) :
    T.maxStrategyValue lower strategy family = T.maxStrategyValue lower strategy ⊥ := by
  have hfix := maxStrategyBellman_maxStrategyValue hmono hfamily
  have hfixbot := maxStrategyBellman_maxStrategyValue (lower := lower) (strategy := strategy)
    (family := ⊥) hmono bot_le
  have hle : T.maxStrategyValue lower strategy ⊥ ≤ T.maxStrategyValue lower strategy family :=
    maxStrategyValue_le_of_maxStrategyBellman_le bot_le hfix.le
  exact hT.eq_of_maxStrategyBellman_eq hmono hcycle strategy hfix hfin hfixbot
    fun vertex => ne_top_of_le_ne_top (hfin vertex) (hle vertex)

/-- **Termination of strategy iteration for concave networks.**  With finitely many vertices and
edges, suppose the real holonomy `h` of every nonempty closed walk has `0 < h 0`, or has no
positive fixed point, and the least lax majorant of the lower data is finite.  Started at a
post-fixed point of the Bellman operator below the least lax majorant, with tight improvement,
strategy iteration reaches the least lax majorant after at most as many steps as there are
strategies of the maximizer. -/
theorem maxStrategyIterate_eq_leastLaxMajorant [Finite V] [Finite E] (hmono : T.IsMonotone)
    (hT : IsConcaveOnFinite T R)
    (hcycle : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      0 < R.holonomy cycle 0 ∨ ∀ p : ℝ, 0 < p → R.holonomy cycle p ≠ p)
    (hfin : ∀ vertex, T.leastLaxMajorant lower vertex ≠ ∞)
    {next : MaxStrategy G → (∀ _ : V, ℝ≥0∞) → MaxStrategy G}
    (hnext : ∀ strategy family, T.IsTightMaxStrategy lower (next strategy family) family)
    {start : MaxStrategy G × ∀ _ : V, ℝ≥0∞} (hstart : start.2 ≤ T.bellman lower start.2)
    (hstart' : start.2 ≤ T.leastLaxMajorant lower) {n : ℕ}
    (hn : Nat.card (MaxStrategy G) ≤ n) :
    (T.maxStrategyIterate hmono lower next start n).2 = T.leastLaxMajorant lower := by
  rw [leastLaxMajorant_eq_lfp hmono] at hstart' hfin ⊢
  refine iterate_eq_lfp_of_card_le (F := bellmanOrderHom hmono lower)
    (fun strategy family => maxStrategyBellman_le_bellman strategy family)
    (maxStrategyBellmanOrderHom_next hmono hnext) hstart hstart'
    (fun strategy y w hy hw hyle hwle => ?_) hn
  exact hT.eq_of_maxStrategyBellman_eq hmono hcycle strategy hy
    (fun vertex => ne_top_of_le_ne_top (hfin vertex) (hyle vertex)) hw
    (fun vertex => ne_top_of_le_ne_top (hfin vertex) (hwle vertex))

end IsConcaveOnFinite

/-! ### Strategies of the maximizer for min-max operators -/

/-- The edges kept by a strategy of the maximizer in a min-max network: every edge into a
minimizing vertex, and the chosen edge into each maximizing vertex. -/
def maxStrategyMinMaxEdges (isMax : V → Prop) (strategy : MaxStrategy G) : Set E :=
  {edge | ¬isMax (G.target edge) ∨ strategy (G.target edge) = some ⟨edge, rfl⟩}

section MinMaxCompleteLattice

variable [∀ vertex : V, CompleteLattice (Fiber vertex)]

variable (T) in
/-- The min-max operator induced by a strategy of the maximizer: the min-max Bellman operator of
the edge subgraph `Maths.Transport.maxStrategyMinMaxEdges`, with lower data
`Maths.Transport.maxStrategyLower`. -/
def maxStrategyMinMaxBellman (isMax : V → Prop) (lower upper : ∀ vertex, Fiber vertex)
    (strategy : MaxStrategy G) : (∀ vertex, Fiber vertex) → ∀ vertex, Fiber vertex :=
  (T.restrictEdges (maxStrategyMinMaxEdges isMax strategy)).minMaxBellman isMax
    (maxStrategyLower lower strategy) upper

variable {isMax : V → Prop} {lower upper : ∀ vertex, Fiber vertex} {vertex : V}

/-- At a maximizing vertex the min-max operator of a strategy of the maximizer is the value of
the chosen option. -/
theorem maxStrategyMinMaxBellman_of_isMax (strategy : MaxStrategy G) (hvertex : isMax vertex)
    (family : ∀ vertex, Fiber vertex) :
    T.maxStrategyMinMaxBellman isMax lower upper strategy family vertex =
      T.minOptionValue lower family vertex (strategy vertex) := by
  rw [maxStrategyMinMaxBellman, minMaxBellman_of_isMax hvertex]
  exact bellman_restrictEdges_maxStrategyLower_of_forall (fun edge hedge => by
    subst hedge
    exact ⟨fun h => h.resolve_left (not_not.2 hvertex), Or.inr⟩) family

/-- At a minimizing vertex the min-max operator of a strategy of the maximizer is the min-max
operator. -/
theorem maxStrategyMinMaxBellman_of_not_isMax (strategy : MaxStrategy G)
    (hvertex : ¬isMax vertex) (family : ∀ vertex, Fiber vertex) :
    T.maxStrategyMinMaxBellman isMax lower upper strategy family vertex =
      T.minMaxBellman isMax lower upper family vertex := by
  rw [maxStrategyMinMaxBellman, minMaxBellman_of_not_isMax hvertex,
    minMaxBellman_of_not_isMax hvertex]
  refine congrArg (upper vertex ⊓ ·) (le_antisymm (le_iInf fun ⟨edge, hedge⟩ => ?_)
    (le_iInf fun ⟨⟨edge, hmem⟩, hedge⟩ => ?_))
  · subst hedge
    exact incomingInf_le_edgeMap (T := T.restrictEdges _) family ⟨edge, Or.inl hvertex⟩
  · change G.target edge = vertex at hedge
    subst hedge
    exact incomingInf_le_edgeMap (T := T) family edge

/-- **The min-max operator of a strategy of the maximizer lies below the min-max operator.** -/
theorem maxStrategyMinMaxBellman_le_minMaxBellman (strategy : MaxStrategy G)
    (family : ∀ vertex, Fiber vertex) :
    T.maxStrategyMinMaxBellman isMax lower upper strategy family ≤
      T.minMaxBellman isMax lower upper family := fun vertex => by
  by_cases hvertex : isMax vertex
  · rw [maxStrategyMinMaxBellman_of_isMax strategy hvertex, minMaxBellman_of_isMax hvertex]
    exact minOptionValue_le_bellman family vertex _
  · rw [maxStrategyMinMaxBellman_of_not_isMax strategy hvertex]

/-- A strategy of the maximizer whose options attain the Bellman operator at the maximizing
vertices has a min-max operator agreeing with the min-max operator at that family. -/
theorem maxStrategyMinMaxBellman_eq_of_isTight {strategy : MaxStrategy G}
    {family : ∀ vertex, Fiber vertex}
    (hstrategy : ∀ vertex, isMax vertex →
      T.minOptionValue lower family vertex (strategy vertex) = T.bellman lower family vertex) :
    T.maxStrategyMinMaxBellman isMax lower upper strategy family =
      T.minMaxBellman isMax lower upper family := funext fun vertex => by
  by_cases hvertex : isMax vertex
  · rw [maxStrategyMinMaxBellman_of_isMax strategy hvertex, minMaxBellman_of_isMax hvertex]
    exact hstrategy vertex hvertex
  · exact maxStrategyMinMaxBellman_of_not_isMax strategy hvertex family

variable (T) in
/-- The min-max operator of a strategy of the maximizer of a transport with monotone edge maps,
as an order homomorphism. -/
def maxStrategyMinMaxBellmanOrderHom (hmono : T.IsMonotone) (isMax : V → Prop)
    (lower upper : ∀ vertex, Fiber vertex) (strategy : MaxStrategy G) :
    (∀ vertex, Fiber vertex) →o (∀ vertex, Fiber vertex) :=
  minMaxBellmanOrderHom (T := T.restrictEdges (maxStrategyMinMaxEdges isMax strategy))
    (fun edge => hmono edge.1) isMax (maxStrategyLower lower strategy) upper

variable (T) in
/-- Strategy iteration for the min-max Bellman operator: `Maths.StrategyIteration.iterate` for the
min-max operators of the strategies of the maximizer, with improvement rule `next`.  Each
evaluation is the least fixed point, above the current iterate, of the min-max operator of the
new strategy. -/
def maxStrategyMinMaxIterate (hmono : T.IsMonotone) (isMax : V → Prop)
    (lower upper : ∀ vertex, Fiber vertex)
    (next : MaxStrategy G → (∀ vertex, Fiber vertex) → MaxStrategy G)
    (start : MaxStrategy G × ∀ vertex, Fiber vertex) :
    ℕ → MaxStrategy G × ∀ vertex, Fiber vertex :=
  iterate (T.maxStrategyMinMaxBellmanOrderHom hmono isMax lower upper) next start

variable {next : MaxStrategy G → (∀ vertex, Fiber vertex) → MaxStrategy G}
  {start : MaxStrategy G × ∀ vertex, Fiber vertex}

/-- Every iterate after the first is a fixed point of the min-max operator of its strategy. -/
theorem maxStrategyMinMaxBellman_maxStrategyMinMaxIterate_succ (hmono : T.IsMonotone)
    (hnext : ∀ strategy family vertex, isMax vertex →
      T.minOptionValue lower family vertex (next strategy family vertex) =
        T.bellman lower family vertex)
    (hstart : start.2 ≤ T.minMaxBellman isMax lower upper start.2) (k : ℕ) :
    T.maxStrategyMinMaxBellman isMax lower upper
        (T.maxStrategyMinMaxIterate hmono isMax lower upper next start (k + 1)).1
        (T.maxStrategyMinMaxIterate hmono isMax lower upper next start (k + 1)).2 =
      (T.maxStrategyMinMaxIterate hmono isMax lower upper next start (k + 1)).2 :=
  map_iterate_succ (f := T.maxStrategyMinMaxBellmanOrderHom hmono isMax lower upper)
    (F := minMaxBellmanOrderHom hmono isMax lower upper)
    (fun strategy family => maxStrategyMinMaxBellman_le_minMaxBellman strategy family)
    (fun strategy family => maxStrategyMinMaxBellman_eq_of_isTight (hnext strategy family))
    hstart k

/-- Started below the least fixed point of the min-max operator, the iterates stay below it. -/
theorem maxStrategyMinMaxIterate_le_lfp (hmono : T.IsMonotone)
    (hstart' : start.2 ≤ OrderHom.lfp (minMaxBellmanOrderHom hmono isMax lower upper)) (k : ℕ) :
    (T.maxStrategyMinMaxIterate hmono isMax lower upper next start k).2 ≤
      OrderHom.lfp (minMaxBellmanOrderHom hmono isMax lower upper) :=
  iterate_le_lfp (f := T.maxStrategyMinMaxBellmanOrderHom hmono isMax lower upper)
    (fun strategy family => maxStrategyMinMaxBellman_le_minMaxBellman strategy family)
    hstart' k

/-- **Optimality at termination for min-max operators.**  Started at a post-fixed point of the
min-max operator below its least fixed point, with improvement rules tight at maximizing
vertices, a step of strategy iteration leaves an iterate unchanged exactly when the iterate is
the least fixed point of the min-max operator. -/
theorem maxStrategyMinMaxIterate_succ_eq_iff (hmono : T.IsMonotone)
    (hnext : ∀ strategy family vertex, isMax vertex →
      T.minOptionValue lower family vertex (next strategy family vertex) =
        T.bellman lower family vertex)
    (hstart : start.2 ≤ T.minMaxBellman isMax lower upper start.2)
    (hstart' : start.2 ≤ OrderHom.lfp (minMaxBellmanOrderHom hmono isMax lower upper)) (k : ℕ) :
    (T.maxStrategyMinMaxIterate hmono isMax lower upper next start (k + 1)).2 =
        (T.maxStrategyMinMaxIterate hmono isMax lower upper next start k).2 ↔
      (T.maxStrategyMinMaxIterate hmono isMax lower upper next start k).2 =
        OrderHom.lfp (minMaxBellmanOrderHom hmono isMax lower upper) :=
  iterate_succ_eq_iff_eq_lfp (f := T.maxStrategyMinMaxBellmanOrderHom hmono isMax lower upper)
    (F := minMaxBellmanOrderHom hmono isMax lower upper) (next := next)
    (fun strategy family => maxStrategyMinMaxBellman_le_minMaxBellman strategy family)
    (fun strategy family => maxStrategyMinMaxBellman_eq_of_isTight (hnext strategy family))
    hstart hstart' k

end MinMaxCompleteLattice

namespace IsConcaveOnFinite

variable {T : Transport G fun _ : V => ℝ≥0∞} {R : Transport G fun _ : V => ℝ}
variable {isMax : V → Prop} {lower upper : ∀ _ : V, ℝ≥0∞}

/-- **Termination of strategy iteration for concave min-max networks.**  With finitely many
vertices and edges, suppose the real holonomy `h` of every nonempty closed walk has `0 < h 0`, or
`h p < p` for every `p > 0`, and the least fixed point of the min-max operator is finite.
Started at a post-fixed point of the min-max operator below its least fixed point, with
improvement rules tight at maximizing vertices, strategy iteration reaches the least fixed point
of the min-max operator after at most as many steps as there are strategies of the
maximizer. -/
theorem maxStrategyMinMaxIterate_eq_lfp [Finite V] [Finite E] (hmono : T.IsMonotone)
    (hT : IsConcaveOnFinite T R)
    (hcycle : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      0 < R.holonomy cycle 0 ∨ ∀ p : ℝ, 0 < p → R.holonomy cycle p < p)
    (hfin : ∀ vertex, OrderHom.lfp (minMaxBellmanOrderHom hmono isMax lower upper) vertex ≠ ∞)
    {next : MaxStrategy G → (∀ _ : V, ℝ≥0∞) → MaxStrategy G}
    (hnext : ∀ strategy family vertex, isMax vertex →
      T.minOptionValue lower family vertex (next strategy family vertex) =
        T.bellman lower family vertex)
    {start : MaxStrategy G × ∀ _ : V, ℝ≥0∞}
    (hstart : start.2 ≤ T.minMaxBellman isMax lower upper start.2)
    (hstart' : start.2 ≤ OrderHom.lfp (minMaxBellmanOrderHom hmono isMax lower upper)) {n : ℕ}
    (hn : Nat.card (MaxStrategy G) ≤ n) :
    (T.maxStrategyMinMaxIterate hmono isMax lower upper next start n).2 =
      OrderHom.lfp (minMaxBellmanOrderHom hmono isMax lower upper) := by
  refine iterate_eq_lfp_of_card_le
    (f := T.maxStrategyMinMaxBellmanOrderHom hmono isMax lower upper)
    (F := minMaxBellmanOrderHom hmono isMax lower upper) (next := next)
    (fun strategy family => maxStrategyMinMaxBellman_le_minMaxBellman strategy family)
    (fun strategy family => maxStrategyMinMaxBellman_eq_of_isTight (hnext strategy family))
    hstart hstart' (fun strategy y w hy hw hyle hwle => ?_) hn
  exact (hT.restrictEdges _).eq_of_minMaxBellman_eq (fun edge => hmono edge.1)
    (fun base cycle hpos => by
      simp only [holonomy, walkMap_restrictEdges]
      exact hcycle base cycle.ofRestrictEdges (by rwa [EdgeGraph.Walk.length_ofRestrictEdges]))
    hy (fun vertex => ne_top_of_le_ne_top (hfin vertex) (hyle vertex)) hw
    (fun vertex => ne_top_of_le_ne_top (hfin vertex) (hwle vertex))

end IsConcaveOnFinite

end Transport

end Maths
