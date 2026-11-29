/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.StrategyIteration.MaxStrategyIteration

/-!
# Howard's rule for strategy iteration

Strategy iteration for a Bellman operator (`Maths.Transport.maxStrategyIterate`) is stated for an
arbitrary improvement rule `next` returning, from a strategy of the maximizer and a family, a
strategy tight at the family.  *Howard's rule* (`Maths.Transport.IsHowardRule`) is the class of
improvement rules that keep the option of every vertex whose current option attains the Bellman
operator, and switch every other vertex to an option attaining it.  So a vertex switches exactly
when some option is strictly better than its current option
(`Maths.Transport.IsHowardRule.ne_iff_exists_lt`), and the rule returns the current strategy
exactly when it is tight (`Maths.Transport.IsHowardRule.eq_self_iff`).  An option attains the
Bellman operator exactly when it dominates every option
(`Maths.Transport.minOptionValue_eq_bellman_iff`), and on chains with finitely many edges rules of
this class exist (`Maths.Transport.exists_isHowardRule`).

## Main definitions

* `Maths.Transport.IsHowardRule`: Howard's rule.

## Main results

* `Maths.Transport.minOptionValue_eq_bellman_iff`: tight options are the dominating ones.
* `Maths.Transport.IsHowardRule.ne_iff_exists_lt` and `Maths.Transport.IsHowardRule.eq_self_iff`:
  the vertices that switch.
* `Maths.Transport.exists_isHowardRule`: existence on chains with finitely many edges.

## Tags

strategy iteration, policy iteration, Howard's algorithm, improvement rule, Bellman operator
-/

@[expose] public section

noncomputable section

namespace Maths.Transport

universe uV uE uF

variable {V : Type uV} {E : Type uE} {G : EdgeGraph V E} {Fiber : V → Type uF}
  {T : Transport G Fiber}

section CompleteLattice

variable [∀ vertex : V, CompleteLattice (Fiber vertex)] {lower : ∀ vertex, Fiber vertex}

/-- **Tight options dominate.**  An option attains the Bellman operator at a vertex exactly when
its value dominates the value of every option there. -/
theorem minOptionValue_eq_bellman_iff {family : ∀ vertex, Fiber vertex} {vertex : V}
    {option : Option (IncomingAt (G := G) vertex)} :
    T.minOptionValue lower family vertex option = T.bellman lower family vertex ↔
      ∀ option', T.minOptionValue lower family vertex option' ≤
        T.minOptionValue lower family vertex option := by
  refine ⟨fun h option' => h ▸ minOptionValue_le_bellman family vertex option', fun h => ?_⟩
  refine le_antisymm (minOptionValue_le_bellman family vertex option) ?_
  change lower vertex ⊔ T.incomingSup family vertex ≤ _
  exact sup_le (h none) (iSup_le fun edge => h (some edge))

variable (T) in
/-- *Howard's rule*: an improvement rule for strategy iteration that returns a strategy tight at
the family, and keeps the option of every vertex whose current option attains the Bellman
operator.  So exactly the vertices with a strictly better option switch, each to an option of
largest value. -/
structure IsHowardRule (lower : ∀ vertex, Fiber vertex)
    (next : MaxStrategy G → (∀ vertex, Fiber vertex) → MaxStrategy G) : Prop where
  /-- The new strategy is tight at the family. -/
  isTightMaxStrategy : ∀ strategy family, T.IsTightMaxStrategy lower (next strategy family) family
  /-- A vertex whose current option attains the Bellman operator keeps it. -/
  eq_of_minOptionValue_eq : ∀ strategy family vertex,
    T.minOptionValue lower family vertex (strategy vertex) = T.bellman lower family vertex →
      next strategy family vertex = strategy vertex

variable {next : MaxStrategy G → (∀ vertex, Fiber vertex) → MaxStrategy G}

/-- **The vertices that switch.**  Under Howard's rule a vertex switches exactly when some option
has a value strictly above that of its current option. -/
theorem IsHowardRule.ne_iff_exists_lt (hnext : T.IsHowardRule lower next)
    (strategy : MaxStrategy G) (family : ∀ vertex, Fiber vertex) (vertex : V) :
    next strategy family vertex ≠ strategy vertex ↔
      ∃ option, T.minOptionValue lower family vertex (strategy vertex) <
        T.minOptionValue lower family vertex option := by
  constructor
  · intro hne
    have hnot : T.minOptionValue lower family vertex (strategy vertex) ≠
        T.bellman lower family vertex :=
      fun heq => hne (hnext.eq_of_minOptionValue_eq strategy family vertex heq)
    refine ⟨next strategy family vertex, ?_⟩
    rw [hnext.isTightMaxStrategy strategy family vertex]
    exact lt_of_le_of_ne (minOptionValue_le_bellman family vertex _) hnot
  · rintro ⟨option, hlt⟩ heq
    have htight := hnext.isTightMaxStrategy strategy family vertex
    rw [heq] at htight
    exact hlt.not_ge ((minOptionValue_le_bellman family vertex option).trans htight.ge)

/-- Under Howard's rule the current strategy is returned exactly when it is tight. -/
theorem IsHowardRule.eq_self_iff (hnext : T.IsHowardRule lower next)
    (strategy : MaxStrategy G) (family : ∀ vertex, Fiber vertex) :
    next strategy family = strategy ↔ T.IsTightMaxStrategy lower strategy family := by
  refine ⟨fun heq => heq ▸ hnext.isTightMaxStrategy strategy family, fun htight => ?_⟩
  funext vertex
  exact hnext.eq_of_minOptionValue_eq strategy family vertex (htight vertex)

end CompleteLattice

variable (T) in
/-- **Howard's rule exists** on chains with finitely many edges. -/
theorem exists_isHowardRule [∀ vertex : V, CompleteLinearOrder (Fiber vertex)] [Finite E]
    (lower : ∀ vertex, Fiber vertex) :
    ∃ next : MaxStrategy G → (∀ vertex, Fiber vertex) → MaxStrategy G,
      T.IsHowardRule lower next := by
  classical
  choose best hbest using T.exists_minOptionValue_eq_bellman lower
  refine ⟨fun strategy family vertex =>
    if T.minOptionValue lower family vertex (strategy vertex) = T.bellman lower family vertex
    then strategy vertex else best family vertex, ⟨fun strategy family vertex => ?_,
      fun strategy family vertex heq => ite_eq_left heq⟩⟩
  by_cases heq : T.minOptionValue lower family vertex (strategy vertex) =
      T.bellman lower family vertex
  · simp only [heq, ite_true]
  · simp only [heq, ite_false]
    exact hbest family vertex

end Maths.Transport
