/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Graph.BoundaryReachability
public import Maths.Graph.WalkLabel
public import Mathlib.Algebra.Group.Nat.Defs

/-!
# Cost-bounded reachability across a shared boundary

Each vertex is lifted to pairs of a vertex and its accrued natural cost. An edge increments
the accrued cost by its own cost, and a budget graph also allows spending one extra unit at
any vertex. Reachability at an exact final budget in the latter graph is equivalent to a
walk costing at most the budget in the original graph.

In a gluing, a switch is free and preserves the accrued cost. The same lift reduces external
budget queries to unweighted reachability across the lifted boundary. Each excursion can
then be replaced by its budget query at the original ports.

## Main definitions

* `Maths.EdgeGraph.costGraph` and `Maths.EdgeGraph.budgetGraph`: the lifts by accrued cost,
  with waiting steps in the budget graph.
* `Maths.EdgeGraph.BoundaryBudgetReach` and `Maths.EdgeGraph.GlueBudgetReach`: the budget
  queries at ports and across a gluing.

## Main results

* `Maths.EdgeGraph.budgetGraph_walk_iff`: lifted reachability is cost-bounded reachability.
* `Maths.EdgeGraph.glue_budget_reaches_iff`: external budget queries reduce to budget-bounded
  excursions and moves in the surrounding graph.
* `Maths.EdgeGraph.glue_budget_reaches_congr`: equal port budget queries preserve all external
  budget queries after gluing.
-/

@[expose] public section

namespace Maths.EdgeGraph

open Relation

variable {B V E W D : Type*} (G : EdgeGraph V E) (cost : E → ℕ)

/-- Follow original edges while recording accrued cost. -/
abbrev costGraph : EdgeGraph (V × ℕ) (E × ℕ) where
  source e := (G.source e.1, e.2)
  target e := (G.target e.1, e.2 + cost e.1)

/-- The accrued-cost graph with additional edges that spend a unit without changing vertex. -/
abbrev budgetGraph : EdgeGraph (V × ℕ) ((E × ℕ) ⊕ (V × ℕ)) where
  source := Sum.elim (G.costGraph cost).source id
  target := Sum.elim (G.costGraph cost).target fun q => (q.1, q.2 + 1)

private theorem exists_walk_of_budgetGraph {x y : V × ℕ}
    (p : (G.budgetGraph cost).Walk x y) :
    ∃ q : G.Walk x.1 y.1, x.2 + walkSum cost q ≤ y.2 := by
  induction p with
  | nil => exact ⟨.nil, by simp⟩
  | concat e _ ih =>
    rcases e with ⟨e, t⟩ | ⟨v, t⟩
    · obtain ⟨q, hq⟩ := ih
      change G.Walk x.1 (G.source e) at q
      refine ⟨q.concat e, ?_⟩
      change x.2 + walkSum cost (q.concat e) ≤ t + cost e
      rw [walkSum_concat, ← Nat.add_assoc]
      exact Nat.add_le_add_right hq (cost e)
    · obtain ⟨q, hq⟩ := ih
      exact ⟨q, hq.trans (Nat.le_succ t)⟩

private theorem exists_budgetGraph_walk_exact {x y : V} (q : G.Walk x y) (s : ℕ) :
    Nonempty ((G.budgetGraph cost).Walk (x, s) (y, s + walkSum cost q)) := by
  induction q with
  | nil => exact ⟨.nil⟩
  | concat e q ih =>
    obtain ⟨p⟩ := ih
    have h : (G.budgetGraph cost).target (.inl (e, s + walkSum cost q)) =
        (G.target e, s + walkSum cost (q.concat e)) := by
      change (G.target e, s + walkSum cost q + cost e) = _
      rw [walkSum_concat, Nat.add_assoc]
    exact ⟨(p.concat (.inl (e, s + walkSum cost q))).castFinish h⟩

/-- A walk in the budget graph between two accrued costs exists exactly when an original
walk can be paid for by the difference of those costs. -/
theorem budgetGraph_walk_iff (x y : V) (s t : ℕ) :
    Nonempty ((G.budgetGraph cost).Walk (x, s) (y, t)) ↔
      ∃ p : G.Walk x y, s + walkSum cost p ≤ t := by
  constructor
  · rintro ⟨p⟩
    exact exists_walk_of_budgetGraph G cost p
  · rintro ⟨q, hq⟩
    obtain ⟨p⟩ := exists_budgetGraph_walk_exact G cost q s
    induction hq with
    | refl => exact ⟨p⟩
    | @step t _ ih =>
      obtain ⟨p'⟩ := ih
      exact ⟨p'.concat (Sum.inr (y, t))⟩

variable (i : B → V) (H : EdgeGraph W D) (outerCost : D → ℕ) (j : B → W)

/-- A port query at budget `k` holds when a walk costing at most `k` joins the ports. -/
def BoundaryBudgetReach (a b : B) (k : ℕ) : Prop :=
  ∃ p : G.Walk (i a) (i b), walkSum cost p ≤ k

/-- A glued budget query holds when a sequence of original edges and free boundary switches
reaches the external target with accrued cost at most the budget. -/
def GlueBudgetReach (x y : W) (k : ℕ) : Prop :=
  ∃ t ≤ k, ReflTransGen (GlueStep (G.costGraph cost) (fun p : B × ℕ => (i p.1, p.2))
    (H.costGraph outerCost) (fun p => (j p.1, p.2))) (.inr (x, 0)) (.inr (y, t))

private theorem glue_budget_reaches_iff_lift (x y : W) (k : ℕ) :
    G.GlueBudgetReach cost i H outerCost j x y k ↔
      ReflTransGen (GlueStep (G.budgetGraph cost) (fun p : B × ℕ => (i p.1, p.2))
        (H.budgetGraph outerCost) (fun p => (j p.1, p.2))) (.inr (x, 0)) (.inr (y, k)) := by
  let charged := GlueStep (G.costGraph cost) (fun p : B × ℕ => (i p.1, p.2))
    (H.costGraph outerCost) (fun p => (j p.1, p.2))
  let budget := GlueStep (G.budgetGraph cost) (fun p : B × ℕ => (i p.1, p.2))
    (H.budgetGraph outerCost) (fun p => (j p.1, p.2))
  constructor
  · rintro ⟨t, htk, hp⟩
    have hstep : charged ≤ budget := by
      intro a b h
      change GlueStep (G.budgetGraph cost) (fun p : B × ℕ => (i p.1, p.2))
        (H.budgetGraph outerCost) (fun p => (j p.1, p.2)) a b
      cases h with
      | inside e => exact .inside (Sum.inl e)
      | outside e => exact .outside (Sum.inl e)
      | enter p => exact .enter p
      | leave p => exact .leave p
    have hreach : ReflTransGen budget (.inr (x, 0)) (.inr (y, t)) :=
      ReflTransGen.mono hstep _ _ hp
    induction htk with
    | refl => exact hreach
    | @step t _ ih => exact ih.tail (.outside (Sum.inr (y, t)))
  · intro hp
    let time (z : (V × ℕ) ⊕ (W × ℕ)) := z.elim Prod.snd Prod.snd
    let setTime (z : (V × ℕ) ⊕ (W × ℕ)) (t : ℕ) :=
      z.map (fun p => (p.1, t)) (fun p => (p.1, t))
    suffices ∀ z, ReflTransGen budget (.inr (x, 0)) z →
        ∃ t ≤ time z, ReflTransGen charged (.inr (x, 0)) (setTime z t) by
      exact this _ hp
    intro z hz
    induction hz with
    | refl => exact ⟨0, le_rfl, .refl⟩
    | tail _ step ih =>
      obtain ⟨n, hn, hpath⟩ := ih
      cases step with
      | inside e =>
        rcases e with ⟨e, t⟩ | ⟨v, t⟩
        · exact ⟨n + cost e, Nat.add_le_add_right hn _, hpath.tail (.inside (e, n))⟩
        · exact ⟨n, hn.trans (Nat.le_succ t), hpath⟩
      | outside e =>
        rcases e with ⟨e, t⟩ | ⟨v, t⟩
        · exact ⟨n + outerCost e, Nat.add_le_add_right hn _, hpath.tail (.outside (e, n))⟩
        · exact ⟨n, hn.trans (Nat.le_succ t), hpath⟩
      | enter p => exact ⟨n, hn, hpath.tail (.enter (p.1, n))⟩
      | leave p => exact ⟨n, hn, hpath.tail (.leave (p.1, n))⟩

private theorem boundaryBudgetReach_iff (a b : B × ℕ) :
    (G.budgetGraph cost).BoundaryReach (fun p : B × ℕ => (i p.1, p.2)) a b ↔
      a.2 ≤ b.2 ∧ G.BoundaryBudgetReach cost i a.1 b.1 (b.2 - a.2) := by
  rw [BoundaryReach, budgetGraph_walk_iff]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨by omega, p, by omega⟩
  · rintro ⟨hab, p, hp⟩
    exact ⟨p, by omega⟩

/-- An external budget query is equivalent to reachability by surrounding edges, waiting
steps, and budget-bounded excursions between pairs of lifted ports. -/
theorem glue_budget_reaches_iff (x y : W) (k : ℕ) :
    G.GlueBudgetReach cost i H outerCost j x y k ↔
      ReflTransGen (BoundaryStep (H.budgetGraph outerCost) (fun p : B × ℕ => (j p.1, p.2))
        (fun a b => a.2 ≤ b.2 ∧ G.BoundaryBudgetReach cost i a.1 b.1 (b.2 - a.2)))
        (x, 0) (y, k) := by
  have hrel : (G.budgetGraph cost).BoundaryReach (fun p : B × ℕ => (i p.1, p.2)) =
      fun a b => a.2 ≤ b.2 ∧ G.BoundaryBudgetReach cost i a.1 b.1 (b.2 - a.2) :=
    funext fun a => funext fun b => propext (boundaryBudgetReach_iff G cost i a b)
  rw [glue_budget_reaches_iff_lift, glue_reaches_iff, hrel]

/-- Replacing a piece by one with the same budget queries at every pair of ports preserves all
external budget queries, with arbitrary surrounding edges and free boundary switches. -/
theorem glue_budget_reaches_congr {V' E' : Type*} (G' : EdgeGraph V' E') (cost' : E' → ℕ)
    (i' : B → V') (h : G.BoundaryBudgetReach cost i = G'.BoundaryBudgetReach cost' i')
    (x y : W) (k : ℕ) :
    G.GlueBudgetReach cost i H outerCost j x y k ↔
      G'.GlueBudgetReach cost' i' H outerCost j x y k := by
  rw [glue_budget_reaches_iff, glue_budget_reaches_iff, h]

end Maths.EdgeGraph
