/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Graph.BoundaryCost
public import Maths.Multitubes.BoundaryStability

/-!
# Observing boundary walk costs by round trips

Each ordered pair of port records determines which budgets admit a walk inside a piece. A
surrounding transport can test any such budget with a two-record probe whose edges are free.
Equality of the boundary budget queries is equivalent to preserving the possibility of a
changed return under every budget in every surrounding transport.

## Main definitions

* `Maths.Transport.ChangesWithinBudget`: a return to the external fiber with a changed record
  is possible within the given budget.

## Main results

* `Maths.Transport.boundaryBudgetReach_elementsGraph_iff`: the lifted query is realized by a
  typed walk with the same cost.
* `Maths.Transport.changesWithinBudget_boundaryProbe_iff`: the free probe tests a port pair at
  the given budget.
* `Maths.Transport.boundaryBudgetReach_eq_iff_changesWithinBudget`: boundary budget queries
  characterize observational equivalence for changed returns.
-/

@[expose] public section

namespace Maths.Transport

open EdgeGraph Relation

universe uP uF uX uD

variable {P : Type uP} {F : P → Type uF} {X : Type uX}
variable {V E : Type*} (G : EdgeGraph V E) (cost : E → ℕ) (i : (Σ p, F p) → V)

/-- When lifted edges have the cost of their base edges, a boundary budget query on the graph
of elements is equivalent to a typed walk with the specified endpoint records and budget. -/
theorem boundaryBudgetReach_elementsGraph_iff {A : V → Type*} (T : Transport G A) {B : Type*}
    (mark : B → Σ v, A v) (a b : B) (k : ℕ) :
    T.elementsGraph.BoundaryBudgetReach (fun e => cost e.1) mark a b k ↔
      ∃ w : G.Walk (mark a).1 (mark b).1,
        T.walkMap w (mark a).2 = (mark b).2 ∧ walkSum cost w ≤ k := by
  have hsum {start finish : Σ v, A v} (w : T.elementsGraph.Walk start finish) :
      walkSum cost (w.map T.elementsProjection) = walkSum (fun e => cost e.1) w := by
    simp [walkSum, Function.comp_def]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w.map T.elementsProjection, ?_, (hsum w).trans_le hw⟩
    exact (eq_of_heq (Sigma.mk.inj (finish_eq_of_walk w)).2).symm
  · rintro ⟨w, he, hw⟩
    refine ⟨(T.liftWalk (mark a).2 w).castFinish (Sigma.ext rfl (heq_of_eq he)), ?_⟩
    rwa [walkSum_castFinish, ← hsum, map_liftWalk]

/-- A changed return from an external seed is possible within the budget. Each surrounding
conversion has a natural-number cost and the switches at the boundary are free. -/
def ChangesWithinBudget {K : X → Type uF} {D : Type uD} {H : EdgeGraph (P ⊕ X) D}
    (T : Transport H (Sum.elim F K)) (outerCost : D → ℕ) (s : X) (seed : K s) (k : ℕ) : Prop :=
  ∃ y : K s, y ≠ seed ∧ G.GlueBudgetReach cost i T.elementsGraph (fun e => outerCost e.1)
    (portPoint K) ⟨.inr s, seed⟩ ⟨.inr s, y⟩ k

/-- With its entering and returning conversions free, the probe changes its false seed within
budget `k` exactly when the selected output record is reachable from the input within `k`. -/
theorem changesWithinBudget_boundaryProbe_iff (s : X) (a b : Σ p, F p) (k : ℕ) :
    ChangesWithinBudget G cost i (boundaryProbe.{uP, uF, uX, uD} s a b) (fun _ => 0)
      s ⟨false⟩ k ↔ G.BoundaryBudgetReach cost i a b k := by
  classical
  let T := boundaryProbe.{uP, uF, uX, uD} s a b
  let K := fun _ : X => ULift.{uF} Bool
  let root (flag : Bool) : Σ v, Sum.elim F K v := ⟨.inr s, ⟨flag⟩⟩
  let H := T.elementsGraph.budgetGraph (fun _ => 0)
  let mark (p : (Σ p, F p) × ℕ) := (portPoint K p.1, p.2)
  let R (p q : (Σ p, F p) × ℕ) :=
    p.2 ≤ q.2 ∧ G.BoundaryBudgetReach cost i p.1 q.1 (q.2 - p.2)
  let step := BoundaryStep H mark R
  unfold ChangesWithinBudget
  simp_rw [glue_budget_reaches_iff]
  change (∃ y : K s, y ≠ ⟨false⟩ ∧
    ReflTransGen step (root false, 0) (⟨.inr s, y⟩, k)) ↔ _
  constructor
  · rintro ⟨⟨_ | _⟩, hy, path⟩
    · exact (hy rfl).elim
    let invariant : (Σ v, Sum.elim F K v) × ℕ → Prop
      | (⟨.inl p, x⟩, t) => G.BoundaryBudgetReach cost i a ⟨p, x⟩ t
      | (⟨.inr _, flag⟩, t) => flag.down = true → G.BoundaryBudgetReach cost i a b t
    suffices ∀ z, ReflTransGen step (root false, 0) z → invariant z from this _ path rfl
    intro z hz
    induction hz with
    | refl => simp [invariant, root]
    | tail _ hop ih =>
      cases hop with
      | edge e =>
        rcases e with ⟨⟨⟨_ | _⟩, x⟩, t⟩ | ⟨⟨p, x⟩, t⟩
        · exact ⟨.nil, Nat.zero_le t⟩
        · intro hflag
          change decide (x = b.2) = true at hflag
          obtain rfl := of_decide_eq_true hflag
          exact ih
        · cases p with
          | inl p =>
            obtain ⟨w, hw⟩ := ih
            exact ⟨w, hw.trans (Nat.le_succ _)⟩
          | inr p =>
            intro hflag
            obtain ⟨w, hw⟩ := ih hflag
            exact ⟨w, hw.trans (Nat.le_succ _)⟩
      | excursion h =>
        obtain ⟨first, hfirst⟩ := ih
        obtain ⟨last, hlast⟩ := h.2
        exact ⟨first.append last, by
          rw [walkSum_append]
          exact (Nat.add_le_add hfirst hlast).trans (Nat.add_sub_of_le h.1).le⟩
  · intro hab
    have enter : step (root false, 0) (mark (a, 0)) :=
      BoundaryStep.edge (H := H) (j := mark) (R := R) (.inl (⟨⟨false⟩, ⟨false⟩⟩, 0))
    have cross : step (mark (a, 0)) (mark (b, k)) :=
      .excursion (a := (a, 0)) (b := (b, k)) ⟨Nat.zero_le _, by simpa using hab⟩
    have leave : step (mark (b, k)) (root true, k) := by
      have edge := BoundaryStep.edge (H := H) (j := mark) (R := R) (.inl (⟨⟨true⟩, b.2⟩, k))
      simpa [step, H, T, budgetGraph, boundaryProbe, boundaryProbeGraph, root, mark,
        portPoint] using edge
    exact ⟨⟨true⟩, by decide, ((ReflTransGen.single enter).tail cross).tail leave⟩

/-- Two pieces give the same answer for each boundary pair and budget exactly when every
surrounding transport and budget agrees on whether an external seed can return changed. -/
theorem boundaryBudgetReach_eq_iff_changesWithinBudget {V' E' : Type*} (G' : EdgeGraph V' E')
    (cost' : E' → ℕ) (i' : (Σ p, F p) → V') :
    G.BoundaryBudgetReach cost i = G'.BoundaryBudgetReach cost' i' ↔
      ∀ (X : Type uX) (K : X → Type uF) (D : Type uD) (H : EdgeGraph (P ⊕ X) D)
        (T : Transport H (Sum.elim F K)) (outerCost : D → ℕ) (s : X) (seed : K s) (k : ℕ),
        ChangesWithinBudget G cost i T outerCost s seed k ↔
          ChangesWithinBudget G' cost' i' T outerCost s seed k := by
  constructor
  · intro h X K D H T outerCost s seed k
    unfold ChangesWithinBudget
    exact exists_congr fun y => and_congr Iff.rfl
      (glue_budget_reaches_congr G cost i T.elementsGraph (fun e => outerCost e.1)
        (portPoint K) G' cost' i' h _ _ k)
  · intro h
    funext a b k
    apply propext
    have test := h PUnit (fun _ => ULift Bool) _ _ (boundaryProbe PUnit.unit a b) (fun _ => 0)
      PUnit.unit ⟨false⟩ k
    simpa only [changesWithinBudget_boundaryProbe_iff] using test

end Maths.Transport
