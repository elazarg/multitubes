/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.Closure
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Iterate

/-!
# The finite Bellman operator on join-semilattices

A lower bound supplies one contribution even at a vertex with no incoming edges. Thus finite
joins suffice for a Bellman round on a graph with finitely many edges.

## Main definitions

* `Maths.Transport.finiteBellman`: the join of the lower bound and the finitely many incoming
  contributions.

## Main results

* `Maths.Transport.finiteBellman_le_iff`: the universal property of a finite Bellman round.
* `Maths.Transport.finiteBellman_eq_bellman`: agreement with the complete-lattice operator.
* `Maths.Transport.isGreatest_iterate_finiteBellman`: on chains, `n` rounds started at the lower
  data give at each vertex the greatest transport of the lower data along a walk with at most
  `n` edges.
-/

@[expose] public section

namespace Maths.Transport

variable {V E : Type*} {G : EdgeGraph V E} {F : V → Type*} {T : Transport G F} [Finite E]

section SemilatticeSup

variable [∀ v, SemilatticeSup (F v)]

/-- The finite join of the lower bound and all incoming transported values. -/
noncomputable def finiteBellman (T : Transport G F) (lower x : ∀ v, F v) (v : V) : F v := by
  classical
  let := Fintype.ofFinite (IncomingAt (G := G) v)
  exact Finset.univ.sup' Finset.univ_nonempty (fun i : Option (IncomingAt (G := G) v) =>
    i.elim (lower v) fun e => fiberCast F e.property (T.edgeMap e (x (G.source e))))

/-- A bound at one vertex dominates the round exactly when it dominates the lower bound and
each incoming contribution there. -/
theorem finiteBellman_apply_le_iff (lower x : ∀ v, F v) (v : V) (z : F v) :
    T.finiteBellman lower x v ≤ z ↔ lower v ≤ z ∧
      ∀ e : IncomingAt (G := G) v, fiberCast F e.property (T.edgeMap e (x (G.source e))) ≤ z := by
  classical
  simp [finiteBellman, Finset.sup'_le_iff, Option.forall]

/-- Upper bounds on a finite Bellman round are precisely upper bounds on all its terms. -/
theorem finiteBellman_le_iff {lower x y : ∀ v, F v} :
    T.finiteBellman lower x ≤ y ↔
      lower ≤ y ∧ ∀ e, T.edgeMap e (x (G.source e)) ≤ y (G.target e) := by
  have hv (v : V) := finiteBellman_apply_le_iff (T := T) lower x v (y v)
  constructor
  · intro h
    exact ⟨fun v => ((hv v).1 (h v)).1, fun e => ((hv _).1 (h _)).2 ⟨e, rfl⟩⟩
  · rintro ⟨hl, he⟩ v
    exact (hv v).2 ⟨hl v, fun ⟨e, h⟩ => by subst v; exact he e⟩

/-- With monotone edge maps, a finite Bellman round is monotone in the family. -/
theorem monotone_finiteBellman (hmono : T.IsMonotone) (lower : ∀ v, F v) :
    Monotone (T.finiteBellman lower) := fun x y hxy => by
  obtain ⟨hl, he⟩ := finiteBellman_le_iff.1 (le_refl (T.finiteBellman lower y))
  exact finiteBellman_le_iff.2 ⟨hl, fun e => (hmono e (hxy _)).trans (he e)⟩

/-- With monotone edge maps, transport of the lower data along a walk is below as many finite
Bellman rounds, started at the lower data, as the walk has edges. -/
theorem walkMap_le_iterate_finiteBellman (hmono : T.IsMonotone) (lower : ∀ v, F v)
    {u v : V} (w : G.Walk u v) :
    T.walkMap w (lower u) ≤ (T.finiteBellman lower)^[w.length] lower v := by
  induction w with
  | nil => exact le_rfl
  | concat e w ih =>
      rw [walkMap_concat, EdgeGraph.Walk.length_concat, Function.iterate_succ_apply']
      exact (hmono e ih).trans ((finiteBellman_le_iff.1 le_rfl).2 e)

end SemilatticeSup

section LinearOrder

variable [∀ v, LinearOrder (F v)]

/-- On chains a finite Bellman round is attained, by the lower bound or along an incoming
edge. -/
theorem finiteBellman_apply_eq_or (lower x : ∀ v, F v) (v : V) :
    T.finiteBellman lower x v = lower v ∨ ∃ (e : E) (h : G.target e = v),
      T.finiteBellman lower x v = fiberCast F h (T.edgeMap e (x (G.source e))) := by
  classical
  let := Fintype.ofFinite (IncomingAt (G := G) v)
  obtain ⟨i, -, hi⟩ : ∃ i ∈ (Finset.univ : Finset (Option (IncomingAt (G := G) v))),
      T.finiteBellman lower x v =
        i.elim (lower v) fun e => fiberCast F e.property (T.edgeMap e (x (G.source e))) := by
    unfold finiteBellman
    exact Finset.exists_mem_eq_sup' _ _
  cases i with
  | none => exact .inl hi
  | some e => exact .inr ⟨e, e.property, hi⟩

/-- **Rounds as walks.**  On chains, with monotone edge maps, `n` finite Bellman rounds started
at the lower data give at each vertex the greatest transport of the lower data along a walk with
at most `n` edges. -/
theorem isGreatest_iterate_finiteBellman (hmono : T.IsMonotone) (lower : ∀ v, F v) (n : ℕ)
    (v : V) :
    IsGreatest {t | ∃ (u : V) (w : G.Walk u v), w.length ≤ n ∧ T.walkMap w (lower u) = t}
      ((T.finiteBellman lower)^[n] lower v) := by
  refine ⟨?_, fun _ ⟨u, w, hw, ht⟩ => ht ▸ (walkMap_le_iterate_finiteBellman hmono lower w).trans
    (monotone_finiteBellman hmono lower |>.monotone_iterate_of_le_map
      (finiteBellman_le_iff.1 le_rfl).1 hw v)⟩
  induction n generalizing v with
  | zero => exact ⟨v, .nil, le_rfl, rfl⟩
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases finiteBellman_apply_eq_or (T := T) lower ((T.finiteBellman lower)^[n] lower) v with
        h | ⟨e, rfl, h⟩
      · exact ⟨v, .nil, Nat.zero_le _, h.symm⟩
      · obtain ⟨u, w, hw, hwv⟩ := ih (G.source e)
        refine ⟨u, w.concat e, by simpa using hw, ?_⟩
        rw [walkMap_concat, hwv, h, fiberCast_rfl]

end LinearOrder

/-- The finite join agrees with the complete-lattice Bellman operator. -/
theorem finiteBellman_eq_bellman [∀ v, CompleteLattice (F v)] (lower : ∀ v, F v) :
    T.finiteBellman lower = T.bellman lower := by
  funext x
  apply le_antisymm
  · exact finiteBellman_le_iff.2 ⟨le_sup_left, fun e =>
      (edgeMap_le_incomingSup x e).trans le_sup_right⟩
  · obtain ⟨hl, he⟩ := finiteBellman_le_iff.1 (le_refl (T.finiteBellman lower x))
    exact sup_le hl (incomingSup_le_iff.2 he)

end Maths.Transport
