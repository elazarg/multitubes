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

end SemilatticeSup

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
