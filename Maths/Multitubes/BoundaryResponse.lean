/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.BoundaryClosure
public import Maths.Multitubes.BoundaryDecomposition
import Maths.Multitubes.RaisedMajorants

/-!
# Single-port responses and walk maps

A request at one port raises only its own lower bound. The response includes all
contributions from the internal lower data. With finitely many ports, preservation of
binary joins along edges makes the full response the join of the single-port responses.
On chains, monotonicity alone suffices. Preservation of nonempty suprema allows arbitrary
port sets and gives a formula using walk maps.

## Main results

* `Maths.Transport.boundaryClosure_eq_iSup_of_finite` gives the finite decomposition.
* `Maths.Transport.boundaryClosure_eq_iSup_of_chain` specializes it to complete chains.
* `Maths.Transport.boundaryClosure_eq_iSup` allows infinitely many ports.
* `Maths.Transport.boundaryClosure_single_eq_walks` evaluates a single-port response.
* `Maths.boundaryFeedback_eq_iff_single` characterizes equivalence in all contexts by
  single-port tests for closures satisfying the decomposition.
-/

@[expose] public section

namespace Maths

universe u v

variable {P : Type v} [DecidableEq P]

namespace Transport

variable {V E : Type*} {G : EdgeGraph V E} {F : V → Type*} {T : Transport G F}
  [DecidableEq V]

section Lattice

variable [∀ v, CompleteLattice (F v)]

/-- A single-port request is a single raised majorant, even if other ports name the
same vertex. -/
theorem boundaryClosure_single (hmono : T.IsMonotone) (lower : ∀ v, F v)
    (port : P → V) (p : P) (a : F (port p)) (q : P) :
    boundaryClosure hmono lower port (Function.update ⊥ p a) q =
      T.leastLaxMajorant (lower ⊔ Function.update ⊥ (port p) a) (port q) := by
  let z : ∀ i, F (port i) := Function.update ⊥ p a
  have he : lower ⊔ (⨆ i, Function.update (⊥ : ∀ v, F v) (port i) (z i)) =
      lower ⊔ Function.update ⊥ (port p) a := by
    apply le_antisymm
    · rw [sup_portRequests_le_iff]
      refine ⟨le_sup_left, fun i => ?_⟩
      by_cases hi : i = p
      · subst i
        simp [z]
      · simp [z, Function.update_of_ne hi]
    · rw [sup_update_bot_le_iff]
      refine ⟨le_sup_left, ?_⟩
      have h := (sup_portRequests_le_iff lower port z _).1 le_rfl
      simpa [z] using h.2 p
  exact congrArg (fun x => T.leastLaxMajorant x (port q)) he

private theorem boundaryClosure_eq_iSup_of_decomposition (hmono : T.IsMonotone)
    (lower : ∀ v, F v) (port : P → V) (z : ∀ p, F (port p))
    (h : ∀ seed : P → ∀ v, F v, T.leastLaxMajorant (lower ⊔ ⨆ p, seed p) =
      T.leastLaxMajorant lower ⊔ ⨆ p, T.leastLaxMajorant (lower ⊔ seed p)) :
    boundaryClosure hmono lower port z =
      ⨆ p, boundaryClosure hmono lower port (Function.update ⊥ p (z p)) := by
  let seed := fun p => Function.update (⊥ : ∀ v, F v) (port p) (z p)
  funext q
  change T.leastLaxMajorant (lower ⊔ ⨆ p, seed p) (port q) = _
  rw [h seed]
  simp only [Pi.sup_apply, iSup_apply, boundaryClosure_single]
  exact sup_eq_right.mpr (le_iSup_of_le q (monotone_leastLaxMajorant le_sup_left (port q)))

/-- Binary joins suffice for finitely many ports, with arbitrary internal graph size. -/
theorem boundaryClosure_eq_iSup_of_finite [Finite P] (hmono : T.IsMonotone)
    (hsup : ∀ e a b, T.edgeMap e (a ⊔ b) = T.edgeMap e a ⊔ T.edgeMap e b)
    (lower : ∀ v, F v) (port : P → V) (z : ∀ p, F (port p)) :
    boundaryClosure hmono lower port z =
      ⨆ p, boundaryClosure hmono lower port (Function.update ⊥ p (z p)) :=
  boundaryClosure_eq_iSup_of_decomposition hmono lower port z
    (leastLaxMajorant_sup_iSup_eq_of_finite hmono hsup lower)

/-- With preservation of nonempty suprema the decomposition holds for any port set. -/
theorem boundaryClosure_eq_iSup (hsup : T.PreservesNonemptySSup)
    (lower : ∀ v, F v) (port : P → V) (z : ∀ p, F (port p)) :
    boundaryClosure hsup.isMonotone lower port z =
      ⨆ p, boundaryClosure hsup.isMonotone lower port (Function.update ⊥ p (z p)) :=
  boundaryClosure_eq_iSup_of_decomposition hsup.isMonotone lower port z
    (leastLaxMajorant_sup_iSup_eq hsup lower)

/-- A single-port response is the join of the baseline and all transported requests. -/
theorem boundaryClosure_single_eq_walks (hsup : T.PreservesNonemptySSup) (lower : ∀ v, F v)
    (port : P → V) (p : P) (a : F (port p)) (q : P) :
    boundaryClosure hsup.isMonotone lower port (Function.update ⊥ p a) q =
      T.leastLaxMajorant lower (port q) ⊔
        ⨆ w : G.Walk (port p) (port q), T.walkMap w a := by
  rw [boundaryClosure_single, leastLaxMajorant_sup_update_eq hsup]
  rfl

end Lattice

/-- Monotone maps on complete chains need no continuity for a finite port set. -/
theorem boundaryClosure_eq_iSup_of_chain [∀ v, CompleteLinearOrder (F v)] [Finite P]
    (hmono : T.IsMonotone) (lower : ∀ v, F v) (port : P → V) (z : ∀ p, F (port p)) :
    boundaryClosure hmono lower port z =
      ⨆ p, boundaryClosure hmono lower port (Function.update ⊥ p (z p)) :=
  boundaryClosure_eq_iSup_of_finite hmono (fun e => (hmono e).map_sup) lower port z

end Transport

/-- For decomposable closures, single-port tests characterize agreement of all feedback
observations, even for pieces with different internal vertex sets. -/
theorem boundaryFeedback_eq_iff_single {B : P → Type u} [∀ p, CompleteLattice (B p)]
    (C D : ClosureOperator (∀ p, B p))
    (hc : ∀ z, C z = ⨆ p, C (Function.update ⊥ p (z p)))
    (hd : ∀ z, D z = ⨆ p, D (Function.update ⊥ p (z p))) :
    (∀ (Y : Type (max u v)) [CompleteLattice Y] {write : (∀ p, B p) → Y}
      {read : Y → ∀ p, B p} (h : GaloisConnection write read) (f : Y →o Y),
      boundaryFeedback C h f = boundaryFeedback D h f) ↔
      ∀ p a, C (Function.update ⊥ p a) = D (Function.update ⊥ p a) := by
  rw [boundaryFeedback_eq_iff]
  refine ⟨fun h => by rw [h]; intros; rfl, fun h => ClosureOperator.ext _ _ fun z => ?_⟩
  rw [hc z, hd z]
  exact iSup_congr fun p => h p (z p)

end Maths
