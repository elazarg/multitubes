/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.Closure
import Maths.Multitubes.RaisedMajorants

/-!
# Boundary closure of a monotone transport

Raise the lower data simultaneously at the named ports, take the least lax majorant,
and read its port values. This closure operator describes exactly which port families
extend to lax sections. A surrounding system can impose arbitrary monotone constraints
on its variables and attach several ports to the same variable.

## Main definitions

* `Maths.Transport.boundaryClosure` sends port requests to the least extendible family.
* `Maths.boundaryFeedback` gives the least surrounding values after imposing a closure
  constraint on the shared variables.

## Main results

* `Maths.Transport.isClosed_boundaryClosure_iff` characterizes extendible port values.
* `Maths.Transport.isLeast_boundaryFeedback` eliminates the internal vertices even in
  the presence of feedback.
* `Maths.boundaryFeedback_eq_iff` characterizes equality of closures by observations
  in all surrounding systems.
-/

@[expose] public section

noncomputable section

namespace Maths

universe u

variable {A : Type u} {X : Type*} [CompleteLattice A] [CompleteLattice X]

/-- The least fixed point of the surrounding constraints together with a boundary closure.
The lower adjoint writes port requests back to the surrounding variables. -/
def boundaryFeedback (C : ClosureOperator A) {write : A → X} {read : X → A}
    (h : GaloisConnection write read) (f : X →o X) : X :=
  OrderHom.lfp (⟨fun x => f x ⊔ write (C (read x)), fun _ _ hxy =>
    sup_le_sup (f.monotone hxy) (h.monotone_l (C.monotone (h.monotone_u hxy)))⟩ : X →o X)

/-- The least surrounding values subject to the requirement that the port family is closed. -/
theorem isLeast_boundaryFeedback (C : ClosureOperator A) {write : A → X} {read : X → A}
    (h : GaloisConnection write read) (f : X →o X) :
    IsLeast {x | f x ≤ x ∧ C.IsClosed (read x)} (boundaryFeedback C h f) := by
  let g : X →o X := ⟨fun x => f x ⊔ write (C (read x)), fun _ _ hxy =>
    sup_le_sup (f.monotone hxy) (h.monotone_l (C.monotone (h.monotone_u hxy)))⟩
  simp only [C.isClosed_iff_closure_le, ← h _ _, ← sup_le_iff]
  exact g.isLeast_lfp_le

/-- A surrounding system imposing only a constant floor reads the closure at that floor. -/
theorem boundaryFeedback_const (C : ClosureOperator A) (a : A) :
    boundaryFeedback C (show GaloisConnection id id from fun _ _ => Iff.rfl)
      (OrderHom.const A a) = C a := by
  apply (isLeast_boundaryFeedback C (show GaloisConnection id id from fun _ _ => Iff.rfl)
    (OrderHom.const A a)).unique
  exact ⟨⟨C.le_closure a, C.isClosed_closure a⟩, fun _ hx => C.closure_min hx.1 hx.2⟩

/-- Two closures are equal exactly when they give the same least surrounding values
for every attachment and monotone surrounding system. -/
theorem boundaryFeedback_eq_iff (C D : ClosureOperator A) :
    (∀ (Y : Type u) [CompleteLattice Y] {write : A → Y} {read : Y → A}
      (h : GaloisConnection write read) (f : Y →o Y),
      boundaryFeedback C h f = boundaryFeedback D h f) ↔ C = D := by
  constructor
  · intro he
    refine ClosureOperator.ext _ _ fun a => ?_
    rw [← boundaryFeedback_const C a, ← boundaryFeedback_const D a]
    exact he A _ _
  · rintro rfl
    intros
    rfl

namespace Transport

variable {V E P : Type*} {G : EdgeGraph V E} {F : V → Type*}
  [∀ v, CompleteLattice (F v)] {T : Transport G F} [DecidableEq V]

/-- Raising the lower data at all ports enforces exactly the requested inequalities.
Multiple names for one vertex impose simultaneous lower bounds. -/
theorem sup_portRequests_le_iff (lower : ∀ v, F v) (port : P → V)
    (z : ∀ p, F (port p)) (x : ∀ v, F v) :
    lower ⊔ (⨆ p, Function.update (⊥ : ∀ v, F v) (port p) (z p)) ≤ x ↔
      lower ≤ x ∧ ∀ p, z p ≤ x (port p) := by
  rw [sup_le_iff, iSup_le_iff]
  refine and_congr_right fun hl => forall_congr' fun p => ?_
  exact ⟨fun hu => (sup_update_bot_le_iff.1 (sup_le hl hu)).2,
    fun hp => le_sup_right.trans (sup_update_bot_le_iff.2 ⟨hl, hp⟩)⟩

/-- The least port values extending the requests to a lax section above the lower data. -/
def boundaryClosure (hmono : T.IsMonotone) (lower : ∀ v, F v) (port : P → V) :
    ClosureOperator (∀ p, F (port p)) :=
  ClosureOperator.ofPred
    (fun z p => T.leastLaxMajorant
      (lower ⊔ ⨆ q, Function.update (⊥ : ∀ v, F v) (port q) (z q)) (port p))
    (fun z => ∃ x, lower ≤ x ∧ T.IsLaxSection x ∧ ∀ p, x (port p) = z p)
    (fun z => ((sup_portRequests_le_iff lower port z _).1 (le_leastLaxMajorant _)).2)
    (fun z => ⟨_, ((sup_portRequests_le_iff lower port z _).1 (le_leastLaxMajorant _)).1,
      isLaxSection_leastLaxMajorant hmono _, fun _ => rfl⟩)
    (by
      rintro z y hzy ⟨x, hl, hx, he⟩ p
      exact (leastLaxMajorant_le ((sup_portRequests_le_iff lower port z x).2
        ⟨hl, fun q => (hzy q).trans_eq (he q).symm⟩) hx (port p)).trans_eq (he p))

/-- The closed port families are precisely the restrictions of lax sections above the data. -/
theorem isClosed_boundaryClosure_iff (hmono : T.IsMonotone)
    (lower : ∀ v, F v) (port : P → V) (z : ∀ p, F (port p)) :
    (boundaryClosure hmono lower port).IsClosed z ↔
      ∃ x, lower ≤ x ∧ T.IsLaxSection x ∧ ∀ p, x (port p) = z p :=
  Iff.rfl

/-- Eliminating a piece preserves the least surrounding values. The surrounding constraint
may involve extra variables and feedback from any of the ports. -/
theorem isLeast_boundaryFeedback (hmono : T.IsMonotone) (lower : ∀ v, F v)
    (port : P → V) {write : (∀ p, F (port p)) → X} {read : X → ∀ p, F (port p)}
    (h : GaloisConnection write read) (f : X →o X) :
    IsLeast {y | f y ≤ y ∧ ∃ x, lower ≤ x ∧ T.IsLaxSection x ∧
      ∀ p, x (port p) = read y p} (boundaryFeedback (boundaryClosure hmono lower port) h f) :=
  Maths.isLeast_boundaryFeedback _ h f

end Transport

end Maths
