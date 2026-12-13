/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.BoundaryEquilibria
public import Maths.Multitubes.BoundaryPresentation
import Maths.Multitubes.BoundaryResponse
import Maths.Multitubes.RaisedMajorants

/-!
# Equilibria forced by a boundary closure

A port request can sustain its own value without the help of an incoming edge. Keeping
only responses strictly above the request at their target removes such support. The
resulting graph realizes the same closure whenever single-port responses suffice.
Its equilibria occur in every realization with distinct ports.

## Main definitions

* `Maths.strictPresentation` joins the consequences of single-port requests which
  strictly raise the target.

## Main results

* `Maths.boundaryClosure_strictPresentation` recovers the boundary closure.
* `Maths.Transport.portEquilibria_strictPresentation_subset` gives the least possible
  set of unforced port equilibria for this closure.
-/

@[expose] public section

noncomputable section

namespace Maths

variable {P : Type*} [DecidableEq P] {B : P → Type*} [∀ p, CompleteLinearOrder (B p)]

/-- An edge from `p` to `q` transmits the join of all responses to smaller or equal inputs
at `p` that strictly exceed the requested value at `q`. -/
def strictPresentation (C : ClosureOperator (∀ p, B p)) :
    Transport (closurePresentationGraph P) B where
  edgeMap e x := ⨆ (a : B e.1) (_ : a ≤ x)
    (_ : Function.update (⊥ : ∀ p, B p) e.1 a e.2 < C (Function.update ⊥ e.1 a) e.2),
      C (Function.update ⊥ e.1 a) e.2

/-- The set of contributing requests increases with the input. -/
theorem strictPresentation_isMonotone (C : ClosureOperator (∀ p, B p)) :
    (strictPresentation C).IsMonotone := by
  intro e x y hxy
  exact iSup_le fun a => iSup_le fun ha => le_iSup_of_le a
    (le_iSup_of_le (ha.trans hxy) le_rfl)

/-- A port tuple is lax for the strict presentation exactly when it is closed. -/
theorem isLaxSection_strictPresentation_iff (C : ClosureOperator (∀ p, B p))
    (hC : ∀ z, C z = ⨆ p, C (Function.update ⊥ p (z p))) (z : ∀ p, B p) :
    (strictPresentation C).IsLaxSection z ↔ C.IsClosed z := by
  rw [C.isClosed_iff_closure_le]
  constructor
  · intro hz
    rw [hC z]
    refine iSup_le fun p q => ?_
    have he : Function.update (⊥ : ∀ p, B p) p (z p) ≤ z :=
      update_le_iff.2 ⟨le_rfl, fun _ _ => bot_le⟩
    rcases lt_or_ge (Function.update (⊥ : ∀ p, B p) p (z p) q)
        (C (Function.update ⊥ p (z p)) q) with h | h
    · refine le_trans ?_ (hz (p, q))
      refine le_iSup_of_le (z p) (le_iSup_of_le le_rfl ?_)
      exact le_iSup (fun _ : Function.update (⊥ : ∀ p, B p) p (z p) q <
        C (Function.update ⊥ p (z p)) q => C (Function.update ⊥ p (z p)) q) h
    · exact h.trans (he q)
  · intro hz e
    refine iSup_le fun a => iSup_le fun ha => iSup_le fun _ => ?_
    have he : Function.update (⊥ : ∀ p, B p) e.1 a ≤ z :=
      update_le_iff.2 ⟨ha, fun _ _ => bot_le⟩
    exact (C.monotone he e.2).trans (hz e.2)

/-- If single-port requests suffice, retaining only strict contributions preserves
the entire least-response map. -/
theorem boundaryClosure_strictPresentation (C : ClosureOperator (∀ p, B p))
    (hC : ∀ z, C z = ⨆ p, C (Function.update ⊥ p (z p))) :
    Transport.boundaryClosure (strictPresentation_isMonotone C) ⊥ id = C := by
  apply ClosureOperator.ext_isClosed
  intro z
  rw [Transport.isClosed_boundaryClosure_iff, ← isLaxSection_strictPresentation_iff C hC]
  refine ⟨?_, fun hz => ⟨z, bot_le, hz, fun _ => rfl⟩⟩
  rintro ⟨x, _, hx, he⟩
  exact (show x = z from funext he) ▸ hx

namespace Transport

variable {V E : Type*} {G : EdgeGraph V E} {F : V → Type*} [∀ v, CompleteLinearOrder (F v)]
  [DecidableEq V] {T : Transport G F}

private theorem strictContribution_le (hm : T.IsMonotone) (lower : ∀ v, F v)
    (port : P → V) (hi : Function.Injective port) (x : ∀ v, F v)
    (hx : T.bellman lower x ≤ x) (p q : P) (a : F (port p)) (ha : a ≤ x (port p))
    (hlt : Function.update (⊥ : ∀ p, F (port p)) p a q <
      boundaryClosure hm lower port (Function.update ⊥ p a) q) :
    boundaryClosure hm lower port (Function.update ⊥ p a) q ≤ T.bellman lower x (port q) := by
  rw [boundaryClosure_single] at hlt ⊢
  let u := Function.update (⊥ : ∀ v, F v) (port p) a
  let y := T.leastLaxMajorant (lower ⊔ u)
  have hy : y ≤ x := leastLaxMajorant_sup_update_le hx ha
  have hu : u (port q) < y (port q) := by
    by_cases he : q = p
    · subst q
      simpa [u, y] using hlt
    · simpa [u, y, Function.update_of_ne he, Function.update_of_ne (hi.ne he)] using hlt
  have hs : y ≤ u ⊔ T.bellman lower y := by
    have h := bellman_leastLaxMajorant hm (lower ⊔ u)
    change T.bellman (lower ⊔ u) y = y at h
    rw [bellman, sup_comm lower, sup_assoc] at h
    exact h.ge
  exact ((le_sup_iff.mp (hs (port q))).resolve_left hu.not_ge).trans
    (hm.monotone_bellman lower hy (port q))

/-- Every equilibrium of the strict presentation extends to an equilibrium in the piece.
Distinct ports and decomposition of the closure are sufficient. -/
theorem portEquilibria_strictPresentation_subset (hm : T.IsMonotone) (lower : ∀ v, F v)
    (port : P → V) (hi : Function.Injective port)
    (hC : ∀ z, boundaryClosure hm lower port z =
      ⨆ p, boundaryClosure hm lower port (Function.update ⊥ p (z p))) :
    (strictPresentation (boundaryClosure hm lower port)).portEquilibria ⊥ id ⊆
      T.portEquilibria lower port := by
  rintro z ⟨w, hw, he⟩
  have hwz : w = z := funext he
  subst w
  let C := boundaryClosure hm lower port
  have hc : C.IsClosed z := (isLaxSection_strictPresentation_iff C hC z).mp
    (bellman_le_iff.mp hw.le).2
  let r := ⨆ p, Function.update (⊥ : ∀ v, F v) (port p) (z p)
  let x := T.leastLaxMajorant (lower ⊔ r)
  have hp : ∀ p, x (port p) = z p := fun p => congrFun hc.closure_eq p
  have hx : T.bellman lower x ≤ x := bellman_le_iff.mpr
    ⟨le_sup_left.trans (le_leastLaxMajorant _), isLaxSection_leastLaxMajorant hm _⟩
  have hz : z ≤ fun q => T.bellman lower x (port q) := by
    apply hw.ge.trans
    refine sup_le bot_le (incomingSup_le_iff.mpr fun e => ?_)
    refine iSup_le fun a => iSup_le fun ha => iSup_le fun hlt => ?_
    exact strictContribution_le hm lower port hi x hx e.1 e.2 a
      (ha.trans_eq (hp e.1).symm) hlt
  refine ⟨x, le_antisymm hx ?_, hp⟩
  have hr : r ≤ T.bellman lower x :=
    le_sup_right.trans ((sup_portRequests_le_iff lower port z _).mpr ⟨le_sup_left, hz⟩)
  have h := bellman_leastLaxMajorant hm (lower ⊔ r)
  change T.bellman (lower ⊔ r) x = x at h
  rw [bellman, sup_comm lower, sup_assoc] at h
  exact h.ge.trans (sup_le hr le_rfl)

end Transport

end Maths
