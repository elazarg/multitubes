/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.BoundaryClosure

/-!
# Realizing a closure operator at the boundary of a transport

A closure operator on a product of complete lattices is the boundary closure of a monotone
transport. Each factor has one port, and an additional vertex carries the product. Its value
dominates the port tuple, and each port dominates the corresponding coordinate of the closure
of the additional vertex. Hence a port tuple extends to a lax section exactly when it is closed.

## Main definitions

* `Maths.Transport.boundaryRealizationGraph` and `Maths.Transport.boundaryRealizationFiber`:
  the port vertices and the additional product vertex.
* `Maths.Transport.boundaryRealizationTransport`: the transport imposing closure on the ports.

## Main results

* `Maths.Transport.boundaryClosure_boundaryRealizationTransport`: its boundary closure is the
  original closure operator.
-/

@[expose] public section

namespace Maths.Transport

universe u

variable {P : Type u}

/-- Each port has one edge to the product vertex and one edge back. -/
abbrev boundaryRealizationGraph (P : Type u) : EdgeGraph (Option P) (P ⊕ P) where
  source := Sum.elim some (fun _ => none)
  target := Sum.elim (fun _ => none) some

/-- The ports carry the factors, and the additional vertex carries their product. -/
def boundaryRealizationFiber (B : P → Type u) : Option P → Type u
  | none => ∀ p, B p
  | some p => B p

/-- All fibers of the realization are complete lattices. -/
instance instCompleteLatticeBoundaryRealizationFiber (B : P → Type u)
    [∀ p, CompleteLattice (B p)] (v : Option P) :
    CompleteLattice (boundaryRealizationFiber B v) :=
  match v with
  | none => inferInstanceAs (CompleteLattice (∀ p, B p))
  | some p => inferInstanceAs (CompleteLattice (B p))

variable {B : P → Type u} [∀ p, CompleteLattice (B p)] [DecidableEq P]

/-- Edges to the product vertex write one coordinate, with bottom elsewhere. Edges back to
the ports read one coordinate of the closure of the product value. -/
def boundaryRealizationTransport (C : ClosureOperator (∀ p, B p)) :
    Transport (boundaryRealizationGraph P) (boundaryRealizationFiber B) where
  edgeMap
    | .inl p => fun a => Function.update (⊥ : ∀ q, B q) p a
    | .inr p => fun x => C x p

/-- A singleton update and a coordinate of a closure operator are monotone. -/
theorem isMonotone_boundaryRealizationTransport (C : ClosureOperator (∀ p, B p)) :
    (boundaryRealizationTransport C).IsMonotone := by
  intro e
  cases e with
  | inl p => exact Function.update_mono (f := (⊥ : ∀ q, B q)) (i := p)
  | inr p => exact fun _ _ h => C.monotone h p

/-- The boundary closure at the original ports, with bottom lower data, is exactly `C`. -/
theorem boundaryClosure_boundaryRealizationTransport (C : ClosureOperator (∀ p, B p)) :
    boundaryClosure (isMonotone_boundaryRealizationTransport C)
      (⊥ : ∀ v, boundaryRealizationFiber B v) some = C := by
  apply ClosureOperator.ext_isClosed
  intro z
  rw [isClosed_boundaryClosure_iff]
  constructor
  · rintro ⟨x, -, hx, hport⟩
    have hle : z ≤ x none := fun p => by
      have he : Function.update (⊥ : ∀ q, B q) p (x (some p)) ≤ x none := hx (.inl p)
      exact (hport p).symm.le.trans (update_le_iff.1 he).1
    apply C.isClosed_iff_closure_le.2
    intro p
    have he : C (x none) p ≤ x (some p) := hx (.inr p)
    exact (C.monotone hle p).trans (he.trans_eq (hport p))
  · intro hz
    let x : (v : Option P) → boundaryRealizationFiber B v
      | none => z
      | some p => z p
    refine ⟨x, bot_le, ?_, fun _ => rfl⟩
    intro e
    cases e with
    | inl p =>
      change Function.update (⊥ : ∀ q, B q) p (z p) ≤ z
      exact update_le_iff.2 ⟨le_rfl, fun _ _ => bot_le⟩
    | inr p =>
      change C z p ≤ z p
      exact (C.isClosed_iff_closure_le.1 hz) p

end Maths.Transport
