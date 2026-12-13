/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.BoundaryClosure

import Maths.Multitubes.BoundaryResponse

/-!
# Presenting a boundary closure by single-port responses

Place one edge between each ordered pair of ports. The edge sends its input to the target
coordinate of the closure of that single-port request. If simultaneous requests decompose as
joins of single-port responses, this transport realizes the original closure. On finitely many
ports with complete chain fibers, every monotone transport on the ports has this decomposition.

## Main definitions

* `Maths.closurePresentationGraph`: the graph of ordered port pairs.
* `Maths.closurePresentation`: the transport with single-port responses as edge maps.

## Main results

* `Maths.boundaryClosure_closurePresentation`: the canonical presentation realizes any closure
  that decomposes into single-port responses.
* `Maths.exists_boundaryClosure_eq_iff_eq_iSup`: on finitely many complete chains, the
  decomposition characterizes representability by a transport on the ports.
-/

@[expose] public section

namespace Maths

universe u

/-- The graph with one directed edge for each ordered pair of ports, including loops. -/
abbrev closurePresentationGraph (P : Type u) : EdgeGraph P (P × P) where
  source := Prod.fst
  target := Prod.snd

variable {P : Type u} [DecidableEq P] {B : P → Type*}

section CompleteLattice

variable [∀ p, CompleteLattice (B p)]

/-- Transport along `p → q` by imposing the input at `p` and reading the closure at `q`. -/
def closurePresentation (C : ClosureOperator (∀ p, B p)) :
    Transport (closurePresentationGraph P) B where
  edgeMap e x := C (Function.update ⊥ e.1 x) e.2

/-- The edge maps of the canonical presentation are monotone. -/
theorem closurePresentation_isMonotone (C : ClosureOperator (∀ p, B p)) :
    (closurePresentation C).IsMonotone := by
  intro e x y hxy
  exact C.monotone (Function.update_mono hxy) e.2

/-- A closure that decomposes into single-port responses is the boundary closure of the
canonical presentation, with bottom lower data and the identity port map. -/
theorem boundaryClosure_closurePresentation (C : ClosureOperator (∀ p, B p))
    (hC : ∀ z, C z = ⨆ p, C (Function.update ⊥ p (z p))) :
    Transport.boundaryClosure (closurePresentation_isMonotone C) ⊥ id = C := by
  apply ClosureOperator.ext_isClosed
  intro z
  rw [Transport.isClosed_boundaryClosure_iff, C.isClosed_iff_closure_le]
  constructor
  · rintro ⟨x, _, hx, he⟩
    have hxz : x = z := funext he
    subst x
    rw [hC z, iSup_le_iff]
    exact fun p q => hx (p, q)
  · intro hz
    refine ⟨z, bot_le, ?_, fun _ => rfl⟩
    intro e
    have hup : Function.update (⊥ : ∀ p, B p) e.1 (z e.1) ≤ z :=
      update_le_iff.2 ⟨le_rfl, fun _ _ => bot_le⟩
    exact (C.monotone hup e.2).trans (hz e.2)

end CompleteLattice

/-- On finitely many complete chain fibers, a closure is the boundary response of a monotone
transport on the ports exactly when it decomposes into single-port responses. -/
theorem exists_boundaryClosure_eq_iff_eq_iSup [Finite P] [∀ p, CompleteLinearOrder (B p)]
    (C : ClosureOperator (∀ p, B p)) :
    (∃ (E : Type u) (G : EdgeGraph P E) (T : Transport G B) (hm : T.IsMonotone)
      (lower : ∀ p, B p), Transport.boundaryClosure hm lower id = C) ↔
      ∀ z, C z = ⨆ p, C (Function.update ⊥ p (z p)) := by
  constructor
  · rintro ⟨E, G, T, hm, lower, rfl⟩ z
    exact Transport.boundaryClosure_eq_iSup_of_chain hm lower id z
  · intro hC
    exact ⟨P × P, closurePresentationGraph P, closurePresentation C,
      closurePresentation_isMonotone C, ⊥, boundaryClosure_closurePresentation C hC⟩

end Maths
