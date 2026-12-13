/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.BoundaryClosure
public import Maths.Multitubes.RaisedEquilibria

/-!
# All equilibria at the boundary of a transport

A piece exposes the least response to each port request and the set of port tuples
of its equilibria with no additional requests. On complete chains these determine
the port tuples at every request. Each is the join of the least response with a
tuple from the unforced set.

A surrounding system contributes lower bounds at the shared ports and equations at its
private vertices. Its observations are the joint values at the ports and those private
vertices, with the internal vertices of the piece hidden.

## Main definitions

* `Maths.Transport.portEquilibria` projects the Bellman fixed points to the ports.
* `Maths.equilibriumResponse` combines a boundary closure and unforced port tuples.
* `Maths.equilibriumFeedback` imposes the surrounding equations on this response.

## Main results

* `Maths.Transport.equilibriumResponse_eq_portEquilibria` computes the port tuples after
  simultaneous requests.
* `Maths.Transport.mem_equilibriumFeedback_iff` eliminates the internal variables.
* `Maths.equilibriumFeedback_eq_iff` characterizes agreement in all contexts by equality
  of the two parts of the summary.
-/

@[expose] public section

namespace Maths

variable {A X : Type*} [CompleteLattice A]

/-- Join the least response with each of the original port tuples. -/
def equilibriumResponse (C : ClosureOperator A) (S : Set A) (u : A) : Set A :=
  {z | ∃ s ∈ S, z = C u ⊔ s}

/-- The possible values of the ports and external variables. The surrounding system
contributes `request` at the shared ports and imposes `external` at the other vertices. -/
def equilibriumFeedback (C : ClosureOperator A) (S : Set A)
    (request : A → X → A) (external : A → X → X) : Set (A × X) :=
  {p | p.1 ∈ equilibriumResponse C S (request p.1 p.2) ∧ external p.1 p.2 = p.2}

/-- If the unforced tuples have least element `C ⊥`, the least response is recovered
as the least element of each set of possible tuples. -/
theorem isLeast_equilibriumResponse {C : ClosureOperator A} {S : Set A}
    (h : IsLeast S (C ⊥)) (u : A) : IsLeast (equilibriumResponse C S u) (C u) :=
  ⟨⟨_, h.1, (sup_eq_left.mpr (C.monotone bot_le)).symm⟩,
    by rintro _ ⟨_, _, rfl⟩; exact le_sup_left⟩

/-- The response to the bottom request recovers the unforced tuples. -/
theorem equilibriumResponse_bot {C : ClosureOperator A} {S : Set A}
    (h : IsLeast S (C ⊥)) : equilibriumResponse C S ⊥ = S := by
  ext z
  refine ⟨?_, fun hz => ⟨z, hz, (sup_eq_right.mpr (h.2 hz)).symm⟩⟩
  rintro ⟨s, hs, rfl⟩
  rwa [sup_eq_right.mpr (h.2 hs)]

/-- Constant floors without private vertices recover both components of the summary. -/
theorem equilibriumResponse_eq_iff {C D : ClosureOperator A} {S R : Set A}
    (h : IsLeast S (C ⊥)) (k : IsLeast R (D ⊥)) :
    equilibriumResponse C S = equilibriumResponse D R ↔ C = D ∧ S = R := by
  constructor
  · intro he
    constructor
    · refine ClosureOperator.ext _ _ fun u => ?_
      have hl := isLeast_equilibriumResponse h u
      rw [he] at hl
      exact hl.unique (isLeast_equilibriumResponse k u)
    · rw [← equilibriumResponse_bot h, ← equilibriumResponse_bot k, he]
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Agreement on every surrounding system is equivalent to equality of the closure
and the unforced tuples. Even constant requests suffice to distinguish summaries. -/
theorem equilibriumFeedback_eq_iff {C D : ClosureOperator A} {S R : Set A}
    (h : IsLeast S (C ⊥)) (k : IsLeast R (D ⊥)) :
    (∀ (Y : Type*) (request : A → Y → A) (external : A → Y → Y),
      equilibriumFeedback C S request external = equilibriumFeedback D R request external) ↔
      C = D ∧ S = R := by
  constructor
  · intro he
    apply (equilibriumResponse_eq_iff h k).mp
    funext u
    ext z
    have ht := Set.ext_iff.mp (he PUnit (fun _ _ => u) (fun _ y => y)) (z, PUnit.unit)
    simpa only [equilibriumFeedback, Set.mem_ofPred_eq, and_true] using ht
  · rintro ⟨rfl, rfl⟩
    intros
    rfl

namespace Transport

variable {V E P : Type*} {G : EdgeGraph V E} {F : V → Type*}
  [∀ v, CompleteLinearOrder (F v)] {T : Transport G F}

/-- The port tuples realized by Bellman fixed points at the given lower data. -/
def portEquilibria (T : Transport G F) (lower : ∀ v, F v) (port : P → V) :
    Set (∀ p, F (port p)) :=
  {z | ∃ x, T.bellman lower x = x ∧ ∀ p, x (port p) = z p}

variable [DecidableEq V]

/-- The unforced port tuples have the baseline of the boundary closure as least element. -/
theorem isLeast_portEquilibria (hm : T.IsMonotone) (lower : ∀ v, F v) (port : P → V) :
    IsLeast (T.portEquilibria lower port) (boundaryClosure hm lower port ⊥) := by
  have he : boundaryClosure hm lower port ⊥ = fun p => T.leastLaxMajorant lower (port p) := by
    change (fun p => T.leastLaxMajorant
      (lower ⊔ ⨆ q, Function.update (⊥ : ∀ v, F v) (port q) ⊥) (port p)) = _
    have h : lower ⊔ (⨆ q, Function.update (⊥ : ∀ v, F v) (port q) ⊥) = lower :=
      le_antisymm ((sup_portRequests_le_iff lower port ⊥ _).mpr
        ⟨le_rfl, fun _ => bot_le⟩) le_sup_left
    rw [h]
  rw [he]
  refine ⟨⟨_, bellman_leastLaxMajorant hm lower, fun _ => rfl⟩, ?_⟩
  rintro z ⟨x, hx, hp⟩ p
  obtain ⟨hl, hs⟩ := bellman_le_iff.mp hx.le
  exact (leastLaxMajorant_le hl hs (port p)).trans_eq (hp p)

/-- Projecting all equilibria after raising the port floors gives precisely the response
computed from the two unforced summaries. -/
theorem equilibriumResponse_eq_portEquilibria (hm : T.IsMonotone) (lower : ∀ v, F v)
    (port : P → V) (u : ∀ p, F (port p)) :
    equilibriumResponse (boundaryClosure hm lower port) (T.portEquilibria lower port) u =
      T.portEquilibria
        (lower ⊔ ⨆ p, Function.update (⊥ : ∀ v, F v) (port p) (u p)) port := by
  ext z
  constructor
  · rintro ⟨s, ⟨y, hy, hs⟩, rfl⟩
    refine ⟨_, (bellman_sup_eq_iff_exists_fixed hm _ _ _).mpr ⟨y, hy, rfl⟩, fun p => ?_⟩
    rw [Pi.sup_apply, hs p]
    rfl
  · rintro ⟨x, hx, hp⟩
    obtain ⟨y, hy, rfl⟩ := (bellman_sup_eq_iff_exists_fixed hm _ _ _).mp hx
    exact ⟨fun p => y (port p), ⟨y, hy, fun _ => rfl⟩, funext fun p => (hp p).symm⟩

/-- In a surrounding system, the response condition is equivalent to the existence of
an internal Bellman equilibrium agreeing with the shared ports. -/
theorem mem_equilibriumFeedback_iff (hm : T.IsMonotone) (lower : ∀ v, F v) (port : P → V)
    (request : (∀ p, F (port p)) → X → ∀ p, F (port p))
    (external : (∀ p, F (port p)) → X → X) (z : ∀ p, F (port p)) (y : X) :
    (z, y) ∈ equilibriumFeedback (boundaryClosure hm lower port) (T.portEquilibria lower port)
      request external ↔
      (∃ x, T.bellman (lower ⊔ ⨆ p, Function.update (⊥ : ∀ v, F v) (port p)
        (request z y p)) x = x ∧ ∀ p, x (port p) = z p) ∧ external z y = y := by
  simp only [equilibriumFeedback, Set.mem_ofPred_eq, equilibriumResponse_eq_portEquilibria hm]
  rfl

end Transport

end Maths
