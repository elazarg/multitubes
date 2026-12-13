/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.BoundaryResponse
public import Maths.Multitubes.PortGenerators
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Antichain

/-!
# Hidden vertices required by port generators

A hidden generator is a join-irreducible port equilibrium that is distinct from every
single-port response. In a finite transport on complete chains, each such tuple arises from
a raised majorant whose base is a hidden vertex. At any one base the raised majorants increase
with the raised value. Thus an antichain of hidden generators needs at least as many hidden
vertices as it has members.

## Main definitions

* `Maths.IsHiddenGenerator`: a port generator distinct from every single-port response.

## Main results

* `Maths.Transport.exists_hiddenBase_of_isHiddenGenerator`: realization at a hidden base.
* `Maths.Transport.exists_hiddenGenerator_assignment`: an assignment to hidden vertices in
  which any two tuples assigned the same base are comparable.
* `Maths.Transport.finite_ncard_le_hiddenVertices_of_isAntichain_hiddenGenerators`: an
  antichain of hidden generators is finite and bounded by the number of hidden vertices.
-/

@[expose] public section

namespace Maths

/-- A hidden generator is a port generator distinct from every single-port response. -/
def IsHiddenGenerator {P : Type*} {B : P → Type*} [DecidableEq P]
    [∀ p, CompleteLattice (B p)] (C : ClosureOperator (∀ p, B p))
    (S : Set (∀ p, B p)) (z : ∀ p, B p) : Prop :=
  IsPortGenerator S z ∧ ∀ (p : P) (a : B p), C (Function.update ⊥ p a) ≠ z

namespace Transport

variable {V E P : Type*} {G : EdgeGraph V E} {F : V → Type*} {T : Transport G F}
  [∀ v, CompleteLinearOrder (F v)] [Finite V] [Finite E] [DecidableEq V] [DecidableEq P]

/-- A hidden generator is the port tuple of a raised majorant based at a vertex outside the
range of the ports. -/
theorem exists_hiddenBase_of_isHiddenGenerator (hm : T.IsMonotone) (lower : ∀ v, F v)
    (port : P → V) {z : ∀ p, F (port p)}
    (hz : IsHiddenGenerator (boundaryClosure hm lower port) (T.portEquilibria lower port) z) :
    ∃ v ∉ Set.range port, ∃ a : F v,
      ∀ p, T.leastLaxMajorant (lower ⊔ Function.update ⊥ v a) (port p) = z p := by
  obtain ⟨g, hg, hport⟩ := exists_tightRaisedMajorant_of_isPortGenerator hm lower port hz.1
  obtain ⟨x, -, v, -, -, rfl⟩ := hg
  refine ⟨v, ?_, x v, hport⟩
  rintro ⟨p, rfl⟩
  apply hz.2 p (x (port p))
  funext q
  exact (boundaryClosure_single hm lower port p (x (port p)) q).trans (hport q)

/-- Each hidden generator can be assigned a hidden base that realizes its tuple. Two tuples
assigned the same base are comparable. -/
theorem exists_hiddenGenerator_assignment (hm : T.IsMonotone) (lower : ∀ v, F v)
    (port : P → V) :
    ∃ base : {z // IsHiddenGenerator (boundaryClosure hm lower port)
        (T.portEquilibria lower port) z} → {v // v ∉ Set.range port},
      (∀ z, ∃ a : F (base z).val,
        ∀ p, T.leastLaxMajorant (lower ⊔ Function.update ⊥ (base z).val a) (port p) = z.val p) ∧
      ∀ z w, base z = base w → z.val ≤ w.val ∨ w.val ≤ z.val := by
  let H := {z // IsHiddenGenerator (boundaryClosure hm lower port) (T.portEquilibria lower port) z}
  have hex (z : H) : ∃ v : {v // v ∉ Set.range port}, ∃ a : F v.val,
      ∀ p, T.leastLaxMajorant (lower ⊔ Function.update ⊥ v.val a) (port p) = z.val p := by
    obtain ⟨v, hv, a, ha⟩ := exists_hiddenBase_of_isHiddenGenerator hm lower port z.property
    exact ⟨⟨v, hv⟩, a, ha⟩
  choose base value hvalue using hex
  refine ⟨base, fun z => ⟨value z, hvalue z⟩, fun z w he => ?_⟩
  have hw : ∃ b : F (base z).val,
      ∀ p, T.leastLaxMajorant (lower ⊔ Function.update ⊥ (base z).val b) (port p) = w.val p := by
    rw [he]
    exact ⟨value w, hvalue w⟩
  obtain ⟨b, hb⟩ := hw
  rcases le_total (value z) b with h | h
  · left
    intro p
    rw [← hvalue z p, ← hb p]
    exact leastLaxMajorant_sup_update_mono hm lower _ h (port p)
  · right
    intro p
    rw [← hb p, ← hvalue z p]
    exact leastLaxMajorant_sup_update_mono hm lower _ h (port p)

/-- Every antichain of hidden generators is finite, with at most one member per hidden
vertex. -/
theorem finite_ncard_le_hiddenVertices_of_isAntichain_hiddenGenerators (hm : T.IsMonotone)
    (lower : ∀ v, F v) (port : P → V) {A : Set (∀ p, F (port p))}
    (hA : IsAntichain (· ≤ ·) A)
    (hh : ∀ z ∈ A,
      IsHiddenGenerator (boundaryClosure hm lower port) (T.portEquilibria lower port) z) :
    A.Finite ∧ A.ncard ≤ {v | v ∉ Set.range port}.ncard := by
  obtain ⟨base, -, hcomp⟩ := exists_hiddenGenerator_assignment hm lower port
  let assign (z : A) := base ⟨z.val, hh z.val z.property⟩
  have hinj : Function.Injective assign := by
    intro z w he
    apply Subtype.ext
    rcases hcomp ⟨z.val, hh z.val z.property⟩ ⟨w.val, hh w.val w.property⟩ he with h | h
    · exact hA.eq z.property w.property h
    · exact hA.eq' z.property w.property h
  have := Finite.of_injective assign hinj
  exact ⟨A.toFinite, Nat.card_le_card_of_injective assign hinj⟩

end Transport

end Maths
