/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.BoundaryEquilibria
public import Maths.Multitubes.RaisedMajorants

/-!
# Join-irreducible port equilibria

Every Bellman fixed point of a finite monotone transport on complete chains is a finite join
of raised majorants at tight cycle vertices, with the least fixed point as the empty join.
Restriction to the ports preserves binary joins. A nonminimal port tuple that is
join-irreducible among the port equilibria is therefore the restriction of one raised majorant.

## Main definitions

* `Maths.IsPortGenerator`: a nonminimal, relatively join-irreducible member of a set of tuples.

## Main results

* `Maths.Transport.exists_tightRaisedMajorant_of_isPortGenerator`: a port generator is realized
  by a single raised majorant at a tight cycle vertex.
-/

@[expose] public section

namespace Maths

/-- A port generator belongs to the set, lies strictly above another member, and is
join-irreducible with respect to binary joins of members. -/
def IsPortGenerator {A : Type*} [SemilatticeSup A] (S : Set A) (z : A) : Prop :=
  z ∈ S ∧ (∃ y ∈ S, y < z) ∧ ∀ a ∈ S, ∀ b ∈ S, z = a ⊔ b → z = a ∨ z = b

namespace Transport

variable {V E P : Type*} {G : EdgeGraph V E} {F : V → Type*} {T : Transport G F}
  [∀ v, CompleteLinearOrder (F v)]

/-- Each port generator of a finite monotone transport on complete chains is the port tuple
of a single raised majorant at a tight cycle vertex. -/
theorem exists_tightRaisedMajorant_of_isPortGenerator [Finite V] [Finite E] [DecidableEq V]
    (hm : T.IsMonotone) (lower : ∀ v, F v) (port : P → V) {z : ∀ p, F (port p)}
    (hz : IsPortGenerator (T.portEquilibria lower port) z) :
    ∃ g ∈ T.tightRaisedMajorants lower, ∀ p, g (port p) = z p := by
  classical
  obtain ⟨x, hx, hports⟩ := hz.1
  let X := {y // T.bellman lower y = y}
  let := fixedPointsSemilatticeSup hm lower
  let := fixedPointsOrderBot hm lower
  let read (y : X) (p : P) := y.val (port p)
  have hread (y : X) : read y ∈ T.portEquilibria lower port := ⟨y.val, y.property, fun _ => rfl⟩
  have hread_sup (a b : X) : read (a ⊔ b) = read a ⊔ read b := rfl
  have hne : read ⊥ ≠ z := by
    intro he
    obtain ⟨other, ⟨y, hy, hpy⟩, hlt⟩ := hz.2.1
    apply hlt.not_ge
    rw [← he]
    have hle : (⊥ : X) ≤ (⟨y, hy⟩ : X) := bot_le
    exact fun p => (hle (port p)).trans_eq (hpy p)
  obtain ⟨family, hfamily, hsup⟩ := exists_finset_sup_eq hm (⟨x, hx⟩ : X)
  have hproject : read (family.sup id) = z := by
    rw [hsup]
    exact funext hports
  suffices ∀ s : Finset X, read (s.sup id) = z → ∃ g ∈ s, read g = z by
    obtain ⟨g, hg, hgz⟩ := this family hproject
    exact ⟨g.val, hfamily hg, congrFun hgz⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro h
    exact (hne (by simpa only [Finset.sup_empty] using h)).elim
  | @insert a s ha ih =>
    intro h
    simp only [Finset.sup_insert, id_eq, hread_sup] at h
    rcases hz.2.2 (read a) (hread a) (read (s.sup id)) (hread _) h.symm with haz | hsz
    · exact ⟨a, Finset.mem_insert_self _ _, haz.symm⟩
    · obtain ⟨g, hg, hgz⟩ := ih hsz.symm
      exact ⟨g, Finset.mem_insert_of_mem hg, hgz⟩

end Transport

end Maths
