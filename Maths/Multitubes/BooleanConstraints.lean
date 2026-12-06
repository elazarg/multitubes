/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.RelationalSymmetry
import Mathlib.Order.Antisymmetrization
import Mathlib.Order.Extension.Linear

/-!
# Closed-walk certificates for binary Boolean constraints

A forbidden Boolean pair gives two implications, one in each orientation. Walk implications
compose, and mutual implication partitions literals into ordered classes. A linear extension
selects the later literal at each vertex, provided the two literals lie in distinct classes.
This argument also applies to infinite graphs.

## Main definitions

* `Maths.RelationTransport.WalkImplies` means that some walk forces the stated terminal value
  whenever its initial value is realized.

## Main results

* `Maths.RelationTransport.exists_booleanSection_iff_closed_walks` characterizes satisfiability
  by a common diagonal value at each vertex of the symmetrization.
* `Maths.RelationTransport.no_booleanSection_iff_two_closed_walks` gives a pair of finite
  closed walks at one vertex as a certificate of inconsistency.

## References

* B. Aspvall, M. F. Plass and R. E. Tarjan, *A linear-time algorithm for testing the truth of
  certain quantified Boolean formulas*, Inform. Process. Lett. 8 (1979), 121–123,
  doi:10.1016/0020-0190(79)90002-4, for the finite implication-graph criterion.
-/

@[expose] public section

namespace Maths.RelationTransport

open scoped SetRel

variable {V E : Type*} {G : EdgeGraph V E} (T : RelationTransport G fun _ => Bool)

/-- A walk from the first literal forces the value of the second literal at its endpoint.
A walk with no realization from the initial value also gives an implication. -/
def WalkImplies (s t : V × Bool) : Prop :=
  ∃ p : G.Walk s.1 t.1, ∀ b, s.2 ~[T.walkRelation p] b → b = t.2

/-- The empty walk forces its initial value. -/
theorem WalkImplies.refl (s : V × Bool) : T.WalkImplies s s :=
  ⟨.nil, fun _ h => Eq.symm h⟩

/-- Concatenation composes walk implications. -/
theorem WalkImplies.trans {s t u : V × Bool}
    (h : T.WalkImplies s t) (k : T.WalkImplies t u) : T.WalkImplies s u := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := k
  refine ⟨p.append q, fun b hb => ?_⟩
  rw [walkRelation_append] at hb
  obtain ⟨c, hc, hcb⟩ := hb
  exact hq b (hp c hc ▸ hcb)

private theorem walkImplies_of_forbidden (e : E) (a b : Bool)
    (h : ¬ a ~[T.edgeRelation e] b) : T.WalkImplies (G.source e, a) (G.target e, !b) := by
  refine ⟨.singleton e, fun c hc => ?_⟩
  simp only [EdgeGraph.Walk.singleton, walkRelation, SetRel.id_comp] at hc
  cases b <;> cases c <;> first | rfl | exact (h hc).elim

/-- A Boolean section exists exactly when at every vertex one value survives every closed walk
read with converse relations on backward edges. -/
theorem exists_booleanSection_iff_closed_walks :
    (∃ x, T.IsSection x) ↔ ∀ v, ∃ a : Bool, ∀ p : G.symmetrization.Walk v v,
      a ~[T.symmetrization.walkRelation p] a := by
  classical
  constructor
  · rintro ⟨x, hx⟩ v
    exact ⟨x v, fun p => ((T.isSection_symmetrization_iff x).2 hx).walkRelation p⟩
  intro h
  let : Preorder (V × Bool) :=
    { le := T.symmetrization.WalkImplies
      le_refl := WalkImplies.refl T.symmetrization
      le_trans := fun _ _ _ => WalkImplies.trans T.symmetrization }
  let rank (v : V) (b : Bool) :=
    toLinearExtension (toAntisymmetrization (α := V × Bool) (· ≤ ·) (v, b))
  have mono {v w : V} {a b : Bool} (hab : T.symmetrization.WalkImplies (v, a) (w, b)) :
      rank v a ≤ rank w b := toLinearExtension.monotone hab
  have distinct (v : V) : rank v false ≠ rank v true := by
    intro heq
    obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ :=
      (toAntisymmetrization_eq (α := V × Bool) (· ≤ ·) (v, false) (v, true)).1 heq
    obtain ⟨a, ha⟩ := h v
    cases a with
    | false => exact Bool.false_ne_true (hp false (ha p))
    | true => exact Ne.symm Bool.false_ne_true (hq true (ha q))
  let x (v : V) := decide (rank v false < rank v true)
  have earlier (v : V) : rank v (!(x v)) < rank v (x v) := by
    by_cases hv : rank v false < rank v true
    · simp [x, hv]
    · simpa [x, hv] using lt_of_le_of_ne (le_of_not_gt hv) (distinct v).symm
  refine ⟨x, fun e => ?_⟩
  by_contra forbidden
  have forward := T.symmetrization.walkImplies_of_forbidden (e, false) _ _ forbidden
  have backward := T.symmetrization.walkImplies_of_forbidden (e, true)
    (x (G.target e)) (x (G.source e)) forbidden
  exact (lt_irrefl _)
    (((earlier (G.source e)).trans_le (mono forward)).trans_le
      ((earlier (G.target e)).le.trans (mono backward)))

/-- Inconsistency has a certificate consisting of one closed walk excluding each Boolean value
at the same vertex. The two walks may differ. -/
theorem no_booleanSection_iff_two_closed_walks :
    (¬ ∃ x, T.IsSection x) ↔ ∃ v, ∃ p q : G.symmetrization.Walk v v,
      ¬ false ~[T.symmetrization.walkRelation p] false ∧
      ¬ true ~[T.symmetrization.walkRelation q] true := by
  classical
  rw [exists_booleanSection_iff_closed_walks]
  simp only [Bool.exists_bool, not_forall, not_or]
  grind

end Maths.RelationTransport
