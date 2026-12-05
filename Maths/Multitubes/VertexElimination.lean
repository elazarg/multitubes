/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.Relational
public import Maths.Multitubes.RelationElimination
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Fin

/-!
# Exact variable elimination for ordered binary constraints

Eliminating a vertex intersects its domain with the diagonal of its loop relation. For
each pair of surviving vertices, compose their incoming and outgoing constraints through
this restricted domain. Nested upper and lower sets make these binary projections exact.
Repeating the operation yields a feasibility criterion on arbitrary chains.

## Main definitions

* `Maths.BinaryConstraintSystem`: unary domains and a relation for each ordered pair.
* `Maths.BinaryConstraintSystem.eliminate`: project away the first coordinate.
* `Maths.BinaryConstraintSystem.residuesNonempty`: nonemptiness of the successive loop residues.

## Main results

* `Maths.BinaryConstraintSystem.exists_first_iff`: an assignment of surviving coordinates
  extends precisely when the loop residue is nonempty and the projected constraints hold.
* `Maths.BinaryConstraintSystem.exists_solution_iff_residuesNonempty`: elimination of all
  coordinates is equivalent to feasibility.
-/

@[expose] public section

namespace Maths

/-- Unary domains and binary constraints. A missing edge is represented by the full relation,
and parallel edges by intersection. -/
structure BinaryConstraintSystem {V : Type*} (F : V → Type*) where
  /-- Admissible values at each vertex. -/
  domain : ∀ v, Set (F v)
  /-- Constraint for an ordered pair of vertices. -/
  rel : ∀ u v, F u → F v → Prop

namespace BinaryConstraintSystem

variable {V E : Type*} {F : V → Type*}

/-- A solution satisfies all domains and all binary constraints. -/
def IsSolution (S : BinaryConstraintSystem F) (x : ∀ v, F v) : Prop :=
  (∀ v, x v ∈ S.domain v) ∧ ∀ u v, S.rel u v (x u) (x v)

/-- Each constraint persists on decreasing its source or increasing its target. -/
def IsOrdered [∀ v, Preorder (F v)] (S : BinaryConstraintSystem F) : Prop :=
  ∀ u v ⦃a a' : F u⦄ ⦃b b' : F v⦄, a' ≤ a → b ≤ b' → S.rel u v a b → S.rel u v a' b'

/-- Collect all edge relations between each ordered pair, retaining the given domains. -/
def ofRelationTransport {G : EdgeGraph V E} (T : RelationTransport G F) (D : ∀ v, Set (F v)) :
    BinaryConstraintSystem F where
  domain := D
  rel u v a b := ∀ (e : E) (hu : u = G.source e) (hv : v = G.target e),
    (fiberCast F hu a, fiberCast F hv b) ∈ T.edgeRelation e

/-- Collecting parallel edges preserves exactly the sections in the given domains. -/
theorem isSolution_ofRelationTransport_iff {G : EdgeGraph V E} (T : RelationTransport G F)
    (D : ∀ v, Set (F v)) (x : ∀ v, F v) :
    (ofRelationTransport T D).IsSolution x ↔ (∀ v, x v ∈ D v) ∧ T.IsSection x := by
  refine and_congr_right fun _ => ⟨fun h e => h _ _ e rfl rfl, ?_⟩
  rintro h _ _ e rfl rfl
  exact h e

/-- Collecting parallel edges preserves the order properties of their relations. -/
theorem isOrdered_ofRelationTransport [∀ v, Preorder (F v)] {G : EdgeGraph V E}
    (T : RelationTransport G F) (D : ∀ v, Set (F v))
    (h : ∀ e, ∀ {a a' : F (G.source e)} {b b' : F (G.target e)},
      a' ≤ a → b ≤ b' → (a, b) ∈ T.edgeRelation e → (a', b') ∈ T.edgeRelation e) :
    (ofRelationTransport T D).IsOrdered := by
  rintro u v a a' b b' ha hb hr e rfl rfl
  exact h e ha hb (hr e rfl rfl)

/-- The values allowed by both the domain and the loops at a vertex. -/
def residue (S : BinaryConstraintSystem F) (v : V) : Set (F v) :=
  {t | t ∈ S.domain v ∧ S.rel v v t t}

section Fin

variable {n : ℕ} {F : Fin (n + 1) → Type*} (S : BinaryConstraintSystem F)

/-- Retain each original constraint and adjoin the relation composed through the residue
at the eliminated vertex. -/
def eliminate : BinaryConstraintSystem (fun i : Fin n => F i.succ) where
  domain i := S.domain i.succ
  rel i j a b := S.rel i.succ j.succ a b ∧ ∃ t ∈ S.residue 0,
    S.rel i.succ 0 a t ∧ S.rel 0 j.succ t b

/-- The projected binary relations inherit both order properties. -/
theorem IsOrdered.eliminate [∀ v, Preorder (F v)] {S : BinaryConstraintSystem F}
    (h : S.IsOrdered) : S.eliminate.IsOrdered := by
  rintro i j a a' b b' ha hb ⟨hold, t, ht, hin, hout⟩
  exact ⟨h _ _ ha hb hold, t, ht, h _ _ ha le_rfl hin, h _ _ le_rfl hb hout⟩

/-- An assignment of the remaining coordinates lifts to a solution precisely when it
satisfies the projected constraints and the eliminated residue is nonempty. -/
theorem exists_first_iff [∀ v, LinearOrder (F v)] (h : S.IsOrdered) (x : ∀ i : Fin n, F i.succ) :
    (∃ t, S.IsSolution (Fin.cons t x)) ↔ (S.residue 0).Nonempty ∧ S.eliminate.IsSolution x := by
  constructor
  · rintro ⟨t, hd, hr⟩
    have ht : t ∈ S.residue 0 := ⟨hd 0, hr 0 0⟩
    exact ⟨⟨t, ht⟩, fun i => hd i.succ, fun i j =>
      ⟨hr i.succ j.succ, t, ht, hr i.succ 0, hr 0 j.succ⟩⟩
  rintro ⟨hne, hd, hr⟩
  have hw : ∃ t ∈ S.residue 0, (∀ i, S.rel (Fin.succ i) 0 (x i) t) ∧
      ∀ j, S.rel 0 (Fin.succ j) t (x j) := by
    cases isEmpty_or_nonempty (Fin n) with
    | inl hempty =>
      obtain ⟨t, ht⟩ := hne
      exact ⟨t, ht, fun i => isEmptyElim i, fun j => isEmptyElim j⟩
    | inr hnonempty =>
      exact (RelationTransport.exists_mem_all_iff_forall_exists_mem_pair (S.residue 0)
        (fun i : Fin n => {t | S.rel i.succ 0 (x i) t})
        (fun j : Fin n => {t | S.rel 0 j.succ t (x j)})
        (fun i _ _ hab => h _ _ le_rfl hab) (fun j _ _ hab => h _ _ hab le_rfl)).2
        fun i j => (hr i j).2
  obtain ⟨t, ⟨ht, hloop⟩, hin, hout⟩ := hw
  refine ⟨t, Fin.forall_fin_succ.2 ⟨ht, hd⟩, ?_⟩
  exact Fin.forall_fin_succ.2 ⟨Fin.forall_fin_succ.2 ⟨hloop, hout⟩,
    fun i => Fin.forall_fin_succ.2 ⟨hin i, fun j => (hr i j).1⟩⟩

end Fin

/-- Nonemptiness of the successive unary residues as all coordinates are eliminated. -/
def residuesNonempty : {n : ℕ} → {F : Fin n → Type*} → BinaryConstraintSystem F → Prop
  | 0, _, _ => True
  | _ + 1, _, S => (S.residue 0).Nonempty ∧ residuesNonempty S.eliminate

/-- On chain fibers the successive residue tests are necessary and sufficient for feasibility.
A witness at each elimination step extends the assignment on the surviving vertices. -/
theorem exists_solution_iff_residuesNonempty {n : ℕ} {F : Fin n → Type*} [∀ v, LinearOrder (F v)]
    (S : BinaryConstraintSystem F) (h : S.IsOrdered) :
    (∃ x, S.IsSolution x) ↔ S.residuesNonempty := by
  induction n with
  | zero =>
    exact ⟨fun _ => trivial, fun _ => ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩
  | succ n ih =>
    change _ ↔ (S.residue 0).Nonempty ∧ S.eliminate.residuesNonempty
    rw [← ih S.eliminate h.eliminate]
    constructor
    · rintro ⟨x, hx⟩
      have hp := (S.exists_first_iff h (fun i => x i.succ)).1
        ⟨x 0, by change S.IsSolution (Fin.cons (x 0) (Fin.tail x)); rwa [Fin.cons_self_tail]⟩
      exact ⟨hp.1, _, hp.2⟩
    · rintro ⟨hne, x, hx⟩
      obtain ⟨t, ht⟩ := (S.exists_first_iff h x).2 ⟨hne, hx⟩
      exact ⟨_, ht⟩

/-- For a monotone transport on finitely many chain fibers, the loop residue tests on its lax
edge relations are equivalent to existence of a lax section, even with prescribed domains. -/
theorem exists_isLaxSection_iff_residuesNonempty {n : ℕ} {F : Fin n → Type*}
    [∀ v, LinearOrder (F v)] {G : EdgeGraph (Fin n) E} (T : Transport G F) (hm : T.IsMonotone)
    (D : ∀ v, Set (F v)) :
    (∃ x, (∀ v, x v ∈ D v) ∧ T.IsLaxSection x) ↔
      residuesNonempty
        (ofRelationTransport (RelationTransport.ofSectionFor T (fun _ => (· ≤ ·))) D) := by
  let R := RelationTransport.ofSectionFor T (fun _ => (· ≤ ·))
  have ho : (ofRelationTransport R D).IsOrdered :=
    isOrdered_ofRelationTransport R D fun e _ _ _ _ ha hb hr => ((hm e ha).trans hr).trans hb
  exact (exists_congr fun x => (isSolution_ofRelationTransport_iff R D x).symm).trans
    (exists_solution_iff_residuesNonempty _ ho)

end BinaryConstraintSystem

end Maths
