/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.HypergraphConstraints
public import Maths.Graph.Hypergraph.JoinTree

/-!
# Extension of allowed tuples along a join tree

A join tree has the hyperedges as vertices. The hyperedges containing any given vertex are
connected in the tree. Equal overlap projections mean that every allowed tuple extends across
each adjacent pair, in either direction. Starting with any allowed tuple, choose extensions
away from its hyperedge along the unique simple paths. The connectedness condition makes
these choices agree at every shared vertex.

## Main definitions

* `Maths.Hypergraph.Constraint.HasConsistentOverlaps` requires matching tuples across
  adjacent hyperedges.

## Main results

* `Maths.Hypergraph.Constraint.exists_solution_extending_of_joinTree` extends any prescribed
  allowed tuple to a global solution when isolated vertices have inhabited fibers.

## References

* C. Beeri, R. Fagin, D. Maier and M. Yannakakis, *On the desirability of acyclic database
  schemes*, J. ACM 30 (1983), 479–513.
-/

@[expose] public section

namespace Maths.Hypergraph

variable {V : Type*} {H : _root_.Hypergraph V}

namespace Constraint

variable {F : H.vertexSet → Type*} (R : Constraint H F) {T : SimpleGraph H.edgeSet}

/-- Each tuple has a matching tuple across each oriented adjacency. The reverse adjacency
gives the opposite inclusion of overlap projections. -/
def HasConsistentOverlaps (T : SimpleGraph H.edgeSet) : Prop :=
  ∀ ⦃e f⦄, T.Adj e f → ∀ a : R e, ∃ b : R f, R.AgreeOnOverlap a b

private def carry {A : Type*} {G : SimpleGraph A} {S : A → Type*}
    (step : ∀ {a b}, G.Adj a b → S a → S b) {a b : A} :
    G.Walk a b → S b → S a
  | .nil, t => t
  | .cons h p, t => step h.symm (carry step p t)

private theorem agree_along {t : (e : H.edgeSet) → R e}
    (ha : ∀ ⦃e f⦄, T.Adj e f → R.AgreeOnOverlap (t e) (t f))
    {e f : H.edgeSet} (p : T.Walk e f) (v : H.vertexSet)
    (hv : ∀ g ∈ p.support, v.val ∈ g.val) :
    (t e).val ⟨v, hv e p.start_mem_support⟩ = (t f).val ⟨v, hv f p.end_mem_support⟩ := by
  induction p with
  | nil => rfl
  | @cons e g f h p ih =>
    have hg : ∀ j ∈ p.support, v.val ∈ j.val := fun j hj => hv j (by simp [hj])
    exact (ha h v _ (hg g p.start_mem_support)).trans (ih hg)

/-- Every allowed tuple of a join tree extends to a global solution under local consistency,
provided each isolated vertex has a value. The tree and all relations may be infinite. -/
theorem exists_solution_extending_of_joinTree (ht : IsJoinTree H T)
    (hc : R.HasConsistentOverlaps T) (hi : ∀ v : H.vertexSet, H.IsIsolated v → Nonempty (F v))
    (root : H.edgeSet) (a : R root) :
    ∃ x, R.IsSolution x ∧ ∀ w : (root : Set V), x (vertexOfIncidence H root w) = a.val w := by
  classical
  let step {e f : H.edgeSet} (h : T.Adj e f) (b : R e) : R f := (hc h b).choose
  let p (e : H.edgeSet) : T.Walk root e := (ht.tree.existsUnique_path root e).choose
  have hp (e) : (p e).IsPath := (ht.tree.existsUnique_path root e).choose_spec.1
  let t (e : H.edgeSet) : R e := carry (@step) (p e).reverse a
  have forward {e f} (h : T.Adj e f) (he : e ∈ (p f).support) : R.AgreeOnOverlap (t e) (t f) := by
    have hpath := ht.tree.isAcyclic.path_concat (hp e) (hp f) h he
    have ht' : t f = step h (t e) := by
      unfold t
      rw [hpath, SimpleGraph.Walk.reverse_concat]
      rfl
    exact ht' ▸ (hc h (t e)).choose_spec
  have hadj {e f} (h : T.Adj e f) : R.AgreeOnOverlap (t e) (t f) := by
    by_cases he : e ∈ (p f).support
    · exact forward h he
    · have hf := ht.tree.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath (hp e) (hp f) h he
      exact fun v he' hf' => (forward h.symm hf v hf' he').symm
  have hsub (e f) : R.AgreeOnOverlap (t e) (t f) := by
    intro v he hf
    obtain ⟨q, hq⟩ := ht.runningIntersection v.val he hf
    exact R.agree_along (@hadj) q v hq
  obtain ⟨x, hx, hreal⟩ := R.exists_solution_realizing hi t hsub
  have hnil : p root = .nil := (ht.tree.existsUnique_path root root).unique (hp root) .nil
  have hroot : t root = a := by simp [t, hnil, carry]
  exact ⟨x, hx, fun w => (hreal root w).trans (congrArg (fun b : R root => b.val w) hroot)⟩

end Constraint

end Maths.Hypergraph
