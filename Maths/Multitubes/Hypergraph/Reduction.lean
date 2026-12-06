/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.Hypergraph.Directed
public import Maths.Multitubes.Closure

/-!
# Reduction to the outputs of exceptional hyperedges

Fixing a lower contribution at the target of each exceptional hyperedge leaves an ordinary
unary transport problem. Evaluating the hyperedges at its least solution gives a monotone
operator on one value per exceptional hyperedge. Joining outputs with a common target reduces
the fixed-point problem further to one value per distinct exceptional target.

## Main definitions

* `Maths.HypergraphTransport.unarySolution` solves the unary constraints with seeded lower data.
* `Maths.HypergraphTransport.reducedOperator` computes new exceptional outputs.

## Main results

* `Maths.HypergraphTransport.isLeast_unarySolution_lfp` reconstructs the least solution of
  all constraints from the least fixed point on exceptional outputs.
* `Maths.HypergraphTransport.isLeast_groupByTarget_lfp` uses one value per distinct target.
-/

@[expose] public section

namespace Maths.HypergraphTransport

variable {V E A : Type*} {I : E → Type*} {F : V → Type*} [∀ v, CompleteLattice (F v)]
  {G : EdgeGraph V A} (T : Transport G F) (D : HypergraphTransport V E I F)

/-- Solve the ordinary transport above the floors and the guessed hyperedge contributions. -/
def unarySolution (lower : ∀ v, F v) (s : ∀ e, F (D.target e)) :=
  T.leastLaxMajorant (D.seed lower s)

/-- Larger guessed contributions give a larger unary solution. -/
theorem monotone_unarySolution (ht : T.IsMonotone) (lower : ∀ v, F v) :
    Monotone (D.unarySolution T lower) := by
  intro s t h
  obtain ⟨⟨hb, ht'⟩, _⟩ := T.leastLaxMajorant_isLeast ht (D.seed lower t)
  obtain ⟨hl, he⟩ := D.seed_le_iff.mp hb
  exact Transport.leastLaxMajorant_le (D.seed_le_iff.mpr ⟨hl, fun e => (h e).trans (he e)⟩) ht'

/-- Re-evaluate the exceptional outputs after solving the seeded unary problem. -/
def reducedOperator (ht : T.IsMonotone) (hd : D.IsMonotone) (lower : ∀ v, F v) :
    (∀ e, F (D.target e)) →o (∀ e, F (D.target e)) where
  toFun s := D.outputs (D.unarySolution T lower s)
  monotone' := fun _ _ h e => hd e (fun i => D.monotone_unarySolution T ht lower h (D.source e i))

/-- The least fixed point in the product of exceptional output fibers recovers the least
vertex family satisfying both the unary and the multi-input constraints above the floors. -/
theorem isLeast_unarySolution_lfp (ht : T.IsMonotone) (hd : D.IsMonotone) (lower : ∀ v, F v) :
    IsLeast {x | lower ≤ x ∧ T.IsLaxSection x ∧ D.IsLaxSection x}
      (D.unarySolution T lower (D.reducedOperator T ht hd lower).lfp) := by
  let reduced := D.reducedOperator T ht hd lower
  obtain ⟨⟨hb, hu⟩, _⟩ := T.leastLaxMajorant_isLeast ht (D.seed lower reduced.lfp)
  obtain ⟨hl, he⟩ := D.seed_le_iff.mp hb
  refine ⟨⟨hl, hu, fun e => ?_⟩, ?_⟩
  · exact (congrFun reduced.map_lfp e).le.trans (he e)
  · rintro x ⟨hx, htx, hdx⟩
    have hbound : D.unarySolution T lower (D.outputs x) ≤ x :=
      Transport.leastLaxMajorant_le (D.seed_le_iff.mpr ⟨hx, hdx⟩) htx
    have hp : reduced (D.outputs x) ≤ D.outputs x :=
      fun e => hd e (fun i => hbound (D.source e i))
    exact (D.monotone_unarySolution T ht lower (reduced.lfp_le hp)).trans hbound

/-- Combine hyperedges at a common target by joining their outputs. Each combined map reads
a vertex family and uses only the inputs of the hyperedges entering its target. -/
def groupByTarget : HypergraphTransport V (Set.range D.target) (fun _ => V) F where
  source _ v := v
  target := Subtype.val
  edgeMap v x := D.bellman ⊥ x v.val

/-- Grouping at targets preserves all lax sections. -/
theorem isLaxSection_groupByTarget_iff (x : ∀ v, F v) :
    D.groupByTarget.IsLaxSection x ↔ D.IsLaxSection x := by
  constructor
  · intro h e
    have he := (D.seed_le_iff.mp (le_refl (D.bellman ⊥ x))).2 e
    exact he.trans (h ⟨_, ⟨e, rfl⟩⟩)
  · intro h v
    exact (D.bellman_le_iff.mpr ⟨bot_le, h⟩) v.val

/-- Grouping monotone hyperedges at their targets preserves monotonicity. -/
theorem IsMonotone.groupByTarget {D : HypergraphTransport V E I F} (h : D.IsMonotone) :
    D.groupByTarget.IsMonotone :=
  fun v _ _ hxy => (D.bellmanOrderHom h ⊥).monotone hxy v.val

/-- The reduced fixed point requires only one coordinate per distinct exceptional target,
regardless of the number or arity of the hyperedges entering it. -/
theorem isLeast_groupByTarget_lfp (ht : T.IsMonotone) (hd : D.IsMonotone) (lower : ∀ v, F v) :
    IsLeast {x | lower ≤ x ∧ T.IsLaxSection x ∧ D.IsLaxSection x}
      (D.groupByTarget.unarySolution T lower
        (D.groupByTarget.reducedOperator T ht hd.groupByTarget lower).lfp) := by
  simpa only [D.isLaxSection_groupByTarget_iff] using
    D.groupByTarget.isLeast_unarySolution_lfp T ht hd.groupByTarget lower

end Maths.HypergraphTransport
