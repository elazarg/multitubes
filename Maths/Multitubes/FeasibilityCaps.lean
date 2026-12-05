/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin

/-!
# Lax inequalities at the upper endpoints of coordinate domains

Within a product of domains in chains, relax the incoming inequalities at a vertex when its
value is the greatest point of its domain. A specified set of vertices keeps its inequalities
even there. In a finite graph, testing each vertex separately with its inequalities kept is
enough to recover a lax section by pointwise minimum. Pointwise maximum allows the remaining
vertices to attain their upper endpoints simultaneously.

## Main definitions

* `Maths.Transport.IsLaxExceptAtTop`: an assignment in the domains whose incoming inequalities
  may fail only at a greatest point outside the required vertices.

## Main results

* `Maths.Transport.isLaxExceptAtTop_of_clip`: clipping a lax section from above produces a
  relaxed assignment if the required coordinates keep their original values.
* `Maths.Transport.exists_isLaxSection_iff_forall_isLaxExceptAtTop`: keeping each single
  vertex in turn suffices for feasibility in the product of domains.
* `Maths.Transport.isLaxExceptAtTop_insert_iff`: a vertex whose greatest point is unattainable
  under the required inequalities can be added to the required set.
* `Maths.Transport.exists_isLaxExceptAtTop_of_attainable`: individually attainable greatest
  points of the optional domains can be attained together.
-/

@[expose] public section

namespace Maths.Transport

variable {V E : Type*} {G : EdgeGraph V E} {F : V → Type*} [∀ v, LinearOrder (F v)]
variable {T : Transport G F} {D : ∀ v, Set (F v)} {required : Set V}

/-- A family in the given domains may violate an incoming inequality only at a greatest
point of its target domain, and only when that target is outside the required set. -/
def IsLaxExceptAtTop (T : Transport G F) (D : ∀ v, Set (F v)) (required : Set V)
    (x : ∀ v, F v) : Prop :=
  (∀ v, x v ∈ D v) ∧ ∀ e, T.edgeMap e (x (G.source e)) ≤ x (G.target e) ∨
    G.target e ∉ required ∧ IsGreatest (D (G.target e)) (x (G.target e))

/-- Lowering a lax section into the domains preserves the relaxed inequalities if each changed
coordinate lands at a greatest point and required coordinates keep their values. -/
theorem isLaxExceptAtTop_of_clip (hm : T.IsMonotone) {x z : ∀ v, F v} (hx : T.IsLaxSection x)
    (hz : ∀ v, z v ∈ D v) (hle : z ≤ x) (hkeep : ∀ v ∈ required, z v = x v)
    (hclip : ∀ v, z v = x v ∨ IsGreatest (D v) (z v)) : T.IsLaxExceptAtTop D required z := by
  refine ⟨hz, fun e => ?_⟩
  by_cases h : z (G.target e) = x (G.target e)
  · exact Or.inl (h ▸ ((hm e) (hle _)).trans (hx e))
  · exact Or.inr ⟨fun hr => h (hkeep _ hr), (hclip _).resolve_left h⟩

/-- In finite products of chains, keeping the incoming inequalities at each vertex separately
is equivalent to simultaneous feasibility in the given coordinate domains. -/
theorem exists_isLaxSection_iff_forall_isLaxExceptAtTop [Fintype V] (hm : T.IsMonotone) :
    (∃ x, (∀ v, x v ∈ D v) ∧ T.IsLaxSection x) ↔
      ∀ v : V, ∃ x, T.IsLaxExceptAtTop D {v} x := by
  constructor
  · rintro ⟨x, hd, hx⟩ v
    exact ⟨x, hd, fun e => Or.inl (hx e)⟩
  intro h
  choose x hd he using h
  choose i _ hi using fun v => Finset.univ.exists_min_image (fun j => x j v)
    ⟨v, Finset.mem_univ _⟩
  have hmin (v j : V) : x (i v) v ≤ x j v := hi v j (Finset.mem_univ _)
  refine ⟨fun v => x (i v) v, fun v => hd _ v, fun e => ?_⟩
  let t := G.target e
  rcases he (i t) e with hrow | ⟨_, htop⟩
  · exact ((hm e) (hmin _ (i t))).trans hrow
  · have hrow := (he t e).resolve_right fun h => h.1 rfl
    exact ((hm e) (hmin _ t)).trans (hrow.trans (htop.2 (hd t t)))

/-- Requiring the incoming inequalities at one further vertex preserves the relaxed assignments
if its greatest point is unattainable under the previously required inequalities. -/
theorem isLaxExceptAtTop_insert_iff {v : V} {x : ∀ j, F j}
    (h : ∀ y : ∀ j, F j, (∀ j, y j ∈ D j) →
      (∀ e, G.target e ∈ required → T.edgeMap e (y (G.source e)) ≤ y (G.target e)) →
      ¬ IsGreatest (D v) (y v)) :
    T.IsLaxExceptAtTop D (insert v required) x ↔ T.IsLaxExceptAtTop D required x := by
  constructor
  · rintro ⟨hd, he⟩
    exact ⟨hd, fun e => (he e).imp_right fun ⟨hn, ht⟩ =>
      ⟨fun hr => hn (Set.mem_insert_of_mem _ hr), ht⟩⟩
  · rintro ⟨hd, he⟩
    have hn := h x hd fun e hr => (he e).resolve_right fun bad => bad.1 hr
    refine ⟨hd, fun e => (he e).imp_right fun ⟨hr, ht⟩ => ⟨?_, ht⟩⟩
    rintro (hv | hm)
    · exact hn (hv ▸ ht)
    · exact hr hm

/-- If the required inequalities admit a family attaining the top of each optional domain
separately, one family satisfies those inequalities and attains all optional tops at once. -/
theorem exists_isLaxExceptAtTop_of_attainable [Fintype V]
    (h : ∀ v : V, ∃ x : ∀ j, F j, (∀ j, x j ∈ D j) ∧
      (∀ e, G.target e ∈ required → T.edgeMap e (x (G.source e)) ≤ x (G.target e)) ∧
      (v ∉ required → IsGreatest (D v) (x v))) :
    ∃ x, T.IsLaxExceptAtTop D required x ∧ ∀ v ∉ required, IsGreatest (D v) (x v) := by
  choose x hd he ht using h
  choose i _ hi using fun v => Finset.univ.exists_max_image (fun j => x j v)
    ⟨v, Finset.mem_univ _⟩
  have hmax (v j : V) : x j v ≤ x (i v) v := hi v j (Finset.mem_univ _)
  have htop (v : V) (hv : v ∉ required) : IsGreatest (D v) (x (i v) v) :=
    ⟨hd _ v, fun _ hj => ((ht v hv).2 hj).trans (hmax v v)⟩
  refine ⟨fun v => x (i v) v, ⟨fun v => hd _ v, fun e => ?_⟩, htop⟩
  by_cases hr : G.target e ∈ required
  · exact Or.inl ((he (i (G.source e)) e hr).trans (hmax _ _))
  · exact Or.inr ⟨hr, htop _ hr⟩

end Maths.Transport
