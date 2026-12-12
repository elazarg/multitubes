/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.HolonomyGeneration
public import Mathlib.Order.UpperLower.CompleteLattice
public import Mathlib.Order.Irreducible
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Generation by raised majorants

A raised majorant is the least lax majorant after raising the lower data at one vertex.
If the new value is post-fixed by a nonempty closed walk, this majorant solves the original
Bellman equation. On complete chains the majorants based on tight closed walks generate
the fixed points by finite joins when there are finitely many vertices and edges.

## Main definitions

* `Maths.Transport.tightRaisedMajorants` collects the generators above the least solution.
* `Maths.Transport.fixedPointsSemilatticeSup` gives fixed points their pointwise join.

## Main results

* `Maths.Transport.leastLaxMajorant_sup_update_eq`: the **walk-supremum formula** for raised
  majorants.
* `Maths.Transport.leastLaxMajorant_sup_update_apply_self_eq_iff`: when a raised majorant takes
  exactly the raised value at its base.
* `Maths.Transport.leastLaxMajorant_sup_update_le_of_le_walkMap` and
  `Maths.Transport.leastLaxMajorant_sup_update_eq_of_isTightAt`: comparison of raised majorants
  along walks, and **independence of the base** within a class of tightly linked vertices.
* `Maths.Transport.exists_finset_eq_leastLaxMajorant_sup_iSup`: generation by raised majorants at
  pairwise not tightly linked tight cycle vertices.
* `Maths.Transport.supPrime_of_mem_tightRaisedMajorants` and
  `Maths.Transport.supIrred_iff_mem_tightRaisedMajorants`: the join-irreducible fixed points are
  exactly the raised majorants at tight cycle vertices, and they are join-prime.
* `Maths.Transport.exists_finset_sup_eq`: every fixed point is a finite join of them.
* `Maths.Transport.strictMonoOn_leastLaxMajorant_sup_update` and
  `Maths.Transport.setOf_bellman_eq_apply_eq`: raised majorants at a base with a post-fixing
  holonomy realize exactly the values of fixed points there, injectively.
* `Maths.Transport.bellman_leastLaxMajorant_sup_update`: the raised majorant is a Bellman fixed
  point when the raised value is a post-fixed point of a nonempty holonomy at its vertex.
* `Maths.Transport.isLeast_leastLaxMajorant_sup_update`: it is then the least Bellman fixed
  point with at least the raised value there.
* `Maths.Transport.IsTightCycleVertex.bellman_leastLaxMajorant_sup_update`: raised majorants
  at tight cycle vertices are Bellman fixed points.
* `Maths.Transport.leastLaxMajorant_sup_update_le_or_le`: raised majorants are join-prime among
  Bellman pre-fixed points.
* `Maths.Transport.leastLaxMajorant_sup` and `Maths.Transport.lfp_bellmanOrderHom_sup`: least
  lax majorants, the least Bellman fixed points, preserve binary joins of lower data on chains.
* `Maths.Transport.eq_leastLaxMajorant_sup_iSup`: every Bellman fixed point is the join of the
  least fixed point with raised majorants at tight cycle vertices.
-/

@[expose] public section

noncomputable section

namespace Maths

universe uV uE uF

/-! ### Finite join-prime generation -/

open scoped Classical in
/-- **Representation by join-prime generators.**  In a join-semilattice with bottom in which
every element is the join of a finite subset of a finite set `P` of join-prime elements, sending
an element to the elements of `P` below it is an order isomorphism onto the lower sets of `P`.
Its inverse sends a lower set to its join, so the semilattice is order isomorphic to a finite
distributive lattice. -/
def orderIsoLowerSetOfSupPrime {α : Type*} [SemilatticeSup α] [OrderBot α] (P : Set α)
    [Finite P] (hprime : ∀ g ∈ P, SupPrime g)
    (hgen : ∀ a, ∃ s : Finset α, ↑s ⊆ P ∧ s.sup id = a) : α ≃o LowerSet P :=
  letI := Fintype.ofFinite P
  { toFun a := ⟨{g | (g : α) ≤ a}, fun _ _ hle hg => le_trans hle hg⟩
    invFun D := (Finset.univ.filter (· ∈ D)).sup Subtype.val
    left_inv a := by
      refine le_antisymm (Finset.sup_le fun g hg => (Finset.mem_filter.1 hg).2) ?_
      obtain ⟨s, hs, hsa⟩ := hgen a
      conv_lhs => rw [← hsa]
      refine Finset.sup_le fun x hx => Finset.le_sup_of_le (b := ⟨x, hs hx⟩)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩) le_rfl
      change x ≤ a
      exact hsa ▸ Finset.le_sup (f := id) hx
    right_inv D := by
      refine SetLike.ext fun g => ?_
      change (g : α) ≤ _ ↔ _
      rw [(hprime g g.2).le_finset_sup]
      refine ⟨fun ⟨i, hi, hle⟩ => D.lower (show g ≤ i from hle) (Finset.mem_filter.1 hi).2,
        fun hg => ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, hg⟩, le_rfl⟩⟩
    map_rel_iff' {a b} := by
      refine ⟨fun h => ?_, fun hab g hg => le_trans hg hab⟩
      obtain ⟨s, hs, hsa⟩ := hgen a
      rw [← hsa]
      refine Finset.sup_le fun x hx => ?_
      have hxa : (⟨x, hs hx⟩ : P) ∈ (⟨{g | (g : α) ≤ a}, fun _ _ hle hg => le_trans hle hg⟩ :
          LowerSet P) := by
        change x ≤ a
        exact hsa ▸ Finset.le_sup (f := id) hx
      exact h hxa }


variable {V : Type uV} {E : Type uE}

namespace Transport

section Raised

variable {G : EdgeGraph V E} {Fiber : V → Type uF} {T : Transport G Fiber} [DecidableEq V]

section CompleteLattice

variable [∀ vertex : V, CompleteLattice (Fiber vertex)]

/-- Lower data raised at one vertex lies below a family exactly when the lower data does and
the raised value lies below the family value there. -/
theorem sup_update_bot_le_iff {lower family : ∀ vertex, Fiber vertex} {base : V}
    {point : Fiber base} :
    lower ⊔ Function.update ⊥ base point ≤ family ↔ lower ≤ family ∧ point ≤ family base := by
  refine sup_le_iff.trans (and_congr_right fun _ => ⟨fun h => by simpa using h base,
    fun h vertex => ?_⟩)
  by_cases hvertex : vertex = base
  · subst hvertex
    simpa using h
  · rw [Function.update_of_ne hvertex]
    exact bot_le

omit [DecidableEq V] in
/-- With monotone edge maps, a lax section transported along a nonempty walk lies below the
incoming join at the finish. -/
theorem walkMap_le_incomingSup (hmono : T.IsMonotone) {family : ∀ vertex, Fiber vertex}
    (hfamily : T.IsLaxSection family) {start finish : V} (walk : G.Walk start finish)
    (hpos : 0 < walk.length) : T.walkMap walk (family start) ≤ T.incomingSup family finish := by
  cases walk with
  | nil => exact absurd hpos (lt_irrefl 0)
  | concat edge walk =>
      exact (hmono edge (hfamily.walkMap_le hmono walk)).trans
        (edgeMap_le_incomingSup family edge)

/-- The least lax majorant of lower data raised at `base` to `point` has value at least `point`
at `base`. -/
theorem le_leastLaxMajorant_sup_update_apply (lower : ∀ vertex, Fiber vertex) (base : V)
    (point : Fiber base) :
    point ≤ T.leastLaxMajorant (lower ⊔ Function.update ⊥ base point) base :=
  (sup_update_bot_le_iff.1 (le_leastLaxMajorant _)).2

/-- The least lax majorant of lower data raised at `base` to `point` lies below every Bellman
pre-fixed point whose value at `base` is at least `point`. -/
theorem leastLaxMajorant_sup_update_le {lower family : ∀ vertex, Fiber vertex} {base : V}
    {point : Fiber base} (hfamily : T.bellman lower family ≤ family)
    (hpoint : point ≤ family base) :
    T.leastLaxMajorant (lower ⊔ Function.update ⊥ base point) ≤ family :=
  let ⟨hlower, hlax⟩ := bellman_le_iff.1 hfamily
  leastLaxMajorant_le (sup_update_bot_le_iff.2 ⟨hlower, hpoint⟩) hlax

/-- **Raised majorants are fixed points.**  With monotone edge maps, if `point` is a post-fixed
point of the holonomy of a nonempty closed walk at `base`, then the least lax majorant of the
lower data raised at `base` to `point` is a fixed point of the Bellman operator of the
unraised lower data: the raised value is supplied by the closed walk. -/
theorem bellman_leastLaxMajorant_sup_update (hmono : T.IsMonotone)
    (lower : ∀ vertex, Fiber vertex) {base : V} {point : Fiber base} (cycle : G.Walk base base)
    (hpos : 0 < cycle.length) (hcycle : point ≤ T.holonomy cycle point) :
    T.bellman lower (T.leastLaxMajorant (lower ⊔ Function.update ⊥ base point)) =
      T.leastLaxMajorant (lower ⊔ Function.update ⊥ base point) := by
  set z := T.leastLaxMajorant (lower ⊔ Function.update ⊥ base point)
  have hz : T.IsLaxSection z := isLaxSection_leastLaxMajorant hmono _
  obtain ⟨hlower, hpoint⟩ := sup_update_bot_le_iff.1
    (le_leastLaxMajorant (T := T) (lower ⊔ Function.update ⊥ base point))
  have hle : T.bellman lower z ≤ z := bellman_le_iff.2 ⟨hlower, hz⟩
  have hinc : T.incomingSup z ≤ T.bellman lower z := le_sup_right
  refine le_antisymm hle (leastLaxMajorant_le (sup_update_bot_le_iff.2 ⟨le_sup_left, ?_⟩)
    (isLaxSection_iff_incomingSup_le.2 ((hmono.monotone_incomingSup hle).trans hinc)))
  exact hcycle.trans ((hmono.walkMap cycle hpoint).trans
    ((walkMap_le_incomingSup hmono hz cycle hpos).trans (hinc base)))

/-- Under the hypotheses of `Maths.Transport.bellman_leastLaxMajorant_sup_update`, the raised
majorant is the least Bellman fixed point whose value at `base` is at least `point`. -/
theorem isLeast_leastLaxMajorant_sup_update (hmono : T.IsMonotone)
    (lower : ∀ vertex, Fiber vertex) {base : V} {point : Fiber base} (cycle : G.Walk base base)
    (hpos : 0 < cycle.length) (hcycle : point ≤ T.holonomy cycle point) :
    IsLeast {family | T.bellman lower family = family ∧ point ≤ family base}
      (T.leastLaxMajorant (lower ⊔ Function.update ⊥ base point)) :=
  ⟨⟨bellman_leastLaxMajorant_sup_update hmono lower cycle hpos hcycle,
      le_leastLaxMajorant_sup_update_apply lower base point⟩,
    fun _ hfamily => leastLaxMajorant_sup_update_le hfamily.1.le hfamily.2⟩

/-- With monotone edge maps, raising the lower data at a tight cycle vertex of any family to the
family value there yields a Bellman fixed point. -/
theorem IsTightCycleVertex.bellman_leastLaxMajorant_sup_update (hmono : T.IsMonotone)
    (lower : ∀ vertex, Fiber vertex) {family : ∀ vertex, Fiber vertex} {base : V}
    (hbase : T.IsTightCycleVertex family base) :
    T.bellman lower (T.leastLaxMajorant (lower ⊔ Function.update ⊥ base (family base))) =
      T.leastLaxMajorant (lower ⊔ Function.update ⊥ base (family base)) :=
  let ⟨cycle, hpos, hfixed⟩ := hbase.exists_holonomy_eq
  _root_.Maths.Transport.bellman_leastLaxMajorant_sup_update hmono lower cycle hpos hfixed.ge

end CompleteLattice

section CompleteLinearOrder

variable [∀ vertex : V, CompleteLinearOrder (Fiber vertex)]

/-- **Join-primality of raised majorants.**  On chains, a least lax majorant of lower data
raised at one vertex that lies below the join of two Bellman pre-fixed points lies below one of
them. -/
theorem leastLaxMajorant_sup_update_le_or_le {lower family other : ∀ vertex, Fiber vertex}
    {base : V} {point : Fiber base} (hfamily : T.bellman lower family ≤ family)
    (hother : T.bellman lower other ≤ other)
    (hle : T.leastLaxMajorant (lower ⊔ Function.update ⊥ base point) ≤ family ⊔ other) :
    T.leastLaxMajorant (lower ⊔ Function.update ⊥ base point) ≤ family ∨
      T.leastLaxMajorant (lower ⊔ Function.update ⊥ base point) ≤ other := by
  have hpoint : point ≤ family base ⊔ other base :=
    (le_leastLaxMajorant_sup_update_apply lower base point).trans (hle base)
  rcases le_sup_iff.1 hpoint with h | h
  · exact Or.inl (leastLaxMajorant_sup_update_le hfamily h)
  · exact Or.inr (leastLaxMajorant_sup_update_le hother h)

omit [DecidableEq V] in
/-- **Least lax majorants preserve joins.**  On chains, with monotone edge maps, the least lax
majorant of a join of lower data is the join of the least lax majorants. -/
theorem leastLaxMajorant_sup (hmono : T.IsMonotone) (lower other : ∀ vertex, Fiber vertex) :
    T.leastLaxMajorant (lower ⊔ other) = T.leastLaxMajorant lower ⊔ T.leastLaxMajorant other := by
  have hmajorant : ∀ {first second : ∀ vertex, Fiber vertex}, first ≤ second →
      T.leastLaxMajorant first ≤ T.leastLaxMajorant second := fun hle =>
    leastLaxMajorant_le (hle.trans (le_leastLaxMajorant _)) (isLaxSection_leastLaxMajorant hmono _)
  refine le_antisymm (leastLaxMajorant_le (sup_le_sup (le_leastLaxMajorant _)
    (le_leastLaxMajorant _)) (isLaxSection_iff_incomingSup_le.2 ?_))
    (sup_le (hmajorant le_sup_left) (hmajorant le_sup_right))
  rw [incomingSup_sup hmono]
  exact sup_le_sup
    (isLaxSection_iff_incomingSup_le.1 (isLaxSection_leastLaxMajorant hmono lower))
    (isLaxSection_iff_incomingSup_le.1 (isLaxSection_leastLaxMajorant hmono other))

omit [DecidableEq V] in
/-- **Least fixed points preserve joins of lower data.**  On chains, with monotone edge maps, the
least fixed point of the Bellman operator with the join of two lower data is the join of the two
least fixed points. -/
theorem lfp_bellmanOrderHom_sup (hmono : T.IsMonotone) (lower other : ∀ vertex, Fiber vertex) :
    OrderHom.lfp (bellmanOrderHom hmono (lower ⊔ other)) =
      OrderHom.lfp (bellmanOrderHom hmono lower) ⊔ OrderHom.lfp (bellmanOrderHom hmono other) := by
  rw [← leastLaxMajorant_eq_lfp, ← leastLaxMajorant_eq_lfp, ← leastLaxMajorant_eq_lfp,
    leastLaxMajorant_sup hmono]

omit [DecidableEq V] in
/-- On chains, with monotone edge maps, the join of a lax section with a finite family of lax
sections is a lax section. -/
theorem IsLaxSection.sup_iSup {ι : Type*} [Finite ι] (hmono : T.IsMonotone)
    {family : ∀ vertex, Fiber vertex} (hfamily : T.IsLaxSection family)
    {others : ι → ∀ vertex, Fiber vertex} (hothers : ∀ i, T.IsLaxSection (others i)) :
    T.IsLaxSection (family ⊔ ⨆ i, others i) := by
  intro edge
  cases isEmpty_or_nonempty ι with
  | inl _ => simpa [iSup_of_empty] using hfamily edge
  | inr _ =>
      obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => others i (G.source edge))
      simp only [Pi.sup_apply, iSup_apply]
      rw [← hi, (hmono edge).map_sup]
      exact sup_le_sup (hfamily edge)
        ((hothers i edge).trans (le_iSup (fun i => others i (G.target edge)) i))

/-- **Generation by raised majorants.**  On chains, with monotone edge maps and finitely many
vertices and edges, every fixed point `y` of the Bellman operator is the join of the least fixed
point with the least lax majorants of the lower data raised at each tight cycle vertex `b` of
`y`, where `y` exceeds the least fixed point, to the value `y b`.  Each such raised majorant is
itself a Bellman fixed point
(`Maths.Transport.IsTightCycleVertex.bellman_leastLaxMajorant_sup_update`). -/
theorem eq_leastLaxMajorant_sup_iSup [Finite V] [Finite E] (hmono : T.IsMonotone)
    {lower y : ∀ vertex, Fiber vertex} (hy : T.bellman lower y = y) :
    y = T.leastLaxMajorant lower ⊔ ⨆ (base : V)
      (_ : T.IsTightCycleVertex y base ∧ T.leastLaxMajorant lower base < y base),
        T.leastLaxMajorant (lower ⊔ Function.update ⊥ base (y base)) := by
  obtain ⟨hlower, hlax⟩ := bellman_le_iff.1 hy.le
  set S : V → Prop := fun base =>
    T.IsTightCycleVertex y base ∧ T.leastLaxMajorant lower base < y base
  set rhs := T.leastLaxMajorant lower ⊔ ⨆ (base : V) (_ : S base),
    T.leastLaxMajorant (lower ⊔ Function.update ⊥ base (y base))
  refine le_antisymm ?_ (sup_le (leastLaxMajorant_le hlower hlax)
    (iSup₂_le fun base _ => leastLaxMajorant_sup_update_le hy.le le_rfl))
  have hrhs : T.IsLaxSection rhs := by
    simp only [rhs, iSup_subtype']
    exact IsLaxSection.sup_iSup hmono (isLaxSection_leastLaxMajorant hmono lower)
      fun _ => isLaxSection_leastLaxMajorant hmono _
  have hleft : T.leastLaxMajorant lower ≤ rhs := le_sup_left
  refine le_of_bellman_eq_of_bellman_le hmono hy
    (bellman_le_iff.2 ⟨(le_leastLaxMajorant lower).trans hleft, hrhs⟩) fun base hbase => ?_
  by_cases hlt : T.leastLaxMajorant lower base < y base
  · have hgen : T.leastLaxMajorant (lower ⊔ Function.update ⊥ base (y base)) ≤ rhs :=
      le_sup_of_le_right (le_iSup₂_of_le (f := fun base (_ : S base) =>
        T.leastLaxMajorant (lower ⊔ Function.update ⊥ base (y base))) base ⟨hbase, hlt⟩ le_rfl)
    exact (le_leastLaxMajorant_sup_update_apply lower base (y base)).trans (hgen base)
  · exact (not_lt.1 hlt).trans (hleft base)

end CompleteLinearOrder

end Raised

section General

variable {G : EdgeGraph V E} {Fiber : V → Type uF} {T : Transport G Fiber}

section CompleteLattice

variable [∀ vertex : V, CompleteLattice (Fiber vertex)]

variable [DecidableEq V]

/-- **Walk suprema for raised majorants.**  When every edge map preserves nonempty suprema, the
least lax majorant of lower data raised at `base` to `point` is the join of the least lax
majorant of the lower data with the join of `point` transported along all walks from `base`. -/
theorem leastLaxMajorant_sup_update_eq (hsup : T.PreservesNonemptySSup)
    (lower : ∀ vertex, Fiber vertex) (base : V) (point : Fiber base) :
    T.leastLaxMajorant (lower ⊔ Function.update ⊥ base point) =
      T.leastLaxMajorant lower ⊔
        fun vertex => ⨆ walk : G.Walk base vertex, T.walkMap walk point := by
  have hmono := hsup.isMonotone
  set K : ∀ vertex, Fiber vertex := fun vertex =>
    ⨆ walk : G.Walk base vertex, T.walkMap walk point with hK
  have hL := isLaxSection_leastLaxMajorant hmono lower
  refine le_antisymm (leastLaxMajorant_le ?_ ?_) (sup_le ?_ ?_)
  · refine sup_update_bot_le_iff.2 ⟨(le_leastLaxMajorant lower).trans le_sup_left, ?_⟩
    exact le_sup_of_le_right (le_iSup (fun walk : G.Walk base base => T.walkMap walk point)
      EdgeGraph.Walk.nil)
  · intro edge
    simp only [Pi.sup_apply]
    rw [hsup.map_sup]
    refine sup_le (le_sup_of_le_left (hL edge)) ?_
    cases isEmpty_or_nonempty (G.Walk base (G.source edge)) with
    | inl hempty =>
        have hbot : K (G.source edge) = ⊥ := iSup_of_empty _
        rw [hbot]
        exact le_sup_of_le_left ((hmono edge bot_le).trans (hL edge))
    | inr hne =>
        rw [hK, hsup.map_iSup]
        refine le_sup_of_le_right (iSup_le fun walk => ?_)
        exact le_iSup (fun walk : G.Walk base (G.target edge) => T.walkMap walk point)
          (walk.concat edge)
  · exact leastLaxMajorant_le (le_sup_left.trans (le_leastLaxMajorant _))
      (isLaxSection_leastLaxMajorant hmono _)
  · exact fun vertex => iSup_le fun walk =>
      (hmono.walkMap walk (le_leastLaxMajorant_sup_update_apply lower base point)).trans
        ((isLaxSection_leastLaxMajorant hmono _).walkMap_le hmono walk)

/-- The value at its base of a raised majorant, when every edge map preserves nonempty suprema:
the join of the least lax majorant there with the holonomies of all closed walks at the base,
the empty one included, applied to the raised value. -/
theorem leastLaxMajorant_sup_update_apply_self (hsup : T.PreservesNonemptySSup)
    (lower : ∀ vertex, Fiber vertex) (base : V) (point : Fiber base) :
    T.leastLaxMajorant (lower ⊔ Function.update ⊥ base point) base =
      T.leastLaxMajorant lower base ⊔ ⨆ cycle : G.Walk base base, T.holonomy cycle point := by
  rw [leastLaxMajorant_sup_update_eq hsup]
  rfl

/-- When every edge map preserves nonempty suprema, a raised majorant takes exactly the raised
value at its base when that value lies above the least lax majorant and is a pre-fixed point of
the holonomy of every closed walk at the base. -/
theorem leastLaxMajorant_sup_update_apply_self_eq_iff (hsup : T.PreservesNonemptySSup)
    (lower : ∀ vertex, Fiber vertex) (base : V) (point : Fiber base) :
    T.leastLaxMajorant (lower ⊔ Function.update ⊥ base point) base = point ↔
      T.leastLaxMajorant lower base ≤ point ∧
        ∀ cycle : G.Walk base base, T.holonomy cycle point ≤ point := by
  rw [leastLaxMajorant_sup_update_apply_self hsup]
  refine ⟨fun h => ⟨le_sup_left.trans h.le, fun cycle => (le_iSup
    (fun cycle : G.Walk base base => T.holonomy cycle point) cycle).trans
      (le_sup_right.trans h.le)⟩, fun ⟨hle, hcycle⟩ =>
    le_antisymm (sup_le hle (iSup_le hcycle)) (le_sup_of_le_right (le_iSup
      (fun cycle : G.Walk base base => T.holonomy cycle point) EdgeGraph.Walk.nil))⟩

/-- **Comparison of raised majorants along a walk.**  With monotone edge maps, if a walk from
`base` to `base'` transports `point` above `point'`, the raised majorant at `base'` with value
`point'` lies below the raised majorant at `base` with value `point`. -/
theorem leastLaxMajorant_sup_update_le_of_le_walkMap (hmono : T.IsMonotone)
    (lower : ∀ vertex, Fiber vertex) {base base' : V} {point : Fiber base}
    {point' : Fiber base'} (walk : G.Walk base base') (hle : point' ≤ T.walkMap walk point) :
    T.leastLaxMajorant (lower ⊔ Function.update ⊥ base' point') ≤
      T.leastLaxMajorant (lower ⊔ Function.update ⊥ base point) := by
  have hz := isLaxSection_leastLaxMajorant hmono (lower ⊔ Function.update ⊥ base point)
  refine leastLaxMajorant_le (sup_update_bot_le_iff.2 ⟨?_, ?_⟩) hz
  · exact (sup_update_bot_le_iff.1 (le_leastLaxMajorant _)).1
  · exact hle.trans ((hmono.walkMap walk
      (le_leastLaxMajorant_sup_update_apply lower base point)).trans (hz.walkMap_le hmono walk))

/-- **Independence of the base.**  With monotone edge maps, if two vertices are joined in both
directions by walks all of whose edges are tight at a family, then raising the lower data at
either vertex to the family value there gives the same raised majorant. -/
theorem leastLaxMajorant_sup_update_eq_of_isTightAt (hmono : T.IsMonotone)
    (lower : ∀ vertex, Fiber vertex) {family : ∀ vertex, Fiber vertex} {base base' : V}
    (walk : G.Walk base base') (hwalk : ∀ edge ∈ walk.edges, T.IsTightAt family edge)
    (back : G.Walk base' base) (hback : ∀ edge ∈ back.edges, T.IsTightAt family edge) :
    T.leastLaxMajorant (lower ⊔ Function.update ⊥ base (family base)) =
      T.leastLaxMajorant (lower ⊔ Function.update ⊥ base' (family base')) :=
  le_antisymm
    (leastLaxMajorant_sup_update_le_of_le_walkMap hmono lower back
      (walkMap_eq_of_forall_isTightAt back hback).ge)
    (leastLaxMajorant_sup_update_le_of_le_walkMap hmono lower walk
      (walkMap_eq_of_forall_isTightAt walk hwalk).ge)

/-- A raised majorant at the value of a Bellman pre-fixed point takes exactly that value at its
base. -/
theorem leastLaxMajorant_sup_update_apply_self_of_bellman_le {lower family : ∀ vertex, Fiber vertex}
    (hfamily : T.bellman lower family ≤ family) (base : V) :
    T.leastLaxMajorant (lower ⊔ Function.update ⊥ base (family base)) base = family base :=
  le_antisymm (leastLaxMajorant_sup_update_le hfamily le_rfl base)
    (le_leastLaxMajorant_sup_update_apply lower base _)

/-- Raising the lower data to larger values gives larger raised majorants. -/
theorem leastLaxMajorant_sup_update_mono (hmono : T.IsMonotone) (lower : ∀ vertex, Fiber vertex)
    (base : V) : Monotone fun point : Fiber base =>
      T.leastLaxMajorant (lower ⊔ Function.update ⊥ base point) :=
  fun _ _ hle => leastLaxMajorant_le
    ((sup_le_sup_left (Function.update_mono hle) _).trans (le_leastLaxMajorant _))
    (isLaxSection_leastLaxMajorant hmono _)

/-- With monotone edge maps, raised majorants at one base are strictly increasing in the raised
value on the values they take exactly at the base. -/
theorem strictMonoOn_leastLaxMajorant_sup_update (hmono : T.IsMonotone)
    (lower : ∀ vertex, Fiber vertex) (base : V) :
    StrictMonoOn (fun point : Fiber base =>
        T.leastLaxMajorant (lower ⊔ Function.update ⊥ base point))
      {point | T.leastLaxMajorant (lower ⊔ Function.update ⊥ base point) base = point} :=
  fun _ hpoint _ hpoint' hlt =>
    lt_of_le_of_ne (leastLaxMajorant_sup_update_mono hmono lower base hlt.le) fun h =>
      hlt.ne (hpoint.symm.trans ((congrFun h base).trans hpoint'))

/-- **Values at the base of a closed walk with post-fixing holonomy.**  With monotone edge maps,
if every point is a post-fixed point of the holonomy of a nonempty closed walk at `base`, the
values at `base` of the Bellman fixed points are exactly the values that their raised majorants
take exactly at `base`, and each such raised majorant is a Bellman fixed point. -/
theorem setOf_bellman_eq_apply_eq (hmono : T.IsMonotone) (lower : ∀ vertex, Fiber vertex)
    {base : V} (cycle : G.Walk base base) (hpos : 0 < cycle.length)
    (hcycle : ∀ point, point ≤ T.holonomy cycle point) :
    {point | ∃ family, T.bellman lower family = family ∧ family base = point} =
      {point | T.leastLaxMajorant (lower ⊔ Function.update ⊥ base point) base = point} := by
  ext point
  refine ⟨fun ⟨family, hfamily, hpoint⟩ => hpoint ▸
    leastLaxMajorant_sup_update_apply_self_of_bellman_le hfamily.le base, fun hpoint =>
    ⟨_, bellman_leastLaxMajorant_sup_update hmono lower cycle hpos (hcycle point), hpoint⟩⟩

end CompleteLattice

section CompleteLinearOrder

variable [∀ vertex : V, CompleteLinearOrder (Fiber vertex)] [DecidableEq V]

/-- **Generation by distinct tight classes.**  On chains, with monotone edge maps and finitely
many vertices and edges, every Bellman fixed point `y` is the join of the least fixed point with
raised majorants at a set of tight cycle vertices of `y`, where `y` exceeds the least fixed
point, no two of which are joined in both directions by walks tight at `y`.  So at most one
raised majorant is needed for each strongly connected class of the edges tight at `y`. -/
theorem exists_finset_eq_leastLaxMajorant_sup_iSup [Finite V] [Finite E] (hmono : T.IsMonotone)
    {lower y : ∀ vertex, Fiber vertex} (hy : T.bellman lower y = y) :
    ∃ bases : Finset V,
      (∀ base ∈ bases, T.IsTightCycleVertex y base ∧ T.leastLaxMajorant lower base < y base) ∧
      (∀ base ∈ bases, ∀ base' ∈ bases,
        (∃ walk : G.Walk base base', ∀ edge ∈ walk.edges, T.IsTightAt y edge) →
        (∃ back : G.Walk base' base, ∀ edge ∈ back.edges, T.IsTightAt y edge) → base = base') ∧
      y = T.leastLaxMajorant lower ⊔ ⨆ base ∈ bases,
        T.leastLaxMajorant (lower ⊔ Function.update ⊥ base (y base)) := by
  classical
  have := Fintype.ofFinite V
  set S : V → Prop := fun base =>
    T.IsTightCycleVertex y base ∧ T.leastLaxMajorant lower base < y base
  set g : V → ∀ vertex, Fiber vertex := fun base =>
    T.leastLaxMajorant (lower ⊔ Function.update ⊥ base (y base))
  set good : Finset V → Prop := fun bases =>
    (∀ base ∈ bases, S base) ∧ y = T.leastLaxMajorant lower ⊔ ⨆ base ∈ bases, g base
  have hex : ∃ n, ∃ bases : Finset V, bases.card = n ∧ good bases := by
    refine ⟨_, Finset.univ.filter S, rfl, fun base hbase => (Finset.mem_filter.1 hbase).2, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact eq_leastLaxMajorant_sup_iSup hmono hy
  obtain ⟨bases, hcard, hgood⟩ := Nat.find_spec hex
  refine ⟨bases, hgood.1, fun base hbase base' hbase' ⟨walk, hwalk⟩ ⟨back, hback⟩ => ?_, hgood.2⟩
  by_contra hne
  have heq : g base' = g base :=
    (leastLaxMajorant_sup_update_eq_of_isTightAt hmono lower walk hwalk back hback).symm
  have hjoin : (⨆ x ∈ bases, g x) = ⨆ x ∈ bases.erase base', g x := by
    refine le_antisymm (iSup₂_le fun x hx => ?_)
      (iSup₂_le fun x hx => le_iSup₂_of_le x (Finset.mem_of_mem_erase hx) le_rfl)
    by_cases hx' : x = base'
    · rw [hx', heq]
      exact le_iSup₂_of_le (f := fun x (_ : x ∈ bases.erase base') => g x) base
        (Finset.mem_erase.2 ⟨hne, hbase⟩) le_rfl
    · exact le_iSup₂_of_le (f := fun x (_ : x ∈ bases.erase base') => g x) x
        (Finset.mem_erase.2 ⟨hx', hx⟩) le_rfl
  have hmin := Nat.find_min' hex ⟨bases.erase base', rfl,
    fun x hx => hgood.1 x (Finset.mem_of_mem_erase hx), hgood.2.trans (by rw [hjoin])⟩
  rw [Finset.card_erase_of_mem hbase', ← hcard] at hmin
  have hpos : 0 < bases.card := Finset.card_pos.2 ⟨base, hbase⟩
  omega

variable (T) in
/-- The raised majorants at tight cycle vertices of Bellman fixed points: for every fixed point
`y` and every tight cycle vertex `b` of `y` with `y b` above the least fixed point, the least lax
majorant of the lower data raised at `b` to `y b`.  On chains with monotone edge maps they are
the join-prime Bellman fixed points other than the least one
(`Maths.Transport.supPrime_of_mem_tightRaisedMajorants`). -/
def tightRaisedMajorants (lower : ∀ vertex, Fiber vertex) : Set (∀ vertex, Fiber vertex) :=
  {g | ∃ y, T.bellman lower y = y ∧ ∃ base, T.IsTightCycleVertex y base ∧
    T.leastLaxMajorant lower base < y base ∧
    g = T.leastLaxMajorant (lower ⊔ Function.update ⊥ base (y base))}

/-- With monotone edge maps, the raised majorants at tight cycle vertices are Bellman fixed
points. -/
theorem bellman_eq_of_mem_tightRaisedMajorants (hmono : T.IsMonotone)
    {lower g : ∀ vertex, Fiber vertex} (hg : g ∈ T.tightRaisedMajorants lower) :
    T.bellman lower g = g := by
  obtain ⟨y, -, base, hbase, -, rfl⟩ := hg
  exact hbase.bellman_leastLaxMajorant_sup_update hmono lower

/-- A raised majorant at a tight cycle vertex is not the least Bellman fixed point. -/
theorem ne_leastLaxMajorant_of_mem_tightRaisedMajorants {lower g : ∀ vertex, Fiber vertex}
    (hg : g ∈ T.tightRaisedMajorants lower) : g ≠ T.leastLaxMajorant lower := by
  obtain ⟨y, -, base, -, hlt, rfl⟩ := hg
  intro h
  exact (hlt.trans_le (le_leastLaxMajorant_sup_update_apply lower base (y base))).ne
    (congrFun h base).symm

/-- With monotone edge maps on chains, the Bellman fixed points form a join-semilattice under
the coordinatewise order and join, with the least lax majorant as bottom. -/
abbrev fixedPointsSemilatticeSup (hmono : T.IsMonotone) (lower : ∀ vertex, Fiber vertex) :
    SemilatticeSup {y // T.bellman lower y = y} :=
  Subtype.semilatticeSup fun _ _ hx hy => isFixedPt_bellman_sup hmono hx hy

/-- The least lax majorant is the bottom of the Bellman fixed points. -/
abbrev fixedPointsOrderBot (hmono : T.IsMonotone) (lower : ∀ vertex, Fiber vertex) :
    OrderBot {y // T.bellman lower y = y} where
  bot := ⟨T.leastLaxMajorant lower, bellman_leastLaxMajorant hmono lower⟩
  bot_le y := leastLaxMajorant_le (bellman_le_iff.1 y.2.le).1 (bellman_le_iff.1 y.2.le).2

/-- **Join-primality among fixed points.**  On chains, with monotone edge maps, every raised
majorant at a tight cycle vertex is join-prime in the semilattice of Bellman fixed points. -/
theorem supPrime_of_mem_tightRaisedMajorants (hmono : T.IsMonotone)
    {lower : ∀ vertex, Fiber vertex} (g : {y // T.bellman lower y = y})
    (hg : g.1 ∈ T.tightRaisedMajorants lower) :
    letI := fixedPointsSemilatticeSup hmono lower
    letI := fixedPointsOrderBot hmono lower
    SupPrime g := by
  let := fixedPointsSemilatticeSup hmono lower
  let := fixedPointsOrderBot hmono lower
  refine ⟨not_isMin_iff_ne_bot.2 fun h => ne_leastLaxMajorant_of_mem_tightRaisedMajorants hg
    (congrArg Subtype.val h), fun a b hle => ?_⟩
  obtain ⟨y, -, base, -, -, hgy⟩ := hg
  change g.1 ≤ a.1 ∨ g.1 ≤ b.1
  have hle' : g.1 ≤ a.1 ⊔ b.1 := hle
  rw [hgy] at hle' ⊢
  exact leastLaxMajorant_sup_update_le_or_le a.2.le b.2.le hle'

/-- **Finite generation in the semilattice of fixed points.**  On chains, with monotone edge maps
and finitely many vertices and edges, every Bellman fixed point is the join, in the semilattice
of fixed points, of a finite set of raised majorants at tight cycle vertices. -/
theorem exists_finset_sup_eq [Finite V] [Finite E] (hmono : T.IsMonotone)
    {lower : ∀ vertex, Fiber vertex} (y : {y // T.bellman lower y = y}) :
    letI := fixedPointsSemilatticeSup hmono lower
    letI := fixedPointsOrderBot hmono lower
    ∃ s : Finset {y // T.bellman lower y = y},
      ↑s ⊆ {g : {y // T.bellman lower y = y} | g.1 ∈ T.tightRaisedMajorants lower} ∧
        s.sup id = y := by
  let := fixedPointsSemilatticeSup hmono lower
  let := fixedPointsOrderBot hmono lower
  classical
  have := Fintype.ofFinite V
  set S : V → Prop := fun base =>
    T.IsTightCycleVertex y.1 base ∧ T.leastLaxMajorant lower base < y.1 base
  have hS : ∀ base, S base → T.bellman lower
      (T.leastLaxMajorant (lower ⊔ Function.update ⊥ base (y.1 base))) =
        T.leastLaxMajorant (lower ⊔ Function.update ⊥ base (y.1 base)) :=
    fun base hbase => hbase.1.bellman_leastLaxMajorant_sup_update hmono lower
  let s : Finset {y // T.bellman lower y = y} := (Finset.univ.filter S).attach.image
    fun base => ⟨_, hS base.1 (Finset.mem_filter.1 base.2).2⟩
  refine ⟨s, ?_, le_antisymm ?_ ?_⟩
  · intro g hg
    obtain ⟨base, -, rfl⟩ := Finset.mem_image.1 hg
    exact ⟨y.1, y.2, base.1, (Finset.mem_filter.1 base.2).2.1,
      (Finset.mem_filter.1 base.2).2.2, rfl⟩
  · refine Finset.sup_le fun g hg => ?_
    obtain ⟨base, -, rfl⟩ := Finset.mem_image.1 hg
    exact leastLaxMajorant_sup_update_le y.2.le le_rfl
  · change y.1 ≤ _
    refine (eq_leastLaxMajorant_sup_iSup hmono y.2).le.trans
      (sup_le (OrderBot.bot_le (s.sup id)) (iSup₂_le fun base hbase => ?_))
    have hmem : (⟨_, hS base hbase⟩ : {y // T.bellman lower y = y}) ∈ s :=
      Finset.mem_image.2 ⟨⟨base, Finset.mem_filter.2
        ⟨Finset.mem_univ _, show S base from hbase⟩⟩, Finset.mem_attach _ _, rfl⟩
    exact Finset.le_sup (f := id) hmem

/-- **Join-irreducible fixed points.**  On chains, with monotone edge maps and finitely many
vertices and edges, the join-irreducible elements of the semilattice of Bellman fixed points
are exactly the raised majorants at tight cycle vertices, and all of them are join-prime. -/
theorem supIrred_iff_mem_tightRaisedMajorants [Finite V] [Finite E] (hmono : T.IsMonotone)
    {lower : ∀ vertex, Fiber vertex} (g : {y // T.bellman lower y = y}) :
    letI := fixedPointsSemilatticeSup hmono lower
    letI := fixedPointsOrderBot hmono lower
    SupIrred g ↔ g.1 ∈ T.tightRaisedMajorants lower := by
  let := fixedPointsSemilatticeSup hmono lower
  let := fixedPointsOrderBot hmono lower
  refine ⟨fun hg => ?_, fun hg => (supPrime_of_mem_tightRaisedMajorants hmono g hg).supIrred⟩
  obtain ⟨s, hs, hsg⟩ := exists_finset_sup_eq hmono g
  obtain ⟨i, hi, rfl⟩ := hg.finset_sup_eq hsg
  exact hs hi

/-- **Fixed points as lower sets of generators.**  On chains, with monotone edge maps and
finitely many vertices and edges, if there are only finitely many raised majorants at tight
cycle vertices, then sending a Bellman fixed point to the set of those below it is an order
isomorphism from the fixed points onto the lower sets of the raised majorants.  Its inverse
sends a lower set to the join of the least fixed point with its elements. -/
def fixedPointsOrderIsoLowerSet [Finite V] [Finite E] (hmono : T.IsMonotone)
    (lower : ∀ vertex, Fiber vertex) (hfin : (T.tightRaisedMajorants lower).Finite) :
    {y // T.bellman lower y = y} ≃o
      LowerSet {g : {y // T.bellman lower y = y} | g.1 ∈ T.tightRaisedMajorants lower} :=
  letI := fixedPointsSemilatticeSup hmono lower
  letI := fixedPointsOrderBot hmono lower
  haveI : Finite {g : {y // T.bellman lower y = y} | g.1 ∈ T.tightRaisedMajorants lower} :=
    (hfin.preimage Subtype.val_injective.injOn).to_subtype
  orderIsoLowerSetOfSupPrime _ (fun g hg => supPrime_of_mem_tightRaisedMajorants hmono g hg)
    (exists_finset_sup_eq hmono)

/-- The order isomorphism `Maths.Transport.fixedPointsOrderIsoLowerSet` sends a fixed point to the
raised majorants at tight cycle vertices below it. -/
theorem mem_fixedPointsOrderIsoLowerSet_iff [Finite V] [Finite E] (hmono : T.IsMonotone)
    {lower : ∀ vertex, Fiber vertex} (hfin : (T.tightRaisedMajorants lower).Finite)
    (y : {y // T.bellman lower y = y})
    (g : {g : {y // T.bellman lower y = y} | g.1 ∈ T.tightRaisedMajorants lower}) :
    g ∈ fixedPointsOrderIsoLowerSet hmono lower hfin y ↔ g.1.1 ≤ y.1 :=
  Iff.rfl

end CompleteLinearOrder

end General

end Transport

end Maths
