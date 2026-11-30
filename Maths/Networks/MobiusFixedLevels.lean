/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.ConcaveBellman
public import Maths.Recursion.MobiusConjugation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-!
# Fixed points of max-coupled Möbius networks above the least one

Let `y` be a fixed point of a Bellman operator `Maths.Transport.bellman` and `C` a closed walk all
of whose edges are tight at `y`, with base `b`.  The value `y b` is a fixed point of the holonomy
of `C`.  When the edge maps are monotone maps of `[0, ∞]` given on finite values by nonnegative
Möbius matrices, and `y b` lies strictly above the value at `b` of a lax section `z` (for
instance the least fixed point, the least lax majorant of the lower data), the walk label `P` of
`C`, the ordered product of the edge matrices, falls into one of three cases.

1. `P` is a positive multiple of the identity matrix; then every edge matrix of `C` is diagonal.
2. `y b = ∞`; then `y` is `∞` along `C` and every edge map of `C` fixes `∞`.  For the extension
   to `[0, ∞]` of the linear-fractional maps, an edge map fixes `∞` exactly when its matrix has
   `c = 0 < a`; the holonomy is then affine, and either contracting, with `∞` as its repelling
   fixed point, or the identity, or linear and expanding with `z b = 0`.
3. `z b = 0`, the holonomy fixes `0` and has the positive fixed point `(α - δ) / γ` with
   `γ > 0` and `α > δ`, and `y b` is that point; then every edge matrix of `C` has `b = 0 < a`,
   and `z` vanishes along `C`.

A finite holonomy fixed point of a holonomy positive at `0` never lies strictly above a pre-fixed
point, which is why no other case occurs.  Consequently a finite Bellman fixed point strictly
above the least one at some vertex forces a tight closed walk whose holonomy fixes `0`: a
*dormant* closed walk, whose positive fixed point is activated above the value `0` of the least
fixed point.  The one-vertex loop `y ↦ 2 y / (y + 1)` with lower data `0` has exactly the two
fixed points `0` and `1`.

The order-theoretic part holds for any monotone transport on complete linear orders.  Raising
the lower data at one vertex `b` to a value `p` and taking the least lax majorant gives the
least lax section with value at least `p` at `b`.  It is a Bellman fixed point whenever some
nonempty closed walk at `b` has `p` as a post-fixed point of its holonomy, in particular when
`p` is the value of a family at one of its tight cycle vertices.  Every such raised majorant is
join-prime among Bellman pre-fixed points, least lax majorants turn binary joins of lower data
into joins, and every Bellman fixed point `y` is the join of the least fixed point with the
raised majorants at the tight cycle vertices of `y` where `y` exceeds the least fixed point.

## Main definitions

* `Maths.Transport.dormantLoop`: the extension to `[0, ∞]` of the one-vertex Möbius network
  with loop `y ↦ 2 y / (y + 1)`.

## Main results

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
* `Maths.Transport.forall_mem_edges_of_walkLabel_zero_one`,
  `Maths.Transport.forall_mem_edges_of_walkLabel_one_zero`, and
  `Maths.Transport.walkLabel_one_zero_eq_zero`: vanishing entries of walk labels and of edge
  matrices.
* `Maths.Transport.IsConcaveOnFinite.walkLabel_trichotomy_of_isTightAt` and
  `Maths.Transport.IsConcaveOnFinite.trichotomy_of_isTightAt`: **which holonomy fixed points
  occur** above a lax section, at the level of walk labels and of edge matrices.
* `Maths.Transport.ennrealExtension_ofMobius_edgeMap_top_eq_top_iff`: an extended Möbius edge
  map fixes `∞` exactly when `c = 0 < a`.
* `Maths.Transport.ennrealExtension_ofMobius_edgeMap_top`: its value at `∞` is `a / c`, `∞` or
  `b / d`.
* `Maths.Transport.walkLabel_of_isTightAt_of_eq_top`: for the extension, a tight closed walk
  carrying the value `∞` above a lax section has an affine holonomy that is contracting, the
  identity, or linear and expanding over a lax section vanishing at the base.
* `Maths.Transport.IsConcaveOnFinite.exists_dormant_of_lt`: a finite Bellman fixed point above
  the least one forces a tight closed walk whose walk label has upper right entry `0`.
* `Maths.Transport.bellman_dormantLoop_eq_iff` and
  `Maths.Transport.leastLaxMajorant_dormantLoop`: the loop `y ↦ 2 y / (y + 1)` with lower data
  `0` has least fixed point `0` and exactly the fixed points `0` and `1`.

## Implementation notes

The raised lower data is written `lower ⊔ Function.update ⊥ base point`.  The classification of
holonomy fixed points needs no fixed-point hypothesis on `y`: only tightness of the closed walk
at `y` and laxity of the family `z` below it are used.  The finite-value part goes through the
real transport `Maths.Transport.ofMobius`; the value of an edge map at `∞` is only constrained
by monotonicity, which is why case 2 records the edge condition as `T.edgeMap e ∞ = ∞` and
translates it to matrix entries only for the extension `Maths.Transport.ennrealExtension`.

## Tags

Bellman operator, fixed point, holonomy, Möbius transformation, linear-fractional map, tight
edge, join-prime, max-coupled network, Riccati equation, Beverton–Holt
-/

@[expose] public section

noncomputable section

namespace Maths

universe uV uE uF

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

open Set ConcaveCrossing
open scoped ENNReal

variable {G : EdgeGraph V E} {M : E → Matrix (Fin 2) (Fin 2) ℝ}

/-! ### Walk labels of nonnegative Möbius matrices -/

/-- If the walk label of a walk of nonnegative Möbius matrices has upper right entry `0` and
positive upper left entry, then so does every edge matrix of the walk: every edge map fixes
`0` and is not constant. -/
theorem forall_mem_edges_of_walkLabel_zero_one (hM : ∀ edge, IsNonnegMobius (M edge))
    {start finish : V} (walk : G.Walk start finish) (h01 : walkLabel M walk 0 1 = 0)
    (h00 : 0 < walkLabel M walk 0 0) : ∀ edge ∈ walk.edges, M edge 0 1 = 0 ∧ 0 < M edge 0 0 := by
  induction walk with
  | nil => simp
  | concat edge walk ih =>
      have hP := isNonnegMobius_walkLabel hM walk
      have he := hM edge
      simp only [walkLabel_concat, Matrix.mul_apply, Fin.sum_univ_two] at h01 h00
      have hprod : M edge 0 1 * walkLabel M walk 1 1 = 0 := le_antisymm
        (by nlinarith [mul_nonneg he.nonneg_00 hP.nonneg_01])
        (mul_nonneg he.nonneg_01 hP.pos_11.le)
      have hb : M edge 0 1 = 0 :=
        (mul_eq_zero.1 hprod).resolve_right hP.pos_11.ne'
      rw [hb, zero_mul, add_zero] at h00
      rw [hb, zero_mul, add_zero] at h01
      have ha : 0 < M edge 0 0 := lt_of_le_of_ne he.nonneg_00 fun h => by
        rw [← h, zero_mul] at h00
        exact lt_irrefl 0 h00
      have hP00 : 0 < walkLabel M walk 0 0 := lt_of_le_of_ne hP.nonneg_00 fun h => by
        rw [← h, mul_zero] at h00
        exact lt_irrefl 0 h00
      have hP01 : walkLabel M walk 0 1 = 0 := (mul_eq_zero.1 h01).resolve_left ha.ne'
      intro e he'
      rcases List.mem_append.1 he' with he' | he'
      · exact ih hP01 hP00 e he'
      · rw [List.mem_singleton.1 he']
        exact ⟨hb, ha⟩

/-- If the walk label of a walk of nonnegative Möbius matrices has lower left entry `0` and
positive upper left entry, then so does every edge matrix of the walk: every edge map is affine
with positive slope. -/
theorem forall_mem_edges_of_walkLabel_one_zero (hM : ∀ edge, IsNonnegMobius (M edge))
    {start finish : V} (walk : G.Walk start finish) (h10 : walkLabel M walk 1 0 = 0)
    (h00 : 0 < walkLabel M walk 0 0) : ∀ edge ∈ walk.edges, M edge 1 0 = 0 ∧ 0 < M edge 0 0 := by
  induction walk with
  | nil => simp
  | concat edge walk ih =>
      have hP := isNonnegMobius_walkLabel hM walk
      have he := hM edge
      simp only [walkLabel_concat, Matrix.mul_apply, Fin.sum_univ_two] at h10 h00
      have hprod : M edge 1 1 * walkLabel M walk 1 0 = 0 := le_antisymm
        (by nlinarith [mul_nonneg he.nonneg_10 hP.nonneg_00])
        (mul_nonneg he.pos_11.le hP.nonneg_10)
      have hP10 : walkLabel M walk 1 0 = 0 :=
        (mul_eq_zero.1 hprod).resolve_left he.pos_11.ne'
      rw [hP10, mul_zero, add_zero] at h00
      rw [hP10, mul_zero, add_zero] at h10
      have ha : 0 < M edge 0 0 := lt_of_le_of_ne he.nonneg_00 fun h => by
        rw [← h, zero_mul] at h00
        exact lt_irrefl 0 h00
      have hP00 : 0 < walkLabel M walk 0 0 := lt_of_le_of_ne hP.nonneg_00 fun h => by
        rw [← h, mul_zero] at h00
        exact lt_irrefl 0 h00
      have hc : M edge 1 0 = 0 := (mul_eq_zero.1 h10).resolve_right hP00.ne'
      intro e he'
      rcases List.mem_append.1 he' with he' | he'
      · exact ih hP10 hP00 e he'
      · rw [List.mem_singleton.1 he']
        exact ⟨hc, ha⟩

/-- **Möbius edge maps fixing `∞`.**  The extension to `[0, ∞]` of the linear-fractional map of
a nonnegative Möbius matrix sends `∞` to `∞` exactly when the matrix has `c = 0 < a`. -/
theorem ennrealExtension_ofMobius_edgeMap_top_eq_top_iff {edge : E}
    (hM : IsNonnegMobius (M edge)) :
    (ofMobius G M).ennrealExtension.edgeMap edge ⊤ = ⊤ ↔ M edge 1 0 = 0 ∧ 0 < M edge 0 0 := by
  have hd := hM.pos_11
  have hb := hM.nonneg_01
  have ha := hM.nonneg_00
  have hc := hM.nonneg_10
  change (⨆ (x : ℝ) (_ : 0 ≤ x) (_ : ENNReal.ofReal x ≤ ⊤),
    ENNReal.ofReal (mobius (M edge) x)) = ⊤ ↔ _
  constructor
  · intro htop
    by_contra hnot
    have hbound : ∀ x : ℝ, 0 ≤ x →
        mobius (M edge) x ≤ M edge 0 0 / M edge 1 0 + M edge 0 1 / M edge 1 1 := by
      intro x hx
      rcases hc.eq_or_lt with hc0 | hc0
      · have ha0 : M edge 0 0 = 0 := by
          by_contra hne
          exact hnot ⟨hc0.symm, lt_of_le_of_ne ha (Ne.symm hne)⟩
        simp [mobius, ← hc0, ha0]
      · have h1 : mobius (M edge) x ≤ M edge 0 0 / M edge 1 0 := by
          rw [mobius, div_le_div_iff₀ (hM.denom_pos hx) hc0]
          nlinarith [hM.det_nonneg']
        have h2 : 0 ≤ M edge 0 1 / M edge 1 1 := div_nonneg hb hd.le
        linarith
    have hle : (⨆ (x : ℝ) (_ : 0 ≤ x) (_ : ENNReal.ofReal x ≤ ⊤),
        ENNReal.ofReal (mobius (M edge) x)) ≤
          ENNReal.ofReal (M edge 0 0 / M edge 1 0 + M edge 0 1 / M edge 1 1) :=
      iSup₂_le fun x hx => iSup_le fun _ => ENNReal.ofReal_le_ofReal (hbound x hx)
    rw [htop, top_le_iff] at hle
    exact ENNReal.ofReal_ne_top hle
  · rintro ⟨hc0, ha0⟩
    refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    have hx : 0 ≤ (r : ℝ) * M edge 1 1 / M edge 0 0 := by positivity
    have hval : (r : ℝ) ≤ mobius (M edge) ((r : ℝ) * M edge 1 1 / M edge 0 0) := by
      rw [mobius, hc0, zero_mul, zero_add, le_div_iff₀ hd]
      field_simp
      nlinarith [r.2]
    calc (r : ℝ≥0∞) = ENNReal.ofReal r := (ENNReal.ofReal_coe_nnreal).symm
      _ ≤ ENNReal.ofReal (mobius (M edge) ((r : ℝ) * M edge 1 1 / M edge 0 0)) :=
        ENNReal.ofReal_le_ofReal hval
      _ ≤ _ := le_iSup₂_of_le (f := fun (x : ℝ) (_ : 0 ≤ x) =>
          ⨆ (_ : ENNReal.ofReal x ≤ ⊤), ENNReal.ofReal (mobius (M edge) x)) _ hx
          (le_iSup_of_le le_top le_rfl)

/-- **The value of a Möbius edge map at `∞`.**  The extension to `[0, ∞]` of the
linear-fractional map of a nonnegative Möbius matrix `!![a, b; c, d]` sends `∞` to `a / c` when
`c > 0`, to `∞` when `c = 0 < a`, and to `b / d` when `a = c = 0`. -/
theorem ennrealExtension_ofMobius_edgeMap_top {edge : E} (hM : IsNonnegMobius (M edge)) :
    (ofMobius G M).ennrealExtension.edgeMap edge ⊤ =
      if M edge 1 0 = 0 then
        (if M edge 0 0 = 0 then ENNReal.ofReal (M edge 0 1 / M edge 1 1) else ⊤)
      else ENNReal.ofReal (M edge 0 0 / M edge 1 0) := by
  have hd := hM.pos_11
  have ha := hM.nonneg_00
  have hc := hM.nonneg_10
  have hsup : (ofMobius G M).ennrealExtension.edgeMap edge ⊤ =
      ⨆ (x : ℝ) (_ : 0 ≤ x) (_ : ENNReal.ofReal x ≤ ⊤), ENNReal.ofReal (mobius (M edge) x) :=
    rfl
  split_ifs with hc0 ha0
  · have hconst : ∀ x : ℝ, mobius (M edge) x = M edge 0 1 / M edge 1 1 := fun x => by
      simp [mobius, hc0, ha0]
    rw [hsup]
    refine le_antisymm
      (iSup₂_le fun x _ => iSup_le fun _ => ENNReal.ofReal_le_ofReal (hconst x).le) ?_
    exact le_iSup₂_of_le (f := fun (x : ℝ) (_ : 0 ≤ x) =>
      ⨆ (_ : ENNReal.ofReal x ≤ ⊤), ENNReal.ofReal (mobius (M edge) x)) 0 le_rfl
      (le_iSup_of_le le_top (by rw [hconst]))
  · exact (ennrealExtension_ofMobius_edgeMap_top_eq_top_iff hM).2
      ⟨hc0, lt_of_le_of_ne ha (Ne.symm ha0)⟩
  · have hcpos : 0 < M edge 1 0 := lt_of_le_of_ne hc (Ne.symm hc0)
    rw [hsup]
    refine le_antisymm (iSup₂_le fun x hx => iSup_le fun _ => ENNReal.ofReal_le_ofReal ?_) ?_
    · rw [mobius, div_le_div_iff₀ (hM.denom_pos hx) hcpos]
      nlinarith [hM.det_nonneg']
    refine le_of_forall_lt fun z hz => ?_
    have hztop : z ≠ ⊤ := ne_top_of_lt hz
    have hzlt : z.toReal < M edge 0 0 / M edge 1 0 :=
      (ENNReal.lt_ofReal_iff_toReal_lt hztop).1 hz
    set t := z.toReal with ht
    have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
    have hgap : 0 < M edge 0 0 - t * M edge 1 0 := by
      rw [lt_div_iff₀ hcpos] at hzlt
      linarith
    set x := t * M edge 1 1 / (M edge 0 0 - t * M edge 1 0) + 1 with hx
    have hx0 : 0 ≤ x := by positivity
    have hxgap : x * (M edge 0 0 - t * M edge 1 0) =
        t * M edge 1 1 + (M edge 0 0 - t * M edge 1 0) := by
      rw [hx, add_mul, div_mul_cancel₀ _ hgap.ne', one_mul]
    have hval : t < mobius (M edge) x := by
      rw [mobius, lt_div_iff₀ (hM.denom_pos hx0)]
      nlinarith [hM.nonneg_01]
    calc z = ENNReal.ofReal t := (ENNReal.ofReal_toReal hztop).symm
      _ < ENNReal.ofReal (mobius (M edge) x) :=
          (ENNReal.ofReal_lt_ofReal_iff (ht0.trans_lt hval)).2 hval
      _ ≤ _ := le_iSup₂_of_le (f := fun (y : ℝ) (_ : 0 ≤ y) =>
          ⨆ (_ : ENNReal.ofReal y ≤ ⊤), ENNReal.ofReal (mobius (M edge) y)) x hx0
          (le_iSup_of_le le_top le_rfl)

namespace IsConcaveOnFinite

variable {T : Transport G fun _ : V => ℝ≥0∞}

/-- Along a walk of edges tight at a family `y` with `y = ∞` at the finish, a transport concave
on finite values has `y = ∞` at every vertex of the walk, and every edge map of the walk sends
`∞` to `∞`. -/
theorem eq_top_of_forall_isTightAt {R : Transport G fun _ : V => ℝ}
    (hT : IsConcaveOnFinite T R) {y : V → ℝ≥0∞} {start finish : V} (walk : G.Walk start finish)
    (htight : ∀ edge ∈ walk.edges, T.IsTightAt y edge) (hfinish : y finish = ⊤) :
    y start = ⊤ ∧ ∀ edge ∈ walk.edges, y (G.source edge) = ⊤ ∧ T.edgeMap edge ⊤ = ⊤ := by
  have hstep : ∀ edge ∈ walk.edges, y (G.target edge) = ⊤ → y (G.source edge) = ⊤ := by
    intro edge hedge htarget
    have hmap : T.edgeMap edge (y (G.source edge)) = ⊤ := (htight edge hedge).trans htarget
    by_contra hne
    rw [← ENNReal.ofReal_toReal hne, hT.edgeMap_ofReal edge ENNReal.toReal_nonneg] at hmap
    exact ENNReal.ofReal_ne_top hmap
  obtain ⟨hstart, hedges⟩ :=
    walk.forall_mem_edges_of_finish (P := fun vertex => y vertex = ⊤) hstep hfinish
  refine ⟨hstart, fun edge hedge => ⟨(hedges edge hedge).1, ?_⟩⟩
  have hmap := htight edge hedge
  rw [IsTightAt, (hedges edge hedge).1, (hedges edge hedge).2] at hmap
  exact hmap

/-- For an edge whose matrix has `b = 0 < a`, a lax section vanishing at the target vanishes at
the source: such an edge map sends positive values to positive values. -/
theorem source_eq_zero_of_target_eq_zero (hT : IsConcaveOnFinite T (ofMobius G M))
    (hmono : T.IsMonotone) (hM : ∀ edge, IsNonnegMobius (M edge)) {z : V → ℝ≥0∞}
    (hz : T.IsLaxSection z) {edge : E} (h01 : M edge 0 1 = 0) (h00 : 0 < M edge 0 0)
    (htarget : z (G.target edge) = 0) : z (G.source edge) = 0 := by
  by_contra hne
  obtain ⟨r, hr, hlt, hrz⟩ := ENNReal.lt_iff_exists_real_btwn.1 (pos_iff_ne_zero.2 hne)
  have hr0 : 0 < r := ENNReal.ofReal_pos.1 hlt
  have hval : 0 < mobius (M edge) r := by
    rw [mobius, h01, add_zero]
    exact div_pos (mul_pos h00 hr0) ((hM edge).denom_pos hr)
  have hle : T.edgeMap edge (ENNReal.ofReal r) ≤ 0 :=
    ((hmono edge hrz.le).trans (hz edge)).trans htarget.le
  rw [hT.edgeMap_ofReal edge hr, ofMobius_edgeMap, nonpos_iff_eq_zero,
    ENNReal.ofReal_eq_zero] at hle
  exact hval.not_ge hle

/-- **Which holonomy fixed points occur, on walk labels.**  Let the edge maps be monotone maps of
`[0, ∞]` given on finite values by nonnegative Möbius matrices, let `z` be a lax section, and
let `cycle` be a closed walk at `base` all of whose edges are tight at a family `y` with
`z base < y base`.  Then the walk label `P` of `cycle` is a positive multiple of the identity
matrix, or `y base = ∞`, or `z base = 0` and the holonomy fixes `0`, has `γ = P 1 0 > 0` and
`α = P 0 0 > δ = P 1 1`, and `y base` is its positive fixed point `(α - δ) / γ`. -/
theorem walkLabel_trichotomy_of_isTightAt (hmono : T.IsMonotone)
    (hM : ∀ edge, IsNonnegMobius (M edge)) (hT : IsConcaveOnFinite T (ofMobius G M))
    {y z : V → ℝ≥0∞} (hz : T.IsLaxSection z) {base : V} (cycle : G.Walk base base)
    (htight : ∀ edge ∈ cycle.edges, T.IsTightAt y edge) (hlt : z base < y base) :
    (walkLabel M cycle 0 1 = 0 ∧ walkLabel M cycle 1 0 = 0 ∧
        walkLabel M cycle 0 0 = walkLabel M cycle 1 1) ∨
      y base = ⊤ ∨
      (z base = 0 ∧ walkLabel M cycle 0 1 = 0 ∧ 0 < walkLabel M cycle 1 0 ∧
        walkLabel M cycle 1 1 < walkLabel M cycle 0 0 ∧
        y base = ENNReal.ofReal
          ((walkLabel M cycle 0 0 - walkLabel M cycle 1 1) / walkLabel M cycle 1 0)) := by
  rcases eq_or_ne (y base) ⊤ with htop | htop
  · exact Or.inr (Or.inl htop)
  have hzfin : z base ≠ ⊤ := (hlt.trans_le le_top).ne
  have hhol : ∀ x : ℝ, 0 ≤ x →
      T.walkMap cycle (ENNReal.ofReal x) = ENNReal.ofReal (mobius (walkLabel M cycle) x) :=
    fun x hx => by rw [hT.walkMap_ofReal cycle hx, walkMap_ofMobius hM cycle hx]
  have hfixed := walkMap_eq_of_forall_isTightAt cycle htight
  have hpre := hz.holonomy_le hmono cycle
  rw [holonomy] at hpre
  have hP := isNonnegMobius_walkLabel hM cycle
  generalize walkLabel M cycle = P at hhol hP ⊢
  set p := (y base).toReal
  set q := (z base).toReal
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have hyp : y base = ENNReal.ofReal p := (ENNReal.ofReal_toReal htop).symm
  have hzq : z base = ENNReal.ofReal q := (ENNReal.ofReal_toReal hzfin).symm
  have hqp : q < p := (ENNReal.toReal_lt_toReal hzfin htop).2 hlt
  have hp : 0 < p := hq0.trans_lt hqp
  have hfix : mobius P p = p := by
    rw [hyp, hhol p hp0] at hfixed
    exact (ENNReal.ofReal_eq_ofReal_iff (hP.mapsTo hp0) hp0).1 hfixed
  have hpre' : mobius P q ≤ q := by
    rw [hzq, hhol q hq0] at hpre
    exact (ENNReal.ofReal_le_ofReal_iff hq0).1 hpre
  rcases hq0.eq_or_lt with hq | hq
  · have h01 : P 0 1 = 0 := by
      by_contra hne
      have hpos := hP.mobius_zero_pos_iff.2 (lt_of_le_of_ne hP.nonneg_01 (Ne.symm hne))
      rw [← hq] at hpre'
      exact hpos.not_ge hpre'
    rcases hP.nonneg_10.eq_or_lt with h10 | h10
    · exact Or.inl ⟨h01, h10.symm,
        ((hP.mobius_eq_self_iff_of_affine h01 h10.symm p).1 hfix).resolve_left hp.ne'⟩
    have hda : P 1 1 ≤ P 0 0 := by
      by_contra hlt'
      exact ((hP.forall_pos_mobius_ne_iff h01).2
        ⟨fun h => absurd h h10.ne', fun _ => (not_le.1 hlt').le⟩ p hp) hfix
    have hmem : p ∈ {x : ℝ | 0 ≤ x ∧ mobius P x = x} := ⟨hp0, hfix⟩
    rw [hP.fixedPoints_eq_of_upperRight_eq_zero h01 h10 hda] at hmem
    rcases hmem with hp' | hp'
    · exact absurd hp' hp.ne'
    have hp' : p = (P 0 0 - P 1 1) / P 1 0 := hp'
    have hgap : P 1 1 < P 0 0 := by
      have := hp'.symm ▸ hp
      exact sub_pos.1 ((div_pos_iff_of_pos_right h10).1 this)
    refine Or.inr (Or.inr ⟨?_, h01, h10, hgap, ?_⟩)
    · rw [hzq, ← hq, ENNReal.ofReal_zero]
    · rw [hyp, hp']
  · refine Or.inl ((hP.eqOn_id_Icc_iff hp).1 ?_)
    by_contra hnot
    exact hqp.not_ge (le_of_le_apply_of_apply_le_of_not_eqOn hP.concaveOn
      (hP.mapsTo (mem_Ici.2 le_rfl)) hfix.ge hq hpre' hnot)

/-- **Which holonomy fixed points occur.**  Under the hypotheses of
`Maths.Transport.IsConcaveOnFinite.walkLabel_trichotomy_of_isTightAt`, one of the following
holds.

1. The walk label is a positive multiple of the identity matrix, and every edge matrix of the
   closed walk is diagonal with positive entries: every edge map is linear with positive slope.
2. `y = ∞` at every vertex of the closed walk, and every edge map of the closed walk sends `∞`
   to `∞`; for the extension to `[0, ∞]` this means `c = 0 < a`
   (`Maths.Transport.ennrealExtension_ofMobius_edgeMap_top_eq_top_iff`).
3. `z base = 0`, the walk label has `b = 0`, `γ > 0` and `α > δ`, `y base` is the positive fixed
   point `(α - δ) / γ` of the holonomy, every edge matrix of the closed walk has `b = 0 < a`, and
   `z` vanishes at every vertex of the closed walk. -/
theorem trichotomy_of_isTightAt (hmono : T.IsMonotone)
    (hM : ∀ edge, IsNonnegMobius (M edge)) (hT : IsConcaveOnFinite T (ofMobius G M))
    {y z : V → ℝ≥0∞} (hz : T.IsLaxSection z) {base : V} (cycle : G.Walk base base)
    (htight : ∀ edge ∈ cycle.edges, T.IsTightAt y edge) (hlt : z base < y base) :
    (walkLabel M cycle 0 1 = 0 ∧ walkLabel M cycle 1 0 = 0 ∧
        walkLabel M cycle 0 0 = walkLabel M cycle 1 1 ∧
        ∀ edge ∈ cycle.edges, M edge 0 1 = 0 ∧ M edge 1 0 = 0 ∧ 0 < M edge 0 0) ∨
      (y base = ⊤ ∧ ∀ edge ∈ cycle.edges, y (G.source edge) = ⊤ ∧ T.edgeMap edge ⊤ = ⊤) ∨
      (z base = 0 ∧ walkLabel M cycle 0 1 = 0 ∧ 0 < walkLabel M cycle 1 0 ∧
        walkLabel M cycle 1 1 < walkLabel M cycle 0 0 ∧
        y base = ENNReal.ofReal
          ((walkLabel M cycle 0 0 - walkLabel M cycle 1 1) / walkLabel M cycle 1 0) ∧
        ∀ edge ∈ cycle.edges, M edge 0 1 = 0 ∧ 0 < M edge 0 0 ∧ z (G.source edge) = 0) := by
  have hP := isNonnegMobius_walkLabel hM cycle
  rcases hT.walkLabel_trichotomy_of_isTightAt hmono hM hz cycle htight hlt with
    ⟨h01, h10, h00⟩ | htop | ⟨hzero, h01, h10, hgap, hval⟩
  · have hpos : 0 < walkLabel M cycle 0 0 := h00 ▸ hP.pos_11
    refine Or.inl ⟨h01, h10, h00, fun edge hedge => ?_⟩
    obtain ⟨hb, ha⟩ := forall_mem_edges_of_walkLabel_zero_one hM cycle h01 hpos edge hedge
    exact ⟨hb, (forall_mem_edges_of_walkLabel_one_zero hM cycle h10 hpos edge hedge).1, ha⟩
  · exact Or.inr (Or.inl ⟨htop, (hT.eq_top_of_forall_isTightAt cycle htight htop).2⟩)
  · have hpos : 0 < walkLabel M cycle 0 0 := hP.pos_11.trans hgap
    have hedges := forall_mem_edges_of_walkLabel_zero_one hM cycle h01 hpos
    obtain ⟨-, hzedges⟩ := cycle.forall_mem_edges_of_finish (P := fun vertex => z vertex = 0)
      (fun edge hedge => hT.source_eq_zero_of_target_eq_zero hmono hM hz (hedges edge hedge).1
        (hedges edge hedge).2) hzero
    exact Or.inr (Or.inr ⟨hzero, h01, h10, hgap, hval, fun edge hedge =>
      ⟨(hedges edge hedge).1, (hedges edge hedge).2, (hzedges edge hedge).1⟩⟩)

/-- **Dormant activation.**  Let the edge maps be monotone maps of `[0, ∞]` given on finite
values by nonnegative Möbius matrices, with finitely many edges.  If a finite Bellman fixed
point `y` lies strictly above the least fixed point at some vertex, then some nonempty closed
walk, all of whose edges are tight at `y`, has a base where `y` lies strictly above the least
fixed point, and its walk label `P` has `P 0 1 = 0`: its holonomy fixes `0`.  Either `P` is a
positive multiple of the identity matrix, or the least fixed point vanishes at the base and the
value of `y` there is the positive fixed point `(α - δ) / γ` of the holonomy. -/
theorem exists_dormant_of_lt [Finite E] (hmono : T.IsMonotone)
    (hM : ∀ edge, IsNonnegMobius (M edge)) (hT : IsConcaveOnFinite T (ofMobius G M))
    {lower y : V → ℝ≥0∞} (hy : T.bellman lower y = y) (hyfin : ∀ vertex, y vertex ≠ ⊤)
    {vertex : V} (hvertex : T.leastLaxMajorant lower vertex < y vertex) :
    ∃ (base : V) (cycle : G.Walk base base), 0 < cycle.length ∧
      (∀ edge ∈ cycle.edges, T.IsTightAt y edge) ∧ T.leastLaxMajorant lower base < y base ∧
      walkLabel M cycle 0 1 = 0 ∧
      ((walkLabel M cycle 1 0 = 0 ∧ walkLabel M cycle 0 0 = walkLabel M cycle 1 1) ∨
        (T.leastLaxMajorant lower base = 0 ∧ 0 < walkLabel M cycle 1 0 ∧
          walkLabel M cycle 1 1 < walkLabel M cycle 0 0 ∧
          y base = ENNReal.ofReal
            ((walkLabel M cycle 0 0 - walkLabel M cycle 1 1) / walkLabel M cycle 1 0))) := by
  have hex : ∃ base, T.IsTightCycleVertex y base ∧ T.leastLaxMajorant lower base < y base := by
    by_contra hnone
    push Not at hnone
    exact (not_le.2 hvertex) (_root_.Maths.Transport.le_of_bellman_eq_of_bellman_le hmono hy
      (bellman_leastLaxMajorant hmono lower).le hnone vertex)
  obtain ⟨base, ⟨cycle, hpos, htight⟩, hlt⟩ := hex
  refine ⟨base, cycle, hpos, htight, hlt, ?_⟩
  rcases hT.walkLabel_trichotomy_of_isTightAt hmono hM (isLaxSection_leastLaxMajorant hmono lower)
      cycle htight hlt with ⟨h01, h10, h00⟩ | htop | ⟨hzero, h01, h10, hgap, hval⟩
  · exact ⟨h01, Or.inl ⟨h10, h00⟩⟩
  · exact absurd htop (hyfin base)
  · exact ⟨h01, Or.inr ⟨hzero, h10, hgap, hval⟩⟩

end IsConcaveOnFinite

/-- If every edge matrix of a walk has lower left entry `0`, so does its walk label. -/
theorem walkLabel_one_zero_eq_zero {start finish : V} (walk : G.Walk start finish)
    (hedges : ∀ edge ∈ walk.edges, M edge 1 0 = 0) : walkLabel M walk 1 0 = 0 := by
  induction walk with
  | nil => simp
  | concat edge walk ih =>
      simp only [walkLabel_concat, Matrix.mul_apply, Fin.sum_univ_two,
        hedges edge (by simp), ih fun e he => hedges e (by simp [he]), zero_mul, mul_zero,
        add_zero]

/-- **The top value on a tight closed walk.**  For the extension to `[0, ∞]` of the
linear-fractional maps of nonnegative Möbius matrices, let `z` be a lax section and `cycle` a
closed walk at `base` all of whose edges are tight at a family `y` with `z base < y base = ∞`.
Then every edge matrix of `cycle` has `c = 0 < a`, so the holonomy is affine,
`y ↦ (α y + β) / δ`.  Its slope `α / δ` is below `1`, so that `∞` is its repelling fixed point,
or `β = 0` and the holonomy is the identity, or `β = 0`, the slope exceeds `1` and
`z base = 0`. -/
theorem walkLabel_of_isTightAt_of_eq_top (hM : ∀ edge, IsNonnegMobius (M edge))
    {y z : V → ℝ≥0∞} (hz : (ofMobius G M).ennrealExtension.IsLaxSection z) {base : V}
    (cycle : G.Walk base base)
    (htight : ∀ edge ∈ cycle.edges, (ofMobius G M).ennrealExtension.IsTightAt y edge)
    (hlt : z base < y base) (htop : y base = ⊤) :
    (∀ edge ∈ cycle.edges, M edge 1 0 = 0 ∧ 0 < M edge 0 0) ∧ walkLabel M cycle 1 0 = 0 ∧
      (walkLabel M cycle 0 0 < walkLabel M cycle 1 1 ∨
        (walkLabel M cycle 0 1 = 0 ∧ (walkLabel M cycle 0 0 = walkLabel M cycle 1 1 ∨
          (walkLabel M cycle 1 1 < walkLabel M cycle 0 0 ∧ z base = 0)))) := by
  have hT := isConcaveOnFinite_ennrealExtension (R := ofMobius G M) fun edge =>
    (hM edge).isConcaveMonotoneSelfMap
  have hedges : ∀ edge ∈ cycle.edges, M edge 1 0 = 0 ∧ 0 < M edge 0 0 := fun edge hedge =>
    (ennrealExtension_ofMobius_edgeMap_top_eq_top_iff (hM edge)).1
      ((hT.eq_top_of_forall_isTightAt cycle htight htop).2 edge hedge).2
  have h10 := walkLabel_one_zero_eq_zero cycle fun edge hedge => (hedges edge hedge).1
  refine ⟨hedges, h10, ?_⟩
  have hzfin : z base ≠ ⊤ := (hlt.trans_le le_top).ne
  have hpre := hz.holonomy_le (isMonotone_ennrealExtension _) cycle
  have hP := isNonnegMobius_walkLabel hM cycle
  set q := (z base).toReal
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have hzq : z base = ENNReal.ofReal q := (ENNReal.ofReal_toReal hzfin).symm
  rw [holonomy, hzq, hT.walkMap_ofReal cycle hq0, walkMap_ofMobius hM cycle hq0,
    ENNReal.ofReal_le_ofReal_iff hq0, mobius, h10, zero_mul, zero_add,
    div_le_iff₀ hP.pos_11] at hpre
  rcases lt_or_ge (walkLabel M cycle 0 0) (walkLabel M cycle 1 1) with hslope | hslope
  · exact Or.inl hslope
  have hprod : 0 ≤ (walkLabel M cycle 0 0 - walkLabel M cycle 1 1) * q :=
    mul_nonneg (sub_nonneg.2 hslope) hq0
  have h01 : walkLabel M cycle 0 1 = 0 := le_antisymm (by nlinarith) hP.nonneg_01
  refine Or.inr ⟨h01, ?_⟩
  rcases hslope.eq_or_lt with heq | hgt
  · exact Or.inl heq.symm
  refine Or.inr ⟨hgt, ?_⟩
  have hq : q = 0 := by
    by_contra hne
    have : 0 < (walkLabel M cycle 0 0 - walkLabel M cycle 1 1) * q :=
      mul_pos (sub_pos.2 hgt) (lt_of_le_of_ne hq0 (Ne.symm hne))
    nlinarith
  rw [hzq, hq, ENNReal.ofReal_zero]
/-! ### A dormant loop -/

/-- The extension to `[0, ∞]` of the one-vertex Möbius network whose loop is
`y ↦ 2 y / (y + 1)`, of matrix `!![2, 0; 1, 1]`. -/
def dormantLoop : Transport (⟨fun _ => (), fun _ => ()⟩ : EdgeGraph Unit Unit) fun _ => ℝ≥0∞ :=
  (ofMobius _ fun _ => !![2, 0; 1, 1]).ennrealExtension

private theorem isNonnegMobius_dormantLoop : IsNonnegMobius !![(2 : ℝ), 0; 1, 1] :=
  ⟨by simp, by simp, by simp, by simp, by simp [Matrix.det_fin_two]⟩

/-- The dormant loop is monotone and concave on finite values, with real part the Möbius
transport of `!![2, 0; 1, 1]`. -/
theorem isConcaveOnFinite_dormantLoop :
    dormantLoop.IsMonotone ∧ IsConcaveOnFinite dormantLoop
      (ofMobius _ fun _ => !![2, 0; 1, 1]) :=
  ⟨isMonotone_ennrealExtension _,
    isConcaveOnFinite_ennrealExtension fun _ => isNonnegMobius_dormantLoop.isConcaveMonotoneSelfMap⟩

private theorem dormantLoop_edgeMap_ofReal {x : ℝ} (hx : 0 ≤ x) :
    dormantLoop.edgeMap () (ENNReal.ofReal x) =
      ENNReal.ofReal (mobius !![(2 : ℝ), 0; 1, 1] x) :=
  ennrealExtension_edgeMap_ofReal isNonnegMobius_dormantLoop.monotoneOn hx

private theorem bellman_dormantLoop (y : Unit → ℝ≥0∞) :
    dormantLoop.bellman 0 y = fun _ => dormantLoop.edgeMap () (y ()) := by
  funext u
  change 0 ⊔ dormantLoop.incomingSup y u = _
  rw [bot_eq_zero'.symm, bot_sup_eq]
  exact le_antisymm (iSup_le fun ⟨(), _⟩ => le_rfl) (le_iSup_of_le ⟨(), rfl⟩ le_rfl)

/-- **Two fixed points from a dormant loop.**  For the loop `y ↦ 2 y / (y + 1)` with lower data
`0`, the Bellman fixed points are exactly `0` and `1`.  The holonomy fixes `0` and has the
positive fixed point `1`, so a second fixed point appears above the least one. -/
theorem bellman_dormantLoop_eq_iff (y : Unit → ℝ≥0∞) :
    dormantLoop.bellman 0 y = y ↔ y = 0 ∨ y = 1 := by
  have hM := isNonnegMobius_dormantLoop
  rw [bellman_dormantLoop]
  constructor
  · intro h
    have hy : dormantLoop.edgeMap () (y ()) = y () := congrFun h ()
    have hfun : ∀ c : ℝ≥0∞, y () = c → y = fun _ => c := fun c hc => funext fun u => hc
    rcases eq_or_ne (y ()) ⊤ with htop | htop
    · exfalso
      have hle : dormantLoop.edgeMap () ⊤ ≤ 2 := by
        refine iSup₂_le fun x hx => iSup_le fun _ => ?_
        rw [← ENNReal.ofReal_ofNat 2]
        refine ENNReal.ofReal_le_ofReal ?_
        change mobius !![(2 : ℝ), 0; 1, 1] x ≤ 2
        simp only [mobius, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
        rw [div_le_iff₀ (by positivity)]
        linarith
      rw [← htop, hy, htop, top_le_iff] at hle
      exact ENNReal.ofNat_ne_top hle
    · set r := (y ()).toReal
      have hr : 0 ≤ r := ENNReal.toReal_nonneg
      have hyr : y () = ENNReal.ofReal r := (ENNReal.ofReal_toReal htop).symm
      rw [hyr, dormantLoop_edgeMap_ofReal hr] at hy
      have hfix := (ENNReal.ofReal_eq_ofReal_iff (hM.mapsTo hr) hr).1 hy
      have hmem : r ∈ {x : ℝ | 0 ≤ x ∧ mobius !![(2 : ℝ), 0; 1, 1] x = x} := ⟨hr, hfix⟩
      rw [hM.fixedPoints_eq_of_upperRight_eq_zero (by simp) (by simp) (by norm_num)] at hmem
      rcases hmem with h0 | h1
      · refine Or.inl (hfun 0 ?_)
        rw [hyr, h0, ENNReal.ofReal_zero]
      · refine Or.inr (hfun 1 ?_)
        rw [hyr, h1]
        norm_num
  · rintro (rfl | rfl) <;> funext u
    · change dormantLoop.edgeMap () 0 = 0
      rw [← ENNReal.ofReal_zero, dormantLoop_edgeMap_ofReal le_rfl]
      simp [mobius]
    · change dormantLoop.edgeMap () 1 = 1
      rw [← ENNReal.ofReal_one, dormantLoop_edgeMap_ofReal zero_le_one]
      norm_num [mobius]

/-- The least fixed point of the dormant loop with lower data `0` is `0`. -/
theorem leastLaxMajorant_dormantLoop : dormantLoop.leastLaxMajorant 0 = 0 := by
  refine le_antisymm (leastLaxMajorant_le le_rfl fun _ => ?_) (le_leastLaxMajorant _)
  have h := congrFun ((bellman_dormantLoop_eq_iff 0).2 (Or.inl rfl)) ()
  rw [bellman_dormantLoop] at h
  exact h.le

end Transport

end Maths
