/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.Closure
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.ConditionallyCompleteLattice.WithTop

/-!
# Backward relaxation of upper bounds

Let `T` be a transport with complete-lattice fibers whose edge maps have upper adjoints `adj`:
`T.edgeMap e y ≤ z ↔ y ≤ adj e z`.  The upper adjoints are the edge maps of a transport on the
reverse graph, `Maths.Transport.backward`, and the upper adjoint of a walk map is the walk map of
the reversed walk in it, the upper adjoints composed in reverse order.

*Backward relaxation* from a level `ξ` at a vertex `v` starts from the family that is `ξ` at `v`
and `⊤` elsewhere, and replaces a family `U` by `U ⊓ incomingInf U` in the backward transport:
the value at `u` is lowered to the upper adjoint of the value at the target of each edge leaving
`u`.  After `k` rounds the value at `u` is the meet, over the walks `W` from `u` to `v` with at
most `k` edges, of the upper adjoint of the walk map of `W` at `ξ`.  The fixed points of one
round are exactly the lax sections of `T`, so a stable family above the lower data bounds the
least lax majorant, and its value at `v` is at most `ξ`.

Conversely, a lax section `x` of `T` with `x v ≤ ξ` stays below every round.  Stabilization needs
more.  Suppose that every point above `x b` is a pre-fixed point of the holonomy of every closed
walk at `b`.  A walk that repeats a vertex `w` splits as `W₁ D W₂` with `D` a nonempty closed walk
at `w`; the upper adjoint `z` of `W₂` at `ξ` lies above `x w`, so `z` is a pre-fixed point of the
holonomy of `D`, and the upper adjoint of the holonomy of `D` does not lower `z`.  Deleting `D`
therefore does not raise the bound, and on finitely many vertices the walks visiting pairwise
distinct vertices already give the meet: the relaxation is stable after `card V - 1` rounds.
Together, `x* v ≤ ξ` for the least lax majorant `x*` exactly when the relaxation becomes stable
within `card V` rounds at a family above the lower data.  For subhomogeneous edge maps of
`[0, ∞]` the hypothesis on holonomies holds at a least lax majorant that is positive at every
vertex, since positive pre-fixed points of a subhomogeneous map form an up-set.

An edge map of `[0, ∞]` with `0 < T.edgeMap e 0` has no upper adjoint, because a lower adjoint
preserves `⊥`.  Adjoining a bottom element to every fiber, fixed by every edge map
(`Maths.Transport.withBot`), repairs this without changing least lax majorants above lower data
in the original fibers; the adjoined `⊥` is the value of an upper adjoint at a level that no
input reaches.

**Positivity.**  When every edge map is positive at every point above `⊥` or vanishes there, the
vertices where the least lax majorant is above `⊥` form the least set containing the vertices
with lower data above `⊥` and the targets of the edges with `⊥ < T.edgeMap e ⊥`, and closed
under the edges whose maps are positive above `⊥`.  On such a set the least lax majorant is the
least lax majorant of the induced transport, whose lower data also receive `T.edgeMap e ⊥` from
every edge entering the set.

## Main definitions

* `Maths.Transport.backward`: the transport on the reverse graph with prescribed edge maps from
  targets to sources.
* `Maths.Transport.backwardRelax` and `Maths.Transport.backwardRelaxation`: one round, and the
  rounds from a level at a vertex.
* `Maths.Transport.withBot`: the transport with a bottom element adjoined to every fiber.
* `Maths.Transport.IsPositivityClosed`: a set of vertices containing the sources of positivity and
  closed under positive edge maps.
* `Maths.Transport.induce` and `Maths.Transport.inducedLower`: the induced transport on a set of
  vertices, and its lower data.

## Main results

* `Maths.Transport.galoisConnection_walkMap`: the upper adjoint of a walk map.
* `Maths.Transport.backwardRelaxation_eq_iInf`: the rounds as meets over bounded walks.
* `Maths.Transport.backwardRelax_eq_self_iff`: stable families are the lax sections.
* `Maths.Transport.leastLaxMajorant_le_of_backwardRelaxation`: a stable round above the lower
  data bounds the least lax majorant.
* `Maths.Transport.le_backwardRelaxation`: a lax section below the level stays below every round.
* `Maths.Transport.exists_walkMap_backward_le`: long walks are dominated by short ones.
* `Maths.Transport.backwardRelaxation_eq_of_le`: stabilization after `card V - 1` rounds.
* `Maths.Transport.leastLaxMajorant_le_iff_backwardRelaxation`: **the decision theorem**.
* `Maths.Transport.leastLaxMajorant_withBot` and
  `Maths.Transport.leastLaxMajorant_le_iff_backwardRelaxation_withBot`: the decision theorem with
  an adjoined bottom element.
* `Maths.Transport.isLeast_setOf_bot_lt_leastLaxMajorant`: **positivity reduction**, the support
  of the least lax majorant.
* `Maths.Transport.leastLaxMajorant_induce`: the least lax majorant on a positivity-closed set.

## Implementation notes

The relaxation is stated for an arbitrary family `adj` with a Galois connection on every edge,
and the stabilization for an arbitrary lax section with the up-closure property of holonomies;
neither needs a particular fiber.  The value *none* of an upper adjoint that no input reaches is
the adjoined `⊥` of `Maths.Transport.withBot`.

## Tags

backward relaxation, residual, residuated map, Galois connection, upper adjoint, decision
oracle, Bellman-Ford, least fixed point, subhomogeneous map, positivity reduction
-/

@[expose] public section

noncomputable section

namespace Maths
namespace Transport

universe uV uE uF

variable {V : Type uV} {E : Type uE} {G : EdgeGraph V E} {Fiber : V → Type uF}

/-! ### The backward transport -/

/-- The transport on the reverse graph with prescribed maps from the target fiber to the source
fiber of every edge.  With upper adjoints of the edge maps of a transport, its walk maps along
reversed walks are the upper adjoints of the walk maps
(`Maths.Transport.galoisConnection_walkMap`). -/
def backward (adj : ∀ edge : E, Fiber (G.target edge) → Fiber (G.source edge)) :
    Transport G.reverse Fiber where
  edgeMap := adj

variable {adj : ∀ edge : E, Fiber (G.target edge) → Fiber (G.source edge)}
variable {start middle finish : V}

@[simp] theorem backward_edgeMap (edge : E) : (backward adj).edgeMap edge = adj edge := rfl

/-- Along a reversed walk the backward transport applies the last edge first. -/
theorem walkMap_backward_reverse_concat (edge : E) (walk : G.Walk start (G.source edge))
    (point : Fiber (G.target edge)) :
    (backward adj).walkMap (walk.concat edge).reverse point =
      (backward adj).walkMap walk.reverse (adj edge point) := by
  rw [EdgeGraph.Walk.reverse_concat, walkMap_append]
  rfl

/-- Along a reversed concatenation the backward transport traverses the second walk first. -/
theorem walkMap_backward_reverse_append (first : G.Walk start middle)
    (second : G.Walk middle finish) (point : Fiber finish) :
    (backward adj).walkMap (first.append second).reverse point =
      (backward adj).walkMap first.reverse ((backward adj).walkMap second.reverse point) := by
  rw [EdgeGraph.Walk.reverse_append, walkMap_append]

/-- **The upper adjoint of a walk map.**  When every edge map has an upper adjoint, the walk map
of a walk has as upper adjoint the walk map of the reversed walk in the backward transport. -/
theorem galoisConnection_walkMap [∀ vertex, Preorder (Fiber vertex)] {T : Transport G Fiber}
    (hgc : ∀ edge, GaloisConnection (T.edgeMap edge) (adj edge)) (walk : G.Walk start finish) :
    GaloisConnection (T.walkMap walk) ((backward adj).walkMap walk.reverse) := by
  induction walk with
  | nil => exact GaloisConnection.id
  | concat edge walk ih =>
      have hcomp := ih.compose (hgc edge)
      intro point bound
      rw [walkMap_concat, walkMap_backward_reverse_concat]
      exact hcomp point bound

/-! ### Backward relaxation -/

section Relaxation

variable [∀ vertex, CompleteLattice (Fiber vertex)]

variable (adj) in
/-- One round of backward relaxation: the meet of a family with the backward transport of its
values across every edge leaving each vertex. -/
def backwardRelax (bound : ∀ vertex, Fiber vertex) : ∀ vertex, Fiber vertex :=
  bound ⊓ (backward adj).incomingInf bound

variable (adj) in
/-- Backward relaxation from a level at a vertex: `rounds` rounds of
`Maths.Transport.backwardRelax`, starting from the family that is the level at the vertex and `⊤`
elsewhere. -/
def backwardRelaxation [DecidableEq V] (finish : V) (level : Fiber finish) (rounds : ℕ) :
    ∀ vertex, Fiber vertex :=
  (backwardRelax adj)^[rounds] (Function.update ⊤ finish level)

variable {T : Transport G Fiber}

/-- One more round is one more application of `Maths.Transport.backwardRelax`. -/
theorem backwardRelaxation_succ [DecidableEq V] (finish : V) (level : Fiber finish)
    (rounds : ℕ) :
    backwardRelaxation adj finish level (rounds + 1) =
      backwardRelax adj (backwardRelaxation adj finish level rounds) :=
  Function.iterate_succ_apply' _ _ _

/-- The rounds as meets over walks of the reverse graph. -/
theorem backwardRelaxation_eq_iInf_reverse [DecidableEq V]
    (hgc : ∀ edge, GaloisConnection (T.edgeMap edge) (adj edge)) (finish : V)
    (level : Fiber finish) (rounds : ℕ) (vertex : V) :
    backwardRelaxation adj finish level rounds vertex =
      ⨅ (walk : G.reverse.Walk finish vertex) (_ : walk.length ≤ rounds),
        (backward adj).walkMap walk level := by
  induction rounds generalizing vertex with
  | zero =>
      simp only [backwardRelaxation, Function.iterate_zero, id]
      by_cases hvertex : vertex = finish
      · subst hvertex
        rw [Function.update_self]
        refine le_antisymm (le_iInf₂ fun walk hwalk => ?_)
          (iInf₂_le EdgeGraph.Walk.nil (Nat.le_refl 0))
        rw [EdgeGraph.Walk.eq_nil_of_length_eq_zero (Nat.le_zero.1 hwalk)]
        rfl
      · rw [Function.update_of_ne hvertex, Pi.top_apply]
        exact le_antisymm (le_iInf₂ fun walk hwalk => absurd
          (EdgeGraph.Walk.eq_of_length_eq_zero walk (Nat.le_zero.1 hwalk)).symm hvertex) le_top
  | succ rounds ih =>
      rw [backwardRelaxation_succ, backwardRelax, Pi.inf_apply]
      refine le_antisymm (le_iInf₂ fun walk hwalk => ?_) (le_inf ?_ ?_)
      · cases walk with
        | nil =>
            exact inf_le_left.trans ((ih _).le.trans (iInf₂_le EdgeGraph.Walk.nil (Nat.zero_le _)))
        | concat edge walk =>
            refine inf_le_right.trans ((incomingInf_le_edgeMap _ edge).trans ?_)
            rw [walkMap_concat]
            refine (hgc edge).monotone_u ?_
            rw [ih]
            exact iInf₂_le walk (by simpa using hwalk)
      · rw [ih]
        exact iInf₂_mono' fun walk hwalk => ⟨walk, hwalk.trans (Nat.le_succ rounds), le_rfl⟩
      · refine le_iInf fun ⟨edge, hedge⟩ => ?_
        subst hedge
        rw [fiberCast_rfl, ih, backward_edgeMap, (hgc edge).u_iInf₂]
        exact le_iInf₂ fun walk hwalk => iInf₂_le (walk.concat edge) (by simpa using hwalk)

/-- **The rounds as meets over bounded walks.**  After `rounds` rounds of backward relaxation
from `level` at `finish`, the value at a vertex is the meet, over the walks from the vertex to
`finish` with at most `rounds` edges, of the upper adjoint of the walk map at `level`. -/
theorem backwardRelaxation_eq_iInf [DecidableEq V]
    (hgc : ∀ edge, GaloisConnection (T.edgeMap edge) (adj edge)) (finish : V)
    (level : Fiber finish) (rounds : ℕ) (vertex : V) :
    backwardRelaxation adj finish level rounds vertex =
      ⨅ (walk : G.Walk vertex finish) (_ : walk.length ≤ rounds),
        (backward adj).walkMap walk.reverse level := by
  rw [backwardRelaxation_eq_iInf_reverse hgc]
  refine le_antisymm (le_iInf₂ fun walk hwalk => iInf₂_le walk.reverse (by simpa using hwalk))
    (le_iInf₂ fun walk hwalk => ?_)
  have hle := iInf₂_le (f := fun (other : G.Walk vertex finish) (_ : other.length ≤ rounds) =>
    (backward adj).walkMap other.reverse level) walk.reverse (by simpa using hwalk)
  rwa [EdgeGraph.Walk.reverse_reverse] at hle

/-- One round never raises a family. -/
theorem backwardRelax_le (bound : ∀ vertex, Fiber vertex) : backwardRelax adj bound ≤ bound :=
  inf_le_left

/-- The rounds decrease. -/
theorem antitone_backwardRelaxation [DecidableEq V] (finish : V) (level : Fiber finish) :
    Antitone (backwardRelaxation adj finish level) :=
  antitone_nat_of_succ_le fun rounds => by
    rw [backwardRelaxation_succ]
    exact backwardRelax_le _

/-- Every round is at most the level at `finish`. -/
theorem backwardRelaxation_le_level [DecidableEq V] (finish : V) (level : Fiber finish)
    (rounds : ℕ) : backwardRelaxation adj finish level rounds finish ≤ level := by
  have h := antitone_backwardRelaxation (adj := adj) finish level (Nat.zero_le rounds) finish
  simpa [backwardRelaxation] using h

/-- Once two consecutive rounds agree, all later rounds agree with them. -/
theorem backwardRelaxation_eq_of_succ_eq [DecidableEq V] {finish : V} {level : Fiber finish}
    {rounds later : ℕ}
    (hstable : backwardRelaxation adj finish level (rounds + 1) =
      backwardRelaxation adj finish level rounds) (hlater : rounds ≤ later) :
    backwardRelaxation adj finish level later = backwardRelaxation adj finish level rounds := by
  have hfix : backwardRelax adj (backwardRelaxation adj finish level rounds) =
      backwardRelaxation adj finish level rounds :=
    (backwardRelaxation_succ finish level rounds).symm.trans hstable
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hlater
  have hiter : backwardRelaxation adj finish level (rounds + extra) =
      (backwardRelax adj)^[extra] (backwardRelaxation adj finish level rounds) := by
    rw [backwardRelaxation, backwardRelaxation, Nat.add_comm, Function.iterate_add_apply]
  rw [hiter]
  exact Function.iterate_fixed hfix extra

/-- **Stable families are the lax sections.**  A family is fixed by one round of backward
relaxation exactly when it is a lax section of `T`. -/
theorem backwardRelax_eq_self_iff (hgc : ∀ edge, GaloisConnection (T.edgeMap edge) (adj edge))
    {bound : ∀ vertex, Fiber vertex} : backwardRelax adj bound = bound ↔ T.IsLaxSection bound := by
  rw [backwardRelax, inf_eq_left, le_incomingInf_iff]
  exact forall_congr' fun edge => (hgc edge _ _).symm

/-- **Stable rounds bound the least lax majorant.**  If two consecutive rounds agree at a family
above the lower data, that family is a lax section above the lower data. -/
theorem leastLaxMajorant_le_of_backwardRelaxation [DecidableEq V]
    (hgc : ∀ edge, GaloisConnection (T.edgeMap edge) (adj edge)) {lower : ∀ vertex, Fiber vertex}
    {finish : V} {level : Fiber finish} {rounds : ℕ}
    (hstable : backwardRelaxation adj finish level (rounds + 1) =
      backwardRelaxation adj finish level rounds)
    (hlower : lower ≤ backwardRelaxation adj finish level rounds) :
    T.leastLaxMajorant lower ≤ backwardRelaxation adj finish level rounds := by
  exact leastLaxMajorant_le hlower ((backwardRelax_eq_self_iff hgc).1
    ((backwardRelaxation_succ finish level rounds).symm.trans hstable))

/-- **A lax section below the level stays below every round.** -/
theorem le_backwardRelaxation [DecidableEq V]
    (hgc : ∀ edge, GaloisConnection (T.edgeMap edge) (adj edge)) {family : ∀ vertex, Fiber vertex}
    (hfamily : T.IsLaxSection family) {finish : V} {level : Fiber finish}
    (hfinish : family finish ≤ level) (rounds : ℕ) :
    family ≤ backwardRelaxation adj finish level rounds := by
  have hmono : (backward adj).IsMonotone := fun edge => (hgc edge).monotone_u
  have hself : family ≤ (backward adj).incomingInf family := by
    have h := (backwardRelax_eq_self_iff hgc).2 hfamily
    rw [backwardRelax, inf_eq_left] at h
    exact h
  induction rounds with
  | zero => exact le_update_iff.2 ⟨hfinish, fun _ _ => le_top⟩
  | succ rounds ih =>
      rw [backwardRelaxation_succ]
      exact le_inf ih (hself.trans (hmono.monotone_incomingInf ih))

/-- **Long walks are dominated by short ones.**  Let `family` be a lax section with
`family finish ≤ level`, such that every point above its value at a vertex `b` is a pre-fixed
point of the holonomy of every closed walk at `b`.  Then for every walk to `finish` there is a
walk with the same endpoints and fewer than `card V` edges whose upper adjoint at `level` is not
larger. -/
theorem exists_walkMap_backward_le [Fintype V]
    (hgc : ∀ edge, GaloisConnection (T.edgeMap edge) (adj edge)) {family : ∀ vertex, Fiber vertex}
    (hfamily : T.IsLaxSection family) {finish : V} {level : Fiber finish}
    (hfinish : family finish ≤ level)
    (hup : ∀ (base : V) (cycle : G.Walk base base) (point : Fiber base),
      family base ≤ point → T.holonomy cycle point ≤ point)
    {vertex : V} (walk : G.Walk vertex finish) :
    ∃ short : G.Walk vertex finish, short.length < Fintype.card V ∧
      (backward adj).walkMap short.reverse level ≤ (backward adj).walkMap walk.reverse level := by
  have hmono : T.IsMonotone := fun edge => (hgc edge).monotone_l
  suffices key : ∀ (count : ℕ) (vertex : V) (walk : G.Walk vertex finish), walk.length = count →
      ∃ short : G.Walk vertex finish, short.length < Fintype.card V ∧
        (backward adj).walkMap short.reverse level ≤ (backward adj).walkMap walk.reverse level from
    key _ vertex walk rfl
  intro count
  induction count using Nat.strong_induction_on with
  | _ count ih =>
    intro vertex walk hcount
    by_cases hshort : walk.length < Fintype.card V
    · exact ⟨walk, hshort, le_rfl⟩
    have hdup : ¬ walk.visited.Nodup := fun hnodup => by
      have hcard := hnodup.length_le_card
      rw [EdgeGraph.Walk.length_visited] at hcard
      omega
    obtain ⟨base, before, cycle, after, hpos, hedges⟩ :=
      walk.exists_closedSubwalk_of_not_nodup hdup
    have hwalk : walk = (before.append cycle).append after := by
      ext1
      simp [hedges]
    have hlength : (before.append after).length < count := by
      have hcongr := congrArg List.length hedges
      simp only [EdgeGraph.Walk.edges_length, List.length_append] at hcongr
      rw [EdgeGraph.Walk.length_append]
      omega
    obtain ⟨short, hshortlen, hshortle⟩ := ih _ hlength vertex (before.append after) rfl
    refine ⟨short, hshortlen, hshortle.trans ?_⟩
    rw [hwalk, walkMap_backward_reverse_append, walkMap_backward_reverse_append,
      walkMap_backward_reverse_append]
    refine (galoisConnection_walkMap hgc before).monotone_u ?_
    have hbase : family base ≤ (backward adj).walkMap after.reverse level :=
      (galoisConnection_walkMap hgc after _ _).1 ((hfamily.walkMap_le hmono after).trans hfinish)
    exact (galoisConnection_walkMap hgc cycle _ _).1 (hup base cycle _ hbase)

/-- **Stabilization.**  Under the hypotheses of `Maths.Transport.exists_walkMap_backward_le`,
backward relaxation is stable after `card V - 1` rounds. -/
theorem backwardRelaxation_eq_of_le [Fintype V] [DecidableEq V]
    (hgc : ∀ edge, GaloisConnection (T.edgeMap edge) (adj edge)) {family : ∀ vertex, Fiber vertex}
    (hfamily : T.IsLaxSection family) {finish : V} {level : Fiber finish}
    (hfinish : family finish ≤ level)
    (hup : ∀ (base : V) (cycle : G.Walk base base) (point : Fiber base),
      family base ≤ point → T.holonomy cycle point ≤ point)
    {rounds : ℕ} (hrounds : Fintype.card V - 1 ≤ rounds) :
    backwardRelaxation adj finish level rounds =
      backwardRelaxation adj finish level (Fintype.card V - 1) := by
  refine le_antisymm (antitone_backwardRelaxation finish level hrounds) fun vertex => ?_
  rw [backwardRelaxation_eq_iInf hgc, backwardRelaxation_eq_iInf hgc]
  refine le_iInf₂ fun walk _ => ?_
  obtain ⟨short, hshortlen, hshortle⟩ :=
    exists_walkMap_backward_le hgc hfamily hfinish hup walk
  exact (iInf₂_le short (by omega)).trans hshortle

/-- **The decision theorem.**  Suppose every edge map has an upper adjoint, and every point above
the least lax majorant `x*` at a vertex `b` is a pre-fixed point of the holonomy of every closed
walk at `b`.  Then `x* finish ≤ level` exactly when backward relaxation from `level` at `finish`
becomes stable within `card V` rounds at a family above the lower data. -/
theorem leastLaxMajorant_le_iff_backwardRelaxation [Fintype V] [DecidableEq V]
    (hgc : ∀ edge, GaloisConnection (T.edgeMap edge) (adj edge)) (lower : ∀ vertex, Fiber vertex)
    {finish : V} {level : Fiber finish}
    (hup : ∀ (base : V) (cycle : G.Walk base base) (point : Fiber base),
      T.leastLaxMajorant lower base ≤ point → T.holonomy cycle point ≤ point) :
    T.leastLaxMajorant lower finish ≤ level ↔
      ∃ rounds < Fintype.card V,
        backwardRelaxation adj finish level (rounds + 1) =
          backwardRelaxation adj finish level rounds ∧
        lower ≤ backwardRelaxation adj finish level rounds := by
  have hmono : T.IsMonotone := fun edge => (hgc edge).monotone_l
  have hlax := isLaxSection_leastLaxMajorant hmono lower
  have hcard : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨finish⟩
  refine ⟨fun hle => ⟨Fintype.card V - 1, by omega, ?_, ?_⟩, ?_⟩
  · exact backwardRelaxation_eq_of_le hgc hlax hle hup (by omega)
  · exact (le_leastLaxMajorant lower).trans (le_backwardRelaxation hgc hlax hle _)
  · rintro ⟨rounds, -, hstable, hlower⟩
    exact (leastLaxMajorant_le_of_backwardRelaxation hgc hstable hlower finish).trans
      (backwardRelaxation_le_level finish level rounds)

end Relaxation

/-! ### Adjoining a bottom element -/

section WithBot

variable (T : Transport G Fiber)

/-- The transport with a bottom element `⊥` adjoined to every fiber, fixed by every edge map. -/
def withBot : Transport G fun vertex => WithBot (Fiber vertex) where
  edgeMap edge := WithBot.map (T.edgeMap edge)

variable {T}

@[simp] theorem withBot_edgeMap (edge : E) :
    T.withBot.edgeMap edge = WithBot.map (T.edgeMap edge) :=
  rfl

/-- Walk maps of the transport with an adjoined bottom element extend the walk maps. -/
@[simp] theorem walkMap_withBot_coe (walk : G.Walk start finish) (point : Fiber start) :
    T.withBot.walkMap walk (point : WithBot (Fiber start)) = (T.walkMap walk point : _) := by
  induction walk with
  | nil => rfl
  | concat edge walk ih => rw [walkMap_concat, walkMap_concat, ih]; rfl

section Preorder

variable [∀ vertex, Preorder (Fiber vertex)]

/-- Lax sections with values in the original fibers are the lax sections of `T`. -/
theorem isLaxSection_withBot_coe_iff {family : ∀ vertex, Fiber vertex} :
    T.withBot.IsLaxSection (fun vertex => (family vertex : WithBot (Fiber vertex))) ↔
      T.IsLaxSection family :=
  forall_congr' fun _ => WithBot.coe_le_coe

/-- Adjoining a bottom element keeps edge maps monotone. -/
theorem IsMonotone.withBot (hmono : T.IsMonotone) : T.withBot.IsMonotone :=
  fun edge => (hmono edge).withBot_map

/-- Adjoining a bottom element keeps edge maps monotone, and conversely. -/
theorem isMonotone_withBot_iff : T.withBot.IsMonotone ↔ T.IsMonotone :=
  forall_congr' fun _ => WithBot.monotone_map_iff

end Preorder

variable [∀ vertex, CompleteLattice (Fiber vertex)]

/-- **Least lax majorants with an adjoined bottom element.**  Above lower data in the original
fibers, the least lax majorant does not see the adjoined bottom element. -/
theorem leastLaxMajorant_withBot (hmono : T.IsMonotone)
    (lower : ∀ vertex, Fiber vertex) :
    T.withBot.leastLaxMajorant (fun vertex => (lower vertex : WithBot (Fiber vertex))) =
      fun vertex => (T.leastLaxMajorant lower vertex : WithBot (Fiber vertex)) := by
  refine le_antisymm (leastLaxMajorant_le (fun vertex => WithBot.coe_le_coe.2
    (le_leastLaxMajorant lower vertex))
    (isLaxSection_withBot_coe_iff.2 (isLaxSection_leastLaxMajorant hmono lower))) ?_
  set y := T.withBot.leastLaxMajorant (fun vertex => (lower vertex : WithBot (Fiber vertex)))
  have hylower : (fun vertex => (lower vertex : WithBot (Fiber vertex))) ≤ y :=
    le_leastLaxMajorant (T := T.withBot) _
  have hne : ∀ vertex, y vertex ≠ ⊥ := fun vertex =>
    ne_bot_of_le_ne_bot (WithBot.coe_ne_bot (a := lower vertex)) (hylower vertex)
  have hy : y = fun vertex => ((y vertex).unbot (hne vertex) : WithBot (Fiber vertex)) :=
    funext fun vertex => (WithBot.coe_unbot _ _).symm
  have hlax : T.IsLaxSection fun vertex => (y vertex).unbot (hne vertex) := by
    rw [← isLaxSection_withBot_coe_iff, ← hy]
    exact isLaxSection_leastLaxMajorant hmono.withBot _
  have hlower : lower ≤ fun vertex => (y vertex).unbot (hne vertex) := fun vertex => by
    rw [← WithBot.coe_le_coe, WithBot.coe_unbot]
    exact hylower vertex
  intro vertex
  rw [hy]
  exact WithBot.coe_le_coe.2 (leastLaxMajorant_le hlower hlax vertex)

/-- **The decision theorem with an adjoined bottom element.**  Let `adj` be upper adjoints of the
edge maps of `T.withBot`, and suppose every point above the least lax majorant `x*` at a vertex
`b` is a pre-fixed point of the holonomy of every closed walk at `b`.  Then `x* finish ≤ level`
exactly when backward relaxation from `level` at `finish` becomes stable within `card V` rounds
at a family above the lower data, in particular nowhere `⊥`. -/
theorem leastLaxMajorant_le_iff_backwardRelaxation_withBot [Fintype V] [DecidableEq V]
    {adj : ∀ edge : E, WithBot (Fiber (G.target edge)) → WithBot (Fiber (G.source edge))}
    (hgc : ∀ edge, GaloisConnection (T.withBot.edgeMap edge) (adj edge))
    (lower : ∀ vertex, Fiber vertex) {finish : V} {level : Fiber finish}
    (hup : ∀ (base : V) (cycle : G.Walk base base) (point : Fiber base),
      T.leastLaxMajorant lower base ≤ point → T.holonomy cycle point ≤ point) :
    T.leastLaxMajorant lower finish ≤ level ↔
      ∃ rounds < Fintype.card V,
        backwardRelaxation (Fiber := fun vertex => WithBot (Fiber vertex)) adj finish level
            (rounds + 1) =
          backwardRelaxation (Fiber := fun vertex => WithBot (Fiber vertex)) adj finish level
            rounds ∧
        (fun vertex => (lower vertex : WithBot (Fiber vertex))) ≤
          backwardRelaxation (Fiber := fun vertex => WithBot (Fiber vertex)) adj finish level
            rounds := by
  have hmono : T.IsMonotone := isMonotone_withBot_iff.1 fun edge => (hgc edge).monotone_l
  have hlmm := leastLaxMajorant_withBot hmono lower
  rw [← WithBot.coe_le_coe, ← congrFun hlmm finish]
  refine leastLaxMajorant_le_iff_backwardRelaxation hgc _ fun base cycle point hpoint => ?_
  rw [hlmm] at hpoint
  obtain ⟨point', rfl, hle⟩ := WithBot.coe_le_iff.1 hpoint
  rw [holonomy, walkMap_withBot_coe]
  exact WithBot.coe_le_coe.2 (hup base cycle point' hle)

end WithBot

/-! ### Positivity reduction -/

section Positivity

variable [∀ vertex, CompleteLattice (Fiber vertex)] (T : Transport G Fiber)

/-- A set of vertices containing the vertices with lower data above `⊥` and the targets of the
edges whose maps are above `⊥` at `⊥`, and containing the target of every edge leaving it whose
map is above `⊥` at every point above `⊥`. -/
def IsPositivityClosed (lower : ∀ vertex, Fiber vertex) (S : Set V) : Prop :=
  (∀ vertex, ⊥ < lower vertex → vertex ∈ S) ∧
    (∀ edge, ⊥ < T.edgeMap edge ⊥ → G.target edge ∈ S) ∧
    ∀ edge, G.source edge ∈ S → (∀ point, ⊥ < point → ⊥ < T.edgeMap edge point) →
      G.target edge ∈ S

variable {T}

/-- The extension by `⊥` of a lax section on a positivity-closed set is a lax section above the
lower data, when every edge map is above `⊥` at every point above `⊥` or vanishes there. -/
private theorem isLaxSection_extend
    (hunif : ∀ edge, (∀ point, ⊥ < point → ⊥ < T.edgeMap edge point) ∨
      ∀ point, ⊥ < point → T.edgeMap edge point = ⊥)
    {lower : ∀ vertex, Fiber vertex} {S : Set V} (hS : T.IsPositivityClosed lower S)
    [DecidablePred (· ∈ S)] {family : ∀ vertex, Fiber vertex}
    (hfamily : ∀ edge, G.source edge ∈ S → G.target edge ∈ S →
      T.edgeMap edge (family (G.source edge)) ≤ family (G.target edge))
    (hentry : ∀ edge, G.source edge ∉ S → G.target edge ∈ S →
      T.edgeMap edge ⊥ ≤ family (G.target edge))
    (hlower : ∀ vertex ∈ S, lower vertex ≤ family vertex) :
    lower ≤ (fun vertex => if vertex ∈ S then family vertex else ⊥) ∧
      T.IsLaxSection fun vertex => if vertex ∈ S then family vertex else ⊥ := by
  obtain ⟨hpos, hzero, hclosed⟩ := hS
  have hbot : ∀ edge, G.target edge ∉ S → T.edgeMap edge ⊥ = ⊥ := fun edge ht =>
    not_bot_lt_iff.1 fun hlt => ht (hzero edge hlt)
  refine ⟨fun vertex => ?_, fun edge => ?_⟩
  · by_cases hv : vertex ∈ S
    · simp only [hv, ↓reduceIte]
      exact hlower vertex hv
    · simp only [hv, ↓reduceIte]
      exact (not_bot_lt_iff.1 fun hlt => hv (hpos vertex hlt)).le
  · by_cases ht : G.target edge ∈ S
    · simp only [ht, ↓reduceIte]
      by_cases hs : G.source edge ∈ S
      · simp only [hs, ↓reduceIte]
        exact hfamily edge hs ht
      · simp only [hs, ↓reduceIte]
        exact hentry edge hs ht
    · simp only [ht, ↓reduceIte]
      by_cases hs : G.source edge ∈ S
      · simp only [hs, ↓reduceIte]
        rcases eq_or_ne (family (G.source edge)) ⊥ with hb | hb
        · rw [hb, hbot edge ht]
        · rcases hunif edge with hposEdge | hzeroEdge
          · exact absurd (hclosed edge hs hposEdge) ht
          · rw [hzeroEdge _ (bot_lt_iff_ne_bot.2 hb)]
      · simp only [hs, ↓reduceIte]
        rw [hbot edge ht]

/-- **Positivity reduction.**  When every edge map is above `⊥` at every point above `⊥` or
vanishes there, the vertices where the least lax majorant is above `⊥` form the least
positivity-closed set.  On `[0, ∞]` this reads: `x* v > 0` exactly on the graph closure of the
vertices with positive lower data or entered by an edge with `T.edgeMap e 0 > 0`, under the
edges whose maps are positive on `(0, ∞]`. -/
theorem isLeast_setOf_bot_lt_leastLaxMajorant (hmono : T.IsMonotone)
    (hunif : ∀ edge, (∀ point, ⊥ < point → ⊥ < T.edgeMap edge point) ∨
      ∀ point, ⊥ < point → T.edgeMap edge point = ⊥)
    (lower : ∀ vertex, Fiber vertex) :
    IsLeast {S | T.IsPositivityClosed lower S} {vertex | ⊥ < T.leastLaxMajorant lower vertex} := by
  have hlax := isLaxSection_leastLaxMajorant hmono lower
  refine ⟨⟨fun vertex hlt => hlt.trans_le (le_leastLaxMajorant lower vertex),
    fun edge hlt => hlt.trans_le ((hmono edge bot_le).trans (hlax edge)),
    fun edge hs hposEdge => (hposEdge _ hs).trans_le (hlax edge)⟩, fun S hS => ?_⟩
  classical
  obtain ⟨hext, hextlax⟩ := isLaxSection_extend hunif hS
    (family := T.leastLaxMajorant lower) (fun edge _ _ => hlax edge)
    (fun edge _ _ => (hmono edge bot_le).trans (hlax edge))
    (fun vertex _ => le_leastLaxMajorant lower vertex)
  intro vertex hvertex
  by_contra hv
  have hle := leastLaxMajorant_le hext hextlax vertex
  simp only [hv, ↓reduceIte, le_bot_iff] at hle
  exact (bot_lt_iff_ne_bot.1 hvertex) hle

/-- The transport induced on a set of vertices: the restriction of `T` to the edges with both
endpoints in the set. -/
def induce (T : Transport G Fiber) (S : Set V) :
    Transport (G.induce S) fun vertex : S => Fiber vertex where
  edgeMap edge := T.edgeMap edge.1

variable (T) in
/-- The lower data of the induced transport on a set of vertices: the lower data joined with the
values at `⊥` of the edges entering the set from outside. -/
def inducedLower (lower : ∀ vertex, Fiber vertex) (S : Set V) (vertex : S) : Fiber vertex :=
  lower vertex ⊔ ⨆ (edge : IncomingAt (G := G) vertex.1) (_ : G.source edge.1 ∉ S),
    fiberCast Fiber edge.2 (T.edgeMap edge.1 ⊥)

/-- **The least lax majorant on a positivity-closed set.**  When every edge map is above `⊥` at
every point above `⊥` or vanishes there, the least lax majorant restricted to a
positivity-closed set is the least lax majorant of the induced transport, with lower data
receiving `T.edgeMap e ⊥` from every edge entering the set. -/
theorem leastLaxMajorant_induce (hmono : T.IsMonotone)
    (hunif : ∀ edge, (∀ point, ⊥ < point → ⊥ < T.edgeMap edge point) ∨
      ∀ point, ⊥ < point → T.edgeMap edge point = ⊥)
    {lower : ∀ vertex, Fiber vertex} {S : Set V} (hS : T.IsPositivityClosed lower S)
    (vertex : S) :
    (T.induce S).leastLaxMajorant (T.inducedLower lower S) vertex =
      T.leastLaxMajorant lower vertex := by
  have hlax := isLaxSection_leastLaxMajorant hmono lower
  have hmono' : (T.induce S).IsMonotone := fun edge => hmono edge.1
  set y := (T.induce S).leastLaxMajorant (T.inducedLower lower S)
  have hylax := isLaxSection_leastLaxMajorant hmono' (T.inducedLower lower S)
  have hylower := le_leastLaxMajorant (T := T.induce S) (T.inducedLower lower S)
  have hentry : ∀ (edge : E) (target : V) (htarget : G.target edge = target),
      fiberCast Fiber htarget (T.edgeMap edge ⊥) ≤ T.leastLaxMajorant lower target := by
    rintro edge _ rfl
    exact (hmono edge bot_le).trans (hlax edge)
  refine le_antisymm ?_ ?_
  · exact leastLaxMajorant_le (family := fun vertex : S => T.leastLaxMajorant lower vertex)
      (fun vertex => sup_le (le_leastLaxMajorant lower vertex)
        (iSup₂_le fun (edge : IncomingAt (G := G) vertex.1) _ => hentry edge.1 _ edge.2))
      (fun (edge : {edge : E // G.source edge ∈ S ∧ G.target edge ∈ S}) => hlax edge.1) vertex
  · classical
    obtain ⟨hext, hextlax⟩ := isLaxSection_extend hunif hS
      (family := fun vertex => if h : vertex ∈ S then y ⟨vertex, h⟩ else ⊥)
      (fun edge hs ht => by
        simp only [hs, ht, ↓reduceDIte]
        exact hylax ⟨edge, hs, ht⟩)
      (fun edge hs ht => by
        simp only [ht, ↓reduceDIte]
        refine le_trans ?_ (hylower ⟨G.target edge, ht⟩)
        exact le_sup_of_le_right (le_iSup₂_of_le (⟨edge, rfl⟩ : IncomingAt (G := G) _) hs le_rfl))
      (fun vertex hv => by
        simp only [hv, ↓reduceDIte]
        exact le_sup_left.trans (hylower ⟨vertex, hv⟩))
    have hle := leastLaxMajorant_le hext hextlax vertex
    have hval : (if vertex.1 ∈ S then (if h : vertex.1 ∈ S then y ⟨vertex.1, h⟩ else ⊥)
        else ⊥) = y vertex := by
      simp [vertex.2]
    exact hle.trans hval.le

end Positivity

end Transport
end Maths

end
