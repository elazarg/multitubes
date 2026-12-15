/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.ConcaveDynamics
public import Maths.Networks.ConcaveGenerators
import Maths.Multitubes.MaxAffine.ContractiveGauge
import Maths.Recursion.UnitIntervalChart
import Mathlib.Data.Fintype.Order

/-!
# Top values of max-coupled Möbius networks

Let the edge maps of a transport `T` be monotone maps of `[0, ∞]` given on finite values by
nonnegative Möbius matrices `M e = !![a, b; c, d]`, and suppose an edge map sends `∞` to `∞` only
when `c = 0 < a`, as the extension to `[0, ∞]` of the linear-fractional maps does
(`Maths.Transport.ennrealExtension_ofMobius_edgeMap_top_eq_top_iff`).  This file studies the
vertices where a family `y`, typically a Bellman fixed point, takes the top value `∞`.

A *top edge* of `y` is an edge with `c = 0 < a` between two vertices where `y` is `∞`
(`Maths.Transport.IsTopEdge`); its map is affine with positive slope `a / d` on finite values,
and it carries `∞` to `∞`, so it is tight at `y`.  A closed walk of top edges has an affine
holonomy whose slope is `P 0 0 / P 1 1` for its walk label `P`
(`Maths.Transport.walkProd_div_eq_div`).  A vertex where `y` is `∞` is

* *supported* (`Maths.Transport.IsSupportedTop`) when it is reached along top edges from a vertex
  where the lower data is `∞`, or from the base of a nonempty closed walk of top edges whose
  holonomy has slope above `1`;
* *weakly supported* (`Maths.Transport.IsWeaklySupportedTop`) when it is not supported but is
  reached along top edges from a closed walk of top edges of slope exactly `1`;
* *unsupported* (`Maths.Transport.IsUnsupportedTop`) otherwise: every vertex reaching it along
  top edges has finite lower data, and every closed walk of top edges there has slope below `1`
  (`Maths.Transport.isUnsupportedTop_iff`).

At a Bellman fixed point every top value is reached along top edges from lower data `∞` or from
a nonempty closed walk of top edges (`Maths.Transport.exists_topReaches_of_bellman_eq`), since a
top value not given by the lower data is carried by a tight edge, which must fix `∞`.  So an
unsupported top value is fed only by closed walks of slope below `1`
(`Maths.Transport.IsUnsupportedTop.exists_cycle`).

On the vertices reaching an unsupported vertex along top edges the affine maps of the top edges
contract in a weighted norm: positive weights `w` with `(a / d) w_s ≤ ρ w_t`, `ρ < 1`, exist
because every closed walk there has slope product below `1`
(`Maths.MaxAffineTransport.exists_contractiveGauge_iff_cycleProduct_lt_one`).  Every other input
into these vertices is bounded: lower data below `∞`, edges from finite values, and edges whose
map does not fix `∞`.  Two consequences follow.

* **Minimal families have no unsupported top value.**  Replacing the value `∞` on those vertices
  by a large multiple `λ w` gives a Bellman pre-fixed point below the family and positive
  wherever it is.  So the least fixed point, and an activation generator, have every top value
  supported or weakly supported (`Maths.Transport.isSupportedTop_or_isWeaklySupportedTop_of_le`,
  `Maths.Transport.isSupportedTop_or_isWeaklySupportedTop_leastLaxMajorant`,
  `Maths.Transport.isSupportedTop_or_isWeaklySupportedTop_activationGenerator`).
* **Instability.**  A family with an unsupported top value is not Lyapunov stable for the Bellman
  operator (`Maths.Transport.not_isLyapunovStable_bellman_of_isUnsupportedTop`): from any start
  finite on those vertices and near the family elsewhere, the orbit is pulled below a level fixed
  in advance at the unsupported vertex, or leaves a neighbourhood of the finite values.

## Main definitions

* `Maths.Transport.IsTopEdge`: an edge with `c = 0 < a` between two top values of a family.
* `Maths.Transport.TopReaches`: reachability along top edges.
* `Maths.Transport.IsSupportedTop`, `Maths.Transport.IsWeaklySupportedTop`,
  `Maths.Transport.IsUnsupportedTop`: the three kinds of top values.

## Main results

* `Maths.Transport.walkLabel_zero_zero_eq_walkProd`,
  `Maths.Transport.walkLabel_one_one_eq_walkProd`, `Maths.Transport.walkProd_div_eq_div`: walk
  labels of walks of edge matrices with `c = 0`.
* `Maths.Transport.isUnsupportedTop_iff`: unsupported top values in terms of the vertices
  reaching them.
* `Maths.Transport.exists_topReaches_of_bellman_eq` and
  `Maths.Transport.IsUnsupportedTop.exists_cycle`: every top value of a fixed point has a source,
  so the three kinds are exhaustive.
* `Maths.Transport.not_isUnsupportedTop_of_le`: a Bellman pre-fixed point lying below every
  pre-fixed point below it and positive wherever it is has no unsupported top value.
* `Maths.Transport.isSupportedTop_or_isWeaklySupportedTop_of_le`,
  `Maths.Transport.isSupportedTop_or_isWeaklySupportedTop_leastLaxMajorant`,
  `Maths.Transport.isSupportedTop_or_isWeaklySupportedTop_activationGenerator`: **support of top
  values** of the least fixed point and of activation generators.
* `Maths.Transport.not_isLyapunovStable_bellman_of_isUnsupportedTop`: **instability from an
  unsupported top value**.

## Implementation notes

Stability is meant in the product topology of `[0, ∞]` over the vertices.  A network of
increasing Möbius self-maps of the unit interval is carried to this setting by the chart
`p ↦ p / (1 - p)` (`Maths.ConcaveCrossing.adjugate_intervalChart_zero_one_mul_mul`), a
homeomorphism from `[0, 1]` onto `[0, ∞]` sending `1` to `∞`, so the statements hold in the
unit interval with `1` as top value.  The instability proof uses only upper bounds: the top
values on the vertices reaching an unsupported vertex are not sustained, because the affine maps
of the top edges there contract.  It needs no fixed-point hypothesis on the family.

## Tags

top value, certainty, supported, Bellman operator, fixed point, Möbius transformation,
linear-fractional map, Lyapunov stability, contractive gauge, Bayes update
-/

@[expose] public section

noncomputable section

namespace Maths

universe uV uE

variable {V : Type uV} {E : Type uE}

namespace Transport

open Set Filter Topology ConcaveCrossing
open scoped ENNReal

/-! ### Walk labels of affine edge matrices -/

section Labels

variable {G : EdgeGraph V E} {M : E → Matrix (Fin 2) (Fin 2) ℝ}

/-- For a walk all of whose edge matrices have lower left entry `0`, the upper left entry of the
walk label is the product of the upper left entries of the edge matrices. -/
theorem walkLabel_zero_zero_eq_walkProd {start finish : V} (walk : G.Walk start finish)
    (hedges : ∀ edge ∈ walk.edges, M edge 1 0 = 0) :
    walkLabel M walk 0 0 = walkProd (fun edge => M edge 0 0) walk := by
  induction walk with
  | nil => simp
  | concat edge walk ih =>
      have h10 := walkLabel_one_zero_eq_zero walk fun e he => hedges e (by simp [he])
      rw [walkLabel_concat, walkProd_concat, Matrix.mul_apply, Fin.sum_univ_two, h10, mul_zero,
        add_zero, ih fun e he => hedges e (by simp [he]), mul_comm]

/-- For a walk all of whose edge matrices have lower left entry `0`, the lower right entry of the
walk label is the product of the lower right entries of the edge matrices. -/
theorem walkLabel_one_one_eq_walkProd {start finish : V} (walk : G.Walk start finish)
    (hedges : ∀ edge ∈ walk.edges, M edge 1 0 = 0) :
    walkLabel M walk 1 1 = walkProd (fun edge => M edge 1 1) walk := by
  induction walk with
  | nil => simp
  | concat edge walk ih =>
      rw [walkLabel_concat, walkProd_concat, Matrix.mul_apply, Fin.sum_univ_two,
        hedges edge (by simp), zero_mul, zero_add, ih fun e he => hedges e (by simp [he]),
        mul_comm]

/-- A product of quotients along a walk is the quotient of the products. -/
private theorem walkProd_div {start finish : V} (num den : E → ℝ) (walk : G.Walk start finish) :
    walkProd (fun edge => num edge / den edge) walk = walkProd num walk / walkProd den walk := by
  induction walk with
  | nil => simp
  | concat edge walk ih => rw [walkProd_concat, walkProd_concat, walkProd_concat, ih,
      div_mul_div_comm]

/-- **Slopes of affine holonomies.**  For a walk all of whose edge matrices have lower left entry
`0`, so that every edge map is affine with slope `a / d` on finite values, the product of the
slopes is `P 0 0 / P 1 1` for the walk label `P`. -/
theorem walkProd_div_eq_div {start finish : V} (walk : G.Walk start finish)
    (hedges : ∀ edge ∈ walk.edges, M edge 1 0 = 0) :
    walkProd (fun edge => M edge 0 0 / M edge 1 1) walk =
      walkLabel M walk 0 0 / walkLabel M walk 1 1 := by
  rw [walkLabel_zero_zero_eq_walkProd walk hedges, walkLabel_one_one_eq_walkProd walk hedges,
    walkProd_div]

end Labels

/-! ### Top edges and the kinds of top values -/

section Definitions

variable (G : EdgeGraph V E) (M : E → Matrix (Fin 2) (Fin 2) ℝ)

/-- A **top edge** of a family `y`: an edge whose matrix has `c = 0 < a`, so that its map is
affine with positive slope on finite values and fixes `∞`, between two vertices where `y` takes
the value `∞`. -/
def IsTopEdge (y : V → ℝ≥0∞) (edge : E) : Prop :=
  M edge 1 0 = 0 ∧ 0 < M edge 0 0 ∧ y (G.source edge) = ⊤ ∧ y (G.target edge) = ⊤

/-- `start` reaches `finish` along a walk of top edges of `y`. -/
def TopReaches (y : V → ℝ≥0∞) (start finish : V) : Prop :=
  ∃ walk : G.Walk start finish, ∀ edge ∈ walk.edges, IsTopEdge G M y edge

/-- A **supported** top value of `y`: a vertex where `y` is `∞` that is reached along top edges
from a vertex where the lower data is `∞`, or from the base of a nonempty closed walk of top
edges whose walk label `P` has `P 1 1 < P 0 0`, that is whose affine holonomy has slope
`P 0 0 / P 1 1` above `1`. -/
def IsSupportedTop (lower y : V → ℝ≥0∞) (vertex : V) : Prop :=
  y vertex = ⊤ ∧ ∃ start, TopReaches G M y start vertex ∧
    (lower start = ⊤ ∨ ∃ cycle : G.Walk start start, 0 < cycle.length ∧
      (∀ edge ∈ cycle.edges, IsTopEdge G M y edge) ∧ walkLabel M cycle 1 1 < walkLabel M cycle 0 0)

/-- A **weakly supported** top value of `y`: a vertex where `y` is `∞`, not supported, that is
reached along top edges from the base of a nonempty closed walk of top edges whose walk label `P`
has `P 0 0 = P 1 1`, so that its affine holonomy has slope exactly `1`. -/
def IsWeaklySupportedTop (lower y : V → ℝ≥0∞) (vertex : V) : Prop :=
  y vertex = ⊤ ∧ ¬IsSupportedTop G M lower y vertex ∧ ∃ start, TopReaches G M y start vertex ∧
    ∃ cycle : G.Walk start start, 0 < cycle.length ∧
      (∀ edge ∈ cycle.edges, IsTopEdge G M y edge) ∧ walkLabel M cycle 0 0 = walkLabel M cycle 1 1

/-- An **unsupported** top value of `y`: a vertex where `y` is `∞` that is neither supported nor
weakly supported. -/
def IsUnsupportedTop (lower y : V → ℝ≥0∞) (vertex : V) : Prop :=
  y vertex = ⊤ ∧ ¬IsSupportedTop G M lower y vertex ∧ ¬IsWeaklySupportedTop G M lower y vertex

end Definitions

section Reach

variable {G : EdgeGraph V E} {M : E → Matrix (Fin 2) (Fin 2) ℝ} {y : V → ℝ≥0∞}

/-- Every vertex reaches itself along top edges. -/
theorem TopReaches.refl (vertex : V) : TopReaches G M y vertex vertex :=
  ⟨.nil, by simp⟩

/-- Reachability along top edges is transitive. -/
theorem TopReaches.trans {start middle finish : V} (h₁ : TopReaches G M y start middle)
    (h₂ : TopReaches G M y middle finish) : TopReaches G M y start finish := by
  obtain ⟨walk₁, hwalk₁⟩ := h₁
  obtain ⟨walk₂, hwalk₂⟩ := h₂
  refine ⟨walk₁.append walk₂, fun edge hedge => ?_⟩
  rw [EdgeGraph.Walk.edges_append, List.mem_append] at hedge
  exact hedge.elim (hwalk₁ edge) (hwalk₂ edge)

/-- A top edge joins its source to its target. -/
theorem IsTopEdge.topReaches {edge : E} (hedge : IsTopEdge G M y edge) :
    TopReaches G M y (G.source edge) (G.target edge) :=
  ⟨EdgeGraph.Walk.singleton edge, by simpa using hedge⟩

/-- A vertex reaching a top value along top edges is a top value. -/
theorem TopReaches.source_eq_top {start finish : V} (h : TopReaches G M y start finish)
    (hfinish : y finish = ⊤) : y start = ⊤ :=
  let ⟨walk, hwalk⟩ := h
  (walk.forall_mem_edges_of_finish (P := fun vertex => y vertex = ⊤)
    (fun edge hedge _ => (hwalk edge hedge).2.2.1) hfinish).1

/-- **Unsupported top values.**  A vertex is an unsupported top value of `y` exactly when `y` is
`∞` there, and every vertex reaching it along top edges has lower data below `∞` and is the base
only of nonempty closed walks of top edges whose walk label `P` has `P 0 0 < P 1 1`, that is
whose affine holonomy has slope below `1`. -/
theorem isUnsupportedTop_iff {lower : V → ℝ≥0∞} {vertex : V} :
    IsUnsupportedTop G M lower y vertex ↔ y vertex = ⊤ ∧ ∀ start, TopReaches G M y start vertex →
      lower start ≠ ⊤ ∧ ∀ cycle : G.Walk start start, 0 < cycle.length →
        (∀ edge ∈ cycle.edges, IsTopEdge G M y edge) →
          walkLabel M cycle 0 0 < walkLabel M cycle 1 1 := by
  constructor
  · rintro ⟨htop, hsupp, hweak⟩
    refine ⟨htop, fun start hstart => ⟨fun hlower => hsupp ⟨htop, start, hstart, Or.inl hlower⟩,
      fun cycle hlen hcycle => ?_⟩⟩
    rcases lt_trichotomy (walkLabel M cycle 0 0) (walkLabel M cycle 1 1) with hlt | heq | hgt
    · exact hlt
    · exact absurd ⟨htop, hsupp, start, hstart, cycle, hlen, hcycle, heq⟩ hweak
    · exact absurd ⟨htop, start, hstart, Or.inr ⟨cycle, hlen, hcycle, hgt⟩⟩ hsupp
  · rintro ⟨htop, hall⟩
    refine ⟨htop, ?_, ?_⟩
    · rintro ⟨-, start, hstart, hlower | ⟨cycle, hlen, hcycle, hgt⟩⟩
      · exact (hall start hstart).1 hlower
      · exact (hall start hstart).2 cycle hlen hcycle |>.not_gt hgt
    · rintro ⟨-, -, start, hstart, cycle, hlen, hcycle, heq⟩
      exact ((hall start hstart).2 cycle hlen hcycle).ne heq

/-- A vertex reaching an unsupported top value along top edges is an unsupported top value. -/
theorem IsUnsupportedTop.of_topReaches {lower : V → ℝ≥0∞} {start vertex : V}
    (hvertex : IsUnsupportedTop G M lower y vertex) (hstart : TopReaches G M y start vertex) :
    IsUnsupportedTop G M lower y start := by
  obtain ⟨htop, hall⟩ := isUnsupportedTop_iff.1 hvertex
  exact isUnsupportedTop_iff.2 ⟨hstart.source_eq_top htop, fun u hu => hall u (hu.trans hstart)⟩

/-- The vertices reaching an unsupported top value along top edges: top values with finite lower
data, closed under top edges backwards, on which every nonempty closed walk of top edges has slope
below `1`. -/
private theorem IsUnsupportedTop.facts {lower : V → ℝ≥0∞} {vertex : V}
    (hvertex : IsUnsupportedTop G M lower y vertex) :
    (∀ u, TopReaches G M y u vertex → y u = ⊤ ∧ lower u ≠ ⊤) ∧
      (∀ edge, IsTopEdge G M y edge → TopReaches G M y (G.target edge) vertex →
        TopReaches G M y (G.source edge) vertex) ∧
      ∀ (start : V) (cycle : G.Walk start start), 0 < cycle.length →
        (∀ edge ∈ cycle.edges, IsTopEdge G M y edge ∧ TopReaches G M y (G.target edge) vertex) →
          walkLabel M cycle 0 0 < walkLabel M cycle 1 1 := by
  obtain ⟨htop, hall⟩ := isUnsupportedTop_iff.1 hvertex
  refine ⟨fun u hu => ⟨hu.source_eq_top htop, (hall u hu).1⟩,
    fun edge hedge htarget => hedge.topReaches.trans htarget, fun start cycle hlen hcycle => ?_⟩
  obtain ⟨last, before, hlast, hedges⟩ := cycle.exists_last_edge hlen
  have hreach : TopReaches G M y start vertex :=
    hlast ▸ (hcycle last (by rw [hedges]; simp)).2
  exact (hall start hreach).2 cycle hlen fun edge hedge => (hcycle edge hedge).1

end Reach

/-! ### Sources of top values -/

section Sources

variable {G : EdgeGraph V E} {M : E → Matrix (Fin 2) (Fin 2) ℝ}
  {T : Transport G fun _ : V => ℝ≥0∞}

/-- An edge into a top value of `y` from a top value, which is not a top edge, has an edge map
not fixing `∞`. -/
theorem edgeMap_top_ne_top_of_not_isTopEdge
    (htop : ∀ edge, T.edgeMap edge ⊤ = ⊤ → M edge 1 0 = 0 ∧ 0 < M edge 0 0)
    {y : V → ℝ≥0∞} {edge : E} (hsource : y (G.source edge) = ⊤)
    (htarget : y (G.target edge) = ⊤) (hedge : ¬IsTopEdge G M y edge) :
    T.edgeMap edge ⊤ ≠ ⊤ := fun h =>
  hedge ⟨(htop edge h).1, (htop edge h).2, hsource, htarget⟩

/-- **Every top value has a source.**  Let `T` be concave on finite values, with finitely many
edges, and let an edge map send `∞` to `∞` only when its matrix has `c = 0 < a`.  At a Bellman
fixed point `y`, every vertex where `y` is `∞` is reached along top edges from a vertex where
the lower data is `∞` or from the base of a nonempty closed walk of top edges.  So every top value
is supported, weakly supported, or unsupported and fed by closed walks of slope below `1`. -/
theorem exists_topReaches_of_bellman_eq [Finite E] {R : Transport G fun _ : V => ℝ}
    (hT : IsConcaveOnFinite T R)
    (htop : ∀ edge, T.edgeMap edge ⊤ = ⊤ → M edge 1 0 = 0 ∧ 0 < M edge 0 0)
    {lower y : V → ℝ≥0∞} (hy : T.bellman lower y = y) {vertex : V} (hvertex : y vertex = ⊤) :
    ∃ start, TopReaches G M y start vertex ∧ (lower start = ⊤ ∨
      ∃ cycle : G.Walk start start, 0 < cycle.length ∧
        ∀ edge ∈ cycle.edges, IsTopEdge G M y edge) := by
  by_cases hlower : ∃ start, TopReaches G M y start vertex ∧ lower start = ⊤
  · obtain ⟨start, hreach, hstart⟩ := hlower
    exact ⟨start, hreach, Or.inl hstart⟩
  push Not at hlower
  have hstep : ∀ u, TopReaches G M y u vertex → ∃ edge, G.target edge = u ∧
      IsTopEdge G M y edge ∧ TopReaches G M y (G.source edge) vertex := by
    intro u hu
    have hyu : y u = ⊤ := hu.source_eq_top hvertex
    obtain ⟨edge, rfl, htight⟩ := exists_isTightAt_of_bellman_eq hy
      (show y u ≠ lower u by rw [hyu]; exact (hlower u hu).symm)
    have hmap : T.edgeMap edge (y (G.source edge)) = ⊤ := htight.trans hyu
    have hsource : y (G.source edge) = ⊤ := by
      by_contra hne
      exact hT.edgeMap_ne_top edge hne hmap
    rw [hsource] at hmap
    have hedge : IsTopEdge G M y edge := ⟨(htop edge hmap).1, (htop edge hmap).2, hsource, hyu⟩
    exact ⟨edge, rfl, hedge, hedge.topReaches.trans hu⟩
  obtain ⟨base, hbase, cycle, hlen, hcycle⟩ :=
    EdgeGraph.exists_closedWalk_of_forall_exists_incoming (G := G)
      (P := fun u => TopReaches G M y u vertex) (Q := IsTopEdge G M y) hstep
      (TopReaches.refl vertex)
  exact ⟨base, hbase, Or.inr ⟨cycle, hlen, hcycle⟩⟩

/-- **Unsupported top values are fed by contracting closed walks.**  Under the hypotheses of
`Maths.Transport.exists_topReaches_of_bellman_eq`, an unsupported top value of a Bellman fixed
point is reached along top edges from the base of a nonempty closed walk of top edges, and every
such closed walk has walk label `P` with `P 0 0 < P 1 1`: its affine holonomy has slope below
`1`. -/
theorem IsUnsupportedTop.exists_cycle [Finite E] {R : Transport G fun _ : V => ℝ}
    (hT : IsConcaveOnFinite T R)
    (htop : ∀ edge, T.edgeMap edge ⊤ = ⊤ → M edge 1 0 = 0 ∧ 0 < M edge 0 0)
    {lower y : V → ℝ≥0∞} (hy : T.bellman lower y = y) {vertex : V}
    (hvertex : IsUnsupportedTop G M lower y vertex) :
    ∃ start, TopReaches G M y start vertex ∧ ∃ cycle : G.Walk start start, 0 < cycle.length ∧
      (∀ edge ∈ cycle.edges, IsTopEdge G M y edge) ∧
        walkLabel M cycle 0 0 < walkLabel M cycle 1 1 := by
  obtain ⟨htop', hall⟩ := isUnsupportedTop_iff.1 hvertex
  obtain ⟨start, hstart, hlower | ⟨cycle, hlen, hcycle⟩⟩ :=
    exists_topReaches_of_bellman_eq hT htop hy htop'
  · exact absurd hlower (hall start hstart).1
  · exact ⟨start, hstart, cycle, hlen, hcycle, (hall start hstart).2 cycle hlen hcycle⟩

end Sources

/-! ### Contraction on the vertices reaching an unsupported top value -/

section Contraction

variable {G : EdgeGraph V E} {M : E → Matrix (Fin 2) (Fin 2) ℝ}

/-- **A contractive gauge on top edges.**  If every nonempty closed walk of top edges of `y` with
targets satisfying `S` has walk label `P` with `P 0 0 < P 1 1`, there are positive weights `w` and
a rate `ρ ∈ (0, 1)` with `(a / d) w_s ≤ ρ w_t` on every top edge whose target satisfies `S`. -/
private theorem exists_gauge [Finite V] [Finite E] (hM : ∀ edge, IsNonnegMobius (M edge))
    {y : V → ℝ≥0∞} {S : V → Prop}
    (hS : ∀ (start : V) (cycle : G.Walk start start), 0 < cycle.length →
      (∀ edge ∈ cycle.edges, IsTopEdge G M y edge ∧ S (G.target edge)) →
        walkLabel M cycle 0 0 < walkLabel M cycle 1 1) :
    ∃ (rate : ℝ) (gauge : V → ℝ), 0 < rate ∧ rate < 1 ∧ (∀ vertex, 0 < gauge vertex) ∧
      ∀ edge, IsTopEdge G M y edge → S (G.target edge) →
        M edge 0 0 / M edge 1 1 * gauge (G.source edge) ≤ rate * gauge (G.target edge) := by
  classical
  have := Fintype.ofFinite V
  let slope : E → ℝ := fun edge =>
    if IsTopEdge G M y edge ∧ S (G.target edge) then M edge 0 0 / M edge 1 1 else 0
  have hnonneg : ∀ edge, 0 ≤ slope edge := fun edge => by
    by_cases h : IsTopEdge G M y edge ∧ S (G.target edge)
    · simp only [slope, ite_eq_left h]
      exact div_nonneg (hM edge).nonneg_00 (hM edge).pos_11.le
    · simp only [slope, ite_eq_right h, le_refl]
  have hcycles : ∀ (start : V) (cycle : G.Walk start start), 0 < cycle.length →
      walkProd slope cycle < 1 := by
    intro start cycle hlen
    by_cases hall : ∀ edge ∈ cycle.edges, IsTopEdge G M y edge ∧ S (G.target edge)
    · have hcongr : walkProd slope cycle =
          walkProd (fun edge => M edge 0 0 / M edge 1 1) cycle := by
        unfold walkProd
        congr 1
        exact List.map_congr_left fun edge hedge => ite_eq_left (hall edge hedge)
      rw [hcongr, walkProd_div_eq_div cycle fun edge hedge => (hall edge hedge).1.1]
      exact (div_lt_one (isNonnegMobius_walkLabel hM cycle).pos_11).2
        (hS start cycle hlen hall)
    · push Not at hall
      obtain ⟨edge, hedge, hnot⟩ := hall
      have hzero : walkProd slope cycle = 0 := by
        unfold walkProd
        exact List.prod_eq_zero (List.mem_map.2 ⟨edge, hedge,
          ite_eq_right fun h => hnot h.1 h.2⟩)
      rw [hzero]
      exact one_pos
  obtain ⟨rate, gauge, hpos, hlt, hgauge⟩ :=
    (MaxAffineTransport.exists_contractiveGauge_iff_cycleProduct_lt_one (G := G) slope
      hnonneg).2 hcycles
  refine ⟨rate, gauge, hpos, hlt, hgauge.1, fun edge hedge hS' => ?_⟩
  have h := hgauge.2 edge
  simp only [slope, ite_eq_left (And.intro hedge hS')] at h
  exact h

variable {T : Transport G fun _ : V => ℝ≥0∞}

/-- On finite values a top edge acts by the affine map `x ↦ (a / d) x + b / d`. -/
private theorem edgeMap_ofReal_of_isTopEdge (hT : IsConcaveOnFinite T (ofMobius G M))
    {y : V → ℝ≥0∞} {edge : E} (hedge : IsTopEdge G M y edge) {x : ℝ} (hx : 0 ≤ x) :
    T.edgeMap edge (ENNReal.ofReal x) =
      ENNReal.ofReal (M edge 0 0 / M edge 1 1 * x + M edge 0 1 / M edge 1 1) := by
  rw [hT.edgeMap_ofReal edge hx, ofMobius_edgeMap, mobius_of_one_zero_eq_zero hedge.1]

/-- **Minimal families have no unsupported top value.**  Let `T` be a monotone transport
agreeing on finite values with the linear-fractional maps of nonnegative Möbius matrices, on
finitely many vertices and edges, whose edge maps send `∞` to `∞` only when `c = 0 < a`.  Let
`g` be a Bellman pre-fixed point lying below every Bellman pre-fixed point that is below `g` and
positive wherever `g` is.  Then `g` has no unsupported top value.

Otherwise, on the vertices reaching an unsupported top value along top edges, replace `∞` by
`λ w` for a contractive gauge `w` and a large `λ`: the result is a Bellman pre-fixed point below
`g`, positive wherever `g` is, and finite at the unsupported vertex. -/
theorem not_isUnsupportedTop_of_le [Finite V] [Finite E] (hmono : T.IsMonotone)
    (hM : ∀ edge, IsNonnegMobius (M edge)) (hT : IsConcaveOnFinite T (ofMobius G M))
    (htop : ∀ edge, T.edgeMap edge ⊤ = ⊤ → M edge 1 0 = 0 ∧ 0 < M edge 0 0)
    {lower g : V → ℝ≥0∞} (hg : T.bellman lower g ≤ g)
    (hmin : ∀ family, T.bellman lower family ≤ family → family ≤ g →
      (∀ vertex, g vertex ≠ 0 → family vertex ≠ 0) → g ≤ family)
    (vertex : V) : ¬IsUnsupportedTop G M lower g vertex := by
  classical
  intro hvertex
  obtain ⟨hreach, hback, hcycle⟩ := hvertex.facts
  obtain ⟨rate, gauge, hrate0, hrate1, hgauge0, hgauge⟩ :=
    exists_gauge (S := fun u => TopReaches G M g u vertex) hM hcycle
  obtain ⟨hlower, hlax⟩ := bellman_le_iff.1 hg
  have : Nonempty V := ⟨vertex⟩
  obtain ⟨K₁, hK₁⟩ := Finite.exists_le fun u : V => (lower u).toReal
  obtain ⟨K₂, hK₂⟩ := Finite.exists_le fun edge : E =>
    (T.edgeMap edge (g (G.source edge))).toReal
  obtain ⟨K₃, hK₃⟩ := Finite.exists_le fun edge : E => M edge 0 1 / M edge 1 1
  obtain ⟨u₀, hu₀⟩ := Finite.exists_min gauge
  set K := max (max K₁ K₂) (max K₃ 0) with hKdef
  have hK0 : 0 ≤ K := le_max_of_le_right (le_max_right _ _)
  have hm : 0 < gauge u₀ := hgauge0 u₀
  have hrate' : 0 < 1 - rate := sub_pos.2 hrate1
  set lam := (K + 1) / ((1 - rate) * gauge u₀) with hlamdef
  have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (mul_pos hrate' hm).le
  have hlam : ∀ u, K + 1 ≤ (1 - rate) * (lam * gauge u) := by
    intro u
    have h1 : (1 - rate) * (lam * gauge u₀) = K + 1 := by
      rw [hlamdef]
      field_simp
    calc K + 1 = (1 - rate) * (lam * gauge u₀) := h1.symm
      _ ≤ (1 - rate) * (lam * gauge u) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hu₀ u) hlam0) hrate'.le
  have hKlt : ∀ u, K < lam * gauge u := by
    intro u
    have h := hlam u
    have hnn : 0 ≤ lam * gauge u := mul_nonneg hlam0 (hgauge0 u).le
    nlinarith [mul_nonneg hrate0.le hnn]
  let g' : V → ℝ≥0∞ := fun u =>
    if TopReaches G M g u vertex then ENNReal.ofReal (lam * gauge u) else g u
  have hg'le : g' ≤ g := by
    intro u
    by_cases hu : TopReaches G M g u vertex
    · simp only [g', ite_eq_left hu, (hreach u hu).1, le_top]
    · simp only [g', ite_eq_right hu, le_refl]
  have hpre : T.bellman lower g' ≤ g' := by
    refine bellman_le_iff.2 ⟨fun u => ?_, fun edge => ?_⟩
    · by_cases hu : TopReaches G M g u vertex
      · simp only [g', ite_eq_left hu]
        rw [← ENNReal.ofReal_toReal (hreach u hu).2]
        exact ENNReal.ofReal_le_ofReal (((hK₁ u).trans (le_max_of_le_left (le_max_left _ _))).trans
          (hKlt u).le)
      · simp only [g', ite_eq_right hu]
        exact hlower u
    · by_cases ht : TopReaches G M g (G.target edge) vertex
      · have htarget : g' (G.target edge) = ENNReal.ofReal (lam * gauge (G.target edge)) := by
          simp only [g', ite_eq_left ht]
        rw [htarget]
        by_cases hedge : IsTopEdge G M g edge
        · have hs := hback edge hedge ht
          have hsource : g' (G.source edge) = ENNReal.ofReal (lam * gauge (G.source edge)) := by
            simp only [g', ite_eq_left hs]
          rw [hsource, edgeMap_ofReal_of_isTopEdge hT hedge
            (mul_nonneg hlam0 (hgauge0 _).le)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hge := hgauge edge hedge ht
          have hb : M edge 0 1 / M edge 1 1 ≤ K :=
            (hK₃ edge).trans (le_max_of_le_right (le_max_left _ _))
          have h1 : M edge 0 0 / M edge 1 1 * (lam * gauge (G.source edge)) ≤
              rate * (lam * gauge (G.target edge)) := by
            have := mul_le_mul_of_nonneg_left hge hlam0
            linarith
          linarith [hlam (G.target edge)]
        · have hfin : T.edgeMap edge (g (G.source edge)) ≠ ⊤ := by
            by_cases hs : g (G.source edge) = ⊤
            · rw [hs]
              exact edgeMap_top_ne_top_of_not_isTopEdge htop hs (hreach _ ht).1 hedge
            · exact hT.edgeMap_ne_top edge hs
          refine (hmono edge (hg'le _)).trans ?_
          rw [← ENNReal.ofReal_toReal hfin]
          exact ENNReal.ofReal_le_ofReal (((hK₂ edge).trans
            (le_max_of_le_left (le_max_right _ _))).trans (hKlt _).le)
      · have htarget : g' (G.target edge) = g (G.target edge) := by
          simp only [g', ite_eq_right ht]
        rw [htarget]
        exact (hmono edge (hg'le _)).trans (hlax edge)
  have hpos : ∀ u, g u ≠ 0 → g' u ≠ 0 := by
    intro u hu
    by_cases hr : TopReaches G M g u vertex
    · simp only [g', ite_eq_left hr]
      exact (ENNReal.ofReal_pos.2 (hK0.trans_lt (hKlt u))).ne'
    · simp only [g', ite_eq_right hr]
      exact hu
  have hle := hmin g' hpre hg'le hpos vertex
  simp only [g', ite_eq_left (TopReaches.refl vertex), hvertex.1, top_le_iff] at hle
  exact ENNReal.ofReal_ne_top hle

/-- **Support of top values of minimal families.**  Under the hypotheses of
`Maths.Transport.not_isUnsupportedTop_of_le`, every top value of `g` is supported or weakly
supported. -/
theorem isSupportedTop_or_isWeaklySupportedTop_of_le [Finite V] [Finite E]
    (hmono : T.IsMonotone) (hM : ∀ edge, IsNonnegMobius (M edge))
    (hT : IsConcaveOnFinite T (ofMobius G M))
    (htop : ∀ edge, T.edgeMap edge ⊤ = ⊤ → M edge 1 0 = 0 ∧ 0 < M edge 0 0)
    {lower g : V → ℝ≥0∞} (hg : T.bellman lower g ≤ g)
    (hmin : ∀ family, T.bellman lower family ≤ family → family ≤ g →
      (∀ vertex, g vertex ≠ 0 → family vertex ≠ 0) → g ≤ family)
    {vertex : V} (hvertex : g vertex = ⊤) :
    IsSupportedTop G M lower g vertex ∨ IsWeaklySupportedTop G M lower g vertex := by
  by_contra h
  push Not at h
  exact not_isUnsupportedTop_of_le hmono hM hT htop hg hmin vertex ⟨hvertex, h.1, h.2⟩

/-- **Support of the top values of the least fixed point.**  Under the hypotheses of
`Maths.Transport.not_isUnsupportedTop_of_le` on `T`, every vertex where the least fixed point is
`∞` is a supported or weakly supported top value of it. -/
theorem isSupportedTop_or_isWeaklySupportedTop_leastLaxMajorant [Finite V] [Finite E]
    (hmono : T.IsMonotone) (hM : ∀ edge, IsNonnegMobius (M edge))
    (hT : IsConcaveOnFinite T (ofMobius G M))
    (htop : ∀ edge, T.edgeMap edge ⊤ = ⊤ → M edge 1 0 = 0 ∧ 0 < M edge 0 0)
    (lower : V → ℝ≥0∞) {vertex : V} (hvertex : T.leastLaxMajorant lower vertex = ⊤) :
    IsSupportedTop G M lower (T.leastLaxMajorant lower) vertex ∨
      IsWeaklySupportedTop G M lower (T.leastLaxMajorant lower) vertex :=
  isSupportedTop_or_isWeaklySupportedTop_of_le hmono hM hT htop
    (bellman_leastLaxMajorant hmono lower).le
    (fun _ hfamily _ _ => leastLaxMajorant_le (bellman_le_iff.1 hfamily).1
      (bellman_le_iff.1 hfamily).2) hvertex

/-- **Support of the top values of an activation generator.**  Under the hypotheses of
`Maths.Transport.not_isUnsupportedTop_of_le` on `T`, if the real holonomy `h` of a nonempty
closed walk at `base` has `s < h s` for some `s > 0`, every vertex where the activation generator
at `base` is `∞` is a supported or weakly supported top value of it.  The replaced family is
positive at `base`, so no case distinction on `base` is needed. -/
theorem isSupportedTop_or_isWeaklySupportedTop_activationGenerator [Finite V] [Finite E]
    (hmono : T.IsMonotone) (hM : ∀ edge, IsNonnegMobius (M edge))
    (hT : IsConcaveOnFinite T (ofMobius G M))
    (htop : ∀ edge, T.edgeMap edge ⊤ = ⊤ → M edge 1 0 = 0 ∧ 0 < M edge 0 0)
    (lower : V → ℝ≥0∞) {base : V} (cycle : G.Walk base base) (hlen : 0 < cycle.length)
    {s : ℝ} (hs : 0 < s) (hlt : s < (ofMobius G M).holonomy cycle s) {vertex : V}
    (hvertex : T.activationGenerator lower base vertex = ⊤) :
    IsSupportedTop G M lower (T.activationGenerator lower base) vertex ∨
      IsWeaklySupportedTop G M lower (T.activationGenerator lower base) vertex := by
  classical
  have hA := (hT.isLeast_activationGenerator hmono lower cycle hlen hs hlt).2
  exact isSupportedTop_or_isWeaklySupportedTop_of_le hmono hM hT htop hA.1.1
    (fun _ hfamily _ hpos => hA.2 ⟨hfamily, pos_iff_ne_zero.2 (hpos base hA.1.2.ne')⟩) hvertex

/-- **Instability from an unsupported top value.**  Let `T` be a monotone transport agreeing on
finite values with the linear-fractional maps of nonnegative Möbius matrices, on finitely many
vertices and edges, whose edge maps send `∞` to `∞` only when `c = 0 < a`.  A family with an
unsupported top value is not Lyapunov stable for the Bellman operator.

Let `W` be the set of vertices reaching the unsupported vertex `v` along top edges, and `w` a
contractive gauge of rate `ρ < 1` for the top edges into `W`.  While an orbit stays near the
family at its finite values, every input into `W` other than a top edge is bounded by a constant,
so a bound `λ w` on `W` improves to `(ρ λ + β) w` at the next step.  From any start finite on `W`
the value at `v` therefore falls below the level `(1 + β / (1 - ρ)) w_v`, fixed in advance. -/
theorem not_isLyapunovStable_bellman_of_isUnsupportedTop [Finite V] [Finite E]
    (hmono : T.IsMonotone) (hM : ∀ edge, IsNonnegMobius (M edge))
    (hT : IsConcaveOnFinite T (ofMobius G M))
    (htop : ∀ edge, T.edgeMap edge ⊤ = ⊤ → M edge 1 0 = 0 ∧ 0 < M edge 0 0)
    {lower y : V → ℝ≥0∞} {vertex : V} (hvertex : IsUnsupportedTop G M lower y vertex) :
    ¬IsLyapunovStable (T.bellman lower) y := by
  classical
  intro hstable
  obtain ⟨hreach, hback, hcycle⟩ := hvertex.facts
  obtain ⟨rate, gauge, hrate0, hrate1, hgauge0, hgauge⟩ :=
    exists_gauge (S := fun u => TopReaches G M y u vertex) hM hcycle
  -- Bounds on the inputs into the vertices reaching `vertex` other than top edges.
  let bound : E → ℝ≥0∞ := fun edge =>
    T.edgeMap edge (if y (G.source edge) = ⊤ then ⊤ else y (G.source edge) + 1)
  have hbound : ∀ edge, TopReaches G M y (G.target edge) vertex → ¬IsTopEdge G M y edge →
      bound edge ≠ ⊤ := by
    intro edge ht hedge
    by_cases hs : y (G.source edge) = ⊤
    · simp only [bound, ite_eq_left hs]
      exact edgeMap_top_ne_top_of_not_isTopEdge htop hs (hreach _ ht).1 hedge
    · simp only [bound, ite_eq_right hs]
      exact hT.edgeMap_ne_top edge (ENNReal.add_ne_top.2 ⟨hs, ENNReal.one_ne_top⟩)
  have : Nonempty V := ⟨vertex⟩
  obtain ⟨K₁, hK₁⟩ := Finite.exists_le fun u : V => (lower u).toReal
  obtain ⟨K₂, hK₂⟩ := Finite.exists_le fun edge : E => (bound edge).toReal
  obtain ⟨K₃, hK₃⟩ := Finite.exists_le fun edge : E => M edge 0 1 / M edge 1 1
  obtain ⟨u₀, hu₀⟩ := Finite.exists_min gauge
  set K := max (max K₁ K₂) (max K₃ 0) with hKdef
  have hK0 : 0 ≤ K := le_max_of_le_right (le_max_right _ _)
  have hm : 0 < gauge u₀ := hgauge0 u₀
  have hrate' : 0 < 1 - rate := sub_pos.2 hrate1
  set β := K / gauge u₀ with hβdef
  have hβ0 : 0 ≤ β := div_nonneg hK0 hm.le
  have hβ : ∀ u, K ≤ β * gauge u := by
    intro u
    calc K = β * gauge u₀ := by rw [hβdef]; field_simp
      _ ≤ β * gauge u := mul_le_mul_of_nonneg_left (hu₀ u) hβ0
  set c := β / (1 - rate) with hcdef
  have hc0 : 0 ≤ c := div_nonneg hβ0 hrate'.le
  have hc : rate * c + β = c := by
    rw [hcdef]
    field_simp
    ring
  -- The neighbourhood of `y`.
  let N₁ : Set (V → ℝ≥0∞) := {x | ∀ u, y u ≠ ⊤ → x u < y u + 1}
  have hN₁ : N₁ ∈ 𝓝 y := by
    have h : ∀ u, ∀ᶠ x in 𝓝 y, y u ≠ ⊤ → x u < y u + 1 := by
      intro u
      by_cases hu : y u = ⊤
      · exact Eventually.of_forall fun _ h => absurd hu h
      · exact ((continuous_apply u).continuousAt.eventually
          (Iio_mem_nhds (ENNReal.lt_add_right hu one_ne_zero))).mono fun _ hx _ => hx
    exact Filter.eventually_all.2 h
  set Θ := (1 + c) * gauge vertex with hΘ
  let N₂ : Set (V → ℝ≥0∞) := {x | ENNReal.ofReal Θ < x vertex}
  have hN₂ : N₂ ∈ 𝓝 y :=
    (continuous_apply vertex).continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds (by rw [hvertex.1]; exact ENNReal.ofReal_lt_top))
  -- One step of the Bellman operator on the vertices reaching `vertex`.
  have hstep : ∀ (x : V → ℝ≥0∞) (lam : ℝ), 0 ≤ lam → x ∈ N₁ →
      (∀ u, TopReaches G M y u vertex → x u ≤ ENNReal.ofReal (lam * gauge u)) →
      ∀ u, TopReaches G M y u vertex →
        T.bellman lower x u ≤ ENNReal.ofReal ((rate * lam + β) * gauge u) := by
    intro x lam hlam hx hxle
    let z : V → ℝ≥0∞ := fun u =>
      if TopReaches G M y u vertex then ENNReal.ofReal ((rate * lam + β) * gauge u) else ⊤
    have hKz : ∀ u, K ≤ (rate * lam + β) * gauge u := fun u => by
      have := mul_nonneg (mul_nonneg hrate0.le hlam) (hgauge0 u).le
      nlinarith [hβ u]
    have hinc : T.incomingSup x ≤ z := by
      refine incomingSup_le_iff.2 fun edge => ?_
      by_cases ht : TopReaches G M y (G.target edge) vertex
      · simp only [z, ite_eq_left ht]
        by_cases hedge : IsTopEdge G M y edge
        · have hs := hback edge hedge ht
          refine (hmono edge (hxle _ hs)).trans ?_
          rw [edgeMap_ofReal_of_isTopEdge hT hedge (mul_nonneg hlam (hgauge0 _).le)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hge := mul_le_mul_of_nonneg_left (hgauge edge hedge ht) hlam
          have hb : M edge 0 1 / M edge 1 1 ≤ K :=
            (hK₃ edge).trans (le_max_of_le_right (le_max_left _ _))
          nlinarith [hβ (G.target edge)]
        · have hle : T.edgeMap edge (x (G.source edge)) ≤ bound edge := by
            refine hmono edge ?_
            by_cases hs : y (G.source edge) = ⊤
            · simp only [ite_eq_left hs, le_top]
            · simp only [ite_eq_right hs]
              exact (hx _ hs).le
          refine hle.trans ?_
          rw [← ENNReal.ofReal_toReal (hbound edge ht hedge)]
          exact ENNReal.ofReal_le_ofReal (((hK₂ edge).trans
            (le_max_of_le_left (le_max_right _ _))).trans (hKz _))
      · simp only [z, ite_eq_right ht, le_top]
    intro u hu
    refine sup_le ?_ ((hinc u).trans (by simp only [z, ite_eq_left hu, le_refl]))
    rw [← ENNReal.ofReal_toReal (hreach u hu).2]
    exact ENNReal.ofReal_le_ofReal (((hK₁ u).trans
      (le_max_of_le_left (le_max_left _ _))).trans (hKz u))
  -- A start finite on the vertices reaching `vertex`, close to `y`.
  let start : ℝ → V → ℝ≥0∞ := fun L u =>
    if TopReaches G M y u vertex then ENNReal.ofReal L else y u
  have hpert : Tendsto start atTop (𝓝 y) := by
    refine tendsto_pi_nhds.2 fun u => ?_
    by_cases hu : TopReaches G M y u vertex
    · simp only [start, ite_eq_left hu, (hreach u hu).1]
      exact ENNReal.tendsto_ofReal_atTop
    · simp only [start, ite_eq_right hu]
      exact tendsto_const_nhds
  obtain ⟨L, hL, hL0⟩ := ((hpert.eventually (hstable _ (inter_mem hN₁ hN₂))).and
    (eventually_ge_atTop 0)).exists
  set lam₀ := L / gauge u₀ with hlam₀
  have hlam₀0 : 0 ≤ lam₀ := div_nonneg hL0 hm.le
  have horbit : ∀ n : ℕ, ∀ u, TopReaches G M y u vertex →
      (T.bellman lower)^[n] (start L) u ≤ ENNReal.ofReal ((rate ^ n * lam₀ + c) * gauge u) := by
    intro n
    induction n with
    | zero =>
        intro u hu
        simp only [Function.iterate_zero, id, start, ite_eq_left hu, pow_zero, one_mul]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : L ≤ lam₀ * gauge u := by
          calc L = lam₀ * gauge u₀ := by rw [hlam₀]; field_simp
            _ ≤ lam₀ * gauge u := mul_le_mul_of_nonneg_left (hu₀ u) hlam₀0
        nlinarith [mul_nonneg hc0 (hgauge0 u).le]
    | succ n ih =>
        intro u hu
        rw [Function.iterate_succ_apply']
        have h := hstep _ (rate ^ n * lam₀ + c) (by positivity) (hL n).1 ih u hu
        have heq : rate * (rate ^ n * lam₀ + c) + β = rate ^ (n + 1) * lam₀ + c := by
          rw [pow_succ]
          linear_combination hc
        rwa [heq] at h
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (lam₀ + 1) by positivity) hrate1
  have hsmall : rate ^ n * lam₀ ≤ 1 := by
    have h1 : rate ^ n * (lam₀ + 1) < 1 := by
      rwa [lt_div_iff₀ (by positivity)] at hn
    nlinarith [pow_nonneg hrate0.le n]
  have hfall := horbit n vertex (TopReaches.refl vertex)
  have hle : ENNReal.ofReal ((rate ^ n * lam₀ + c) * gauge vertex) ≤ ENNReal.ofReal Θ :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (hgauge0 vertex).le)
  exact (hL n).2.not_ge (hfall.trans hle)

end Contraction

end Transport

end Maths
