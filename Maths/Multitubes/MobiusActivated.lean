/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.MobiusFixedLattice
public import Maths.Multitubes.MobiusTopValues
import Maths.Recursion.UnitIntervalChart

/-!
# The activated fixed point of a max-coupled Möbius network

Let `T` be a monotone transport with fibers `[0, ∞]`, concave on finite values relative to a
real transport `R`, on finitely many vertices and edges.  The **activated fixed point**
`Maths.Transport.activatedFixedPoint` is the least fixed point `x*` joined with the activation
generators `A_b` at the bases `b` of nonempty closed walks whose real holonomy `h` has `s < h s`
for some `s > 0`, finite or not.  It is a Bellman fixed point
(`Maths.Transport.IsConcaveOnFinite.bellman_activatedFixedPoint`), and for Möbius networks it
is the only candidate for a stable fixed point.

* **Below the activated fixed point.**  A Bellman pre-fixed point `y` not above the activated
  fixed point fails to lie above some activation generator `A_b`, so `y b = 0` while the real
  holonomy of a closed walk at `b` rises above the identity; it is not Lyapunov stable
  (`Maths.Transport.IsConcaveOnFinite.not_isLyapunovStable_bellman_of_not_activatedFixedPoint_le`).
  For Möbius networks that closed walk lies in the zero set of `y`, its edge maps fix `0`, and
  its walk label `P` has `P 1 1 < P 0 0`: slope at zero above `1`
  (`Maths.Transport.exists_zeroSet_cycle_of_not_activatedFixedPoint_le`).
* **Finite activated fixed points are Lyapunov stable** when the real edge maps are continuous,
  since no closed walk inside their zero set has slope at zero above `1`
  (`Maths.Transport.IsConcaveOnFinite.isLyapunovStable_activatedFixedPoint`).

For the extension to `[0, ∞]` of the linear-fractional maps of nonnegative Möbius matrices
`M e = !![a, b; c, d]`, and with no ray of fixed points through a finite value (no Bellman fixed
point takes a finite value above `x*` at the base of a nonempty tight closed walk with scalar
walk label), the top values are controlled as follows.

* **Sources of top values.**  At the base of a nonempty closed walk of edges with `c = 0 < a`
  whose affine holonomy has slope at least `1`, the activated fixed point is `∞`
  (`Maths.Transport.activatedFixedPoint_eq_top_of_cycle`): with a positive shift the least fixed
  point is `∞` there; with zero shift and slope above `1` an activation generator is; with the
  identity holonomy every fixed point positive and finite at the base would lie on a ray.  So every
  supported or weakly supported top value of any family is a top value of the activated fixed
  point (`Maths.Transport.activatedFixedPoint_eq_top_of_isSupportedTop`).
* **Generation.**  A Bellman fixed point whose top values are top values of the activated fixed
  point lies below it (`Maths.Transport.le_activatedFixedPoint_of_forall_eq_top`): each of its
  generating raised majorants is a top generator at a top value of the activated fixed point or
  an activation generator.
* **Selection.**  A Bellman fixed point not below the activated fixed point has a top value that
  is unsupported (`Maths.Transport.exists_isUnsupportedTop_of_not_le_activatedFixedPoint`).
  Hence every Bellman fixed point other than the activated one is not Lyapunov stable
  (`Maths.Transport.not_isLyapunovStable_bellman_of_ne_activatedFixedPoint`), and a Lyapunov
  stable fixed point is the activated one
  (`Maths.Transport.eq_activatedFixedPoint_of_isLyapunovStable`).
* **The greatest finite fixed point.**  The activated fixed point is the greatest finite fixed
  point exactly when it has no top value
  (`Maths.Transport.isGreatest_activatedFixedPoint_iff`); otherwise the greatest finite fixed
  point, if any, is not Lyapunov stable
  (`Maths.Transport.not_isLyapunovStable_of_isGreatest_of_eq_top`).
* **Top values of the activated fixed point** are all supported or weakly supported
  (`Maths.Transport.isSupportedTop_or_isWeaklySupportedTop_activatedFixedPoint`).

## Main definitions

* `Maths.Transport.activatedFixedPoint`: the least fixed point joined with the activation
  generators at bases of closed walks whose real holonomy rises above the identity.

## Main results

* `Maths.Transport.IsConcaveOnFinite.bellman_activatedFixedPoint`: the activated fixed point is a
  Bellman fixed point.
* `Maths.Transport.IsConcaveOnFinite.exists_eq_zero_of_not_activatedFixedPoint_le` and
  `Maths.Transport.IsConcaveOnFinite.not_isLyapunovStable_bellman_of_not_activatedFixedPoint_le`:
  instability below the activated fixed point.
* `Maths.Transport.exists_zeroSet_cycle_of_not_activatedFixedPoint_le`: the activating closed walk
  of a Möbius network lies in the zero set.
* `Maths.Transport.IsConcaveOnFinite.isLyapunovStable_activatedFixedPoint` and
  `Maths.Transport.isLyapunovStable_activatedFixedPoint_of_ne_top`: a finite activated fixed point
  is Lyapunov stable.
* `Maths.Transport.activatedFixedPoint_eq_top_of_cycle` and
  `Maths.Transport.activatedFixedPoint_eq_top_of_isSupportedTop`: **sources of top values**.
* `Maths.Transport.le_activatedFixedPoint_of_forall_eq_top`: **generation**.
* `Maths.Transport.exists_isUnsupportedTop_of_not_le_activatedFixedPoint`: fixed points not below
  the activated fixed point have an unsupported top value.
* `Maths.Transport.not_isLyapunovStable_bellman_of_ne_activatedFixedPoint` and
  `Maths.Transport.eq_activatedFixedPoint_of_isLyapunovStable`: **selection among all fixed
  points**.
* `Maths.Transport.isGreatest_activatedFixedPoint_iff` and
  `Maths.Transport.not_isLyapunovStable_of_isGreatest_of_eq_top`: the activated fixed point and
  the greatest finite fixed point.
* `Maths.Transport.IsTopEdge.mono`, `Maths.Transport.TopReaches.mono`,
  `Maths.Transport.IsSupportedTop.mono`,
  `Maths.Transport.isSupportedTop_or_isWeaklySupportedTop_mono`: support persists in larger
  families.
* `Maths.Transport.isSupportedTop_or_isWeaklySupportedTop_activatedFixedPoint`: the top values of
  the activated fixed point are supported or weakly supported.

## Implementation notes

The hypothesis excluding rays has the form of
`Maths.Transport.IsConcaveOnFinite.finite_tightRaisedMajorants`.  A closed walk with scalar walk
label is tight at every lax section, because its edge maps are injective and its holonomy is the
identity, so the hypothesis applies to every fixed point positive and finite at its base.  The
selection theorem uses the extension to `[0, ∞]`: its edge maps fix `∞` exactly when `c = 0 < a`,
and it preserves nonempty suprema, which gives the walk-supremum formula for raised majorants.
For networks of increasing Möbius self-maps of the unit interval the statements transfer through
the chart `p ↦ p / (1 - p)` (`Maths.ConcaveCrossing.adjugate_intervalChart_zero_one_mul_mul`), a
homeomorphism of `[0, 1]` onto `[0, ∞]`.

## TODO

Asymptotic stability of the activated fixed point when every top value is supported and no closed
walk inside its zero set has slope at zero exactly `1`, and its degeneracy otherwise.

## Tags

activated fixed point, top value, certainty, selection of equilibria, Lyapunov stability,
activation generator, Möbius transformation, linear-fractional map, Bayes update, echo chamber
-/

@[expose] public section

noncomputable section

namespace Maths

universe uV uE

variable {V : Type uV} {E : Type uE}

namespace Transport

open Set Filter Topology ConcaveCrossing
open scoped ENNReal

variable {G : EdgeGraph V E}

/-! ### The activated fixed point of a concave network -/

section Concave

variable (T : Transport G fun _ : V => ℝ≥0∞) in
/-- The **activated fixed point**: the least fixed point joined with the activation generators at
the bases of nonempty closed walks whose real holonomy `h` has `s < h s` for some `s > 0`, finite
or not. -/
def activatedFixedPoint (R : Transport G fun _ : V => ℝ) (lower : V → ℝ≥0∞) : V → ℝ≥0∞ :=
  T.leastLaxMajorant lower ⊔ ⨆ (base : V) (_ : ∃ (cycle : G.Walk base base) (s : ℝ),
    0 < cycle.length ∧ 0 < s ∧ s < R.holonomy cycle s), T.activationGenerator lower base

variable {T : Transport G fun _ : V => ℝ≥0∞} {R : Transport G fun _ : V => ℝ}

/-- The least fixed point lies below the activated fixed point. -/
theorem leastLaxMajorant_le_activatedFixedPoint (lower : V → ℝ≥0∞) :
    T.leastLaxMajorant lower ≤ T.activatedFixedPoint R lower :=
  le_sup_left

/-- An activation generator at the base of a nonempty closed walk whose real holonomy `h` has
`s < h s` for some `s > 0` lies below the activated fixed point. -/
theorem activationGenerator_le_activatedFixedPoint (lower : V → ℝ≥0∞) {base : V}
    (cycle : G.Walk base base) (hlen : 0 < cycle.length) {s : ℝ} (hs : 0 < s)
    (hlt : s < R.holonomy cycle s) :
    T.activationGenerator lower base ≤ T.activatedFixedPoint R lower :=
  le_sup_of_le_right (le_iSup₂_of_le (f := fun base (_ : ∃ (cycle : G.Walk base base) (s : ℝ),
    0 < cycle.length ∧ 0 < s ∧ s < R.holonomy cycle s) => T.activationGenerator lower base)
    base ⟨cycle, s, hlen, hs, hlt⟩ le_rfl)

namespace IsConcaveOnFinite

/-- **The activated fixed point is a fixed point.**  For a monotone transport concave on finite
values, on finitely many vertices, the activated fixed point is a Bellman fixed point: the least
fixed point and the activation generators that it joins are fixed points, and on chains the join
of finitely many fixed points is one. -/
theorem bellman_activatedFixedPoint [Finite V] (hmono : T.IsMonotone)
    (hT : IsConcaveOnFinite T R) (lower : V → ℝ≥0∞) :
    T.bellman lower (T.activatedFixedPoint R lower) = T.activatedFixedPoint R lower := by
  classical
  set P : V → Prop := fun base => ∃ (cycle : G.Walk base base) (s : ℝ),
    0 < cycle.length ∧ 0 < s ∧ s < R.holonomy cycle s with hPdef
  have hAfix : ∀ base, P base →
      T.bellman lower (T.activationGenerator lower base) = T.activationGenerator lower base :=
    fun base ⟨cycle, s, hlen, hs, hlt⟩ =>
      hT.bellman_activationGenerator hmono lower cycle hlen hs hlt
  have hlax : T.IsLaxSection (T.activatedFixedPoint R lower) := by
    simp only [activatedFixedPoint, iSup_subtype']
    exact IsLaxSection.sup_iSup hmono (isLaxSection_leastLaxMajorant hmono lower)
      fun base => (bellman_le_iff.1 (hAfix base.1 base.2).le).2
  refine le_antisymm (bellman_le_iff.2 ⟨(le_leastLaxMajorant lower).trans le_sup_left, hlax⟩)
    (sup_le ?_ (iSup₂_le fun base hbase => ?_))
  · exact (bellman_leastLaxMajorant hmono lower).ge.trans
      (hmono.monotone_bellman lower (leastLaxMajorant_le_activatedFixedPoint lower))
  · obtain ⟨cycle, s, hlen, hs, hlt⟩ := hbase
    exact (hAfix base ⟨cycle, s, hlen, hs, hlt⟩).ge.trans (hmono.monotone_bellman lower
      (activationGenerator_le_activatedFixedPoint lower cycle hlen hs hlt))

/-- **Below the activated fixed point.**  A Bellman pre-fixed point not above the activated fixed
point vanishes at the base of a nonempty closed walk whose real holonomy `h` has `s < h s` for
some `s > 0`, where the activation generator does not lie below it. -/
theorem exists_eq_zero_of_not_activatedFixedPoint_le {lower y : V → ℝ≥0∞}
    (hy : T.bellman lower y ≤ y) (hle : ¬T.activatedFixedPoint R lower ≤ y) :
    ∃ (base : V) (cycle : G.Walk base base) (s : ℝ), 0 < cycle.length ∧ 0 < s ∧
      s < R.holonomy cycle s ∧ y base = 0 ∧ ¬T.activationGenerator lower base ≤ y := by
  obtain ⟨hlower, hlax⟩ := bellman_le_iff.1 hy
  by_contra hnone
  push Not at hnone
  refine hle (sup_le (leastLaxMajorant_le hlower hlax) (iSup₂_le fun base hbase => ?_))
  obtain ⟨cycle, s, hlen, hs, hlt⟩ := hbase
  by_contra hA
  have hzero : y base ≠ 0 := fun h0 => hA (hnone base cycle s hlen hs hlt h0)
  exact hA (activationGenerator_le hy hzero)

/-- **Instability below the activated fixed point.**  For a monotone transport concave on finite
values, a Bellman pre-fixed point not above the activated fixed point is not Lyapunov stable: it
vanishes at the base of a closed walk whose real holonomy rises above the identity. -/
theorem not_isLyapunovStable_bellman_of_not_activatedFixedPoint_le (hmono : T.IsMonotone)
    (hT : IsConcaveOnFinite T R) {lower y : V → ℝ≥0∞} (hy : T.bellman lower y ≤ y)
    (hle : ¬T.activatedFixedPoint R lower ≤ y) : ¬IsLyapunovStable (T.bellman lower) y := by
  obtain ⟨base, cycle, s, -, hs, hlt, hbase, -⟩ :=
    exists_eq_zero_of_not_activatedFixedPoint_le hy hle
  exact hT.not_isLyapunovStable_bellman hmono hbase cycle hs hlt

/-- **Finite activated fixed points are Lyapunov stable.**  For a monotone transport concave on
finite values with continuous real edge maps, on finitely many vertices and edges, a finite
activated fixed point is Lyapunov stable: a closed walk inside its zero set with slope at zero
above `1` would make an activation generator positive at its base, and that generator lies below
the activated fixed point. -/
theorem isLyapunovStable_activatedFixedPoint [Finite V] [Finite E] (hmono : T.IsMonotone)
    (hT : IsConcaveOnFinite T R) (hcont : ∀ edge, ContinuousOn (R.edgeMap edge) (Ici 0))
    {lower : V → ℝ≥0∞} (hfin : ∀ vertex, T.activatedFixedPoint R lower vertex ≠ ⊤) :
    IsLyapunovStable (T.bellman lower) (T.activatedFixedPoint R lower) := by
  classical
  refine hT.isLyapunovStable_bellman hmono hcont (hT.bellman_activatedFixedPoint hmono lower) hfin
    fun base cycle hlen hzero => ?_
  by_contra hslope
  obtain ⟨s, hs, hlt⟩ := one_lt_slopeAtZero_iff.1 (not_le.1 hslope)
  have hne : cycle.edges ≠ [] :=
    List.ne_nil_of_length_pos (by rwa [EdgeGraph.Walk.edges_length])
  have hbase : T.activatedFixedPoint R lower base = 0 := by
    have h := hzero _ (List.head_mem hne)
    rwa [EdgeGraph.Walk.source_head] at h
  have hA := (hT.isLeast_activationGenerator hmono lower cycle hlen hs hlt).2
  have hpos := hA.1.2.trans_le (activationGenerator_le_activatedFixedPoint (R := R) lower cycle
    hlen hs hlt base)
  exact hpos.ne' hbase

end IsConcaveOnFinite

end Concave

/-! ### Möbius networks -/

section Mobius

variable {M : E → Matrix (Fin 2) (Fin 2) ℝ}

/-- A top edge of a family is a top edge of every larger family. -/
theorem IsTopEdge.mono {y y' : V → ℝ≥0∞} (hle : y ≤ y') {edge : E}
    (hedge : IsTopEdge G M y edge) : IsTopEdge G M y' edge :=
  ⟨hedge.1, hedge.2.1, top_le_iff.1 (hedge.2.2.1.symm.le.trans (hle _)),
    top_le_iff.1 (hedge.2.2.2.symm.le.trans (hle _))⟩

/-- Reachability along top edges of a family persists in every larger family. -/
theorem TopReaches.mono {y y' : V → ℝ≥0∞} (hle : y ≤ y') {start finish : V}
    (h : TopReaches G M y start finish) : TopReaches G M y' start finish :=
  let ⟨walk, hwalk⟩ := h
  ⟨walk, fun edge hedge => (hwalk edge hedge).mono hle⟩

/-- A supported top value of a family is a supported top value of every larger family. -/
theorem IsSupportedTop.mono {lower y y' : V → ℝ≥0∞} (hle : y ≤ y') {vertex : V}
    (h : IsSupportedTop G M lower y vertex) : IsSupportedTop G M lower y' vertex := by
  obtain ⟨htop, start, hreach, hsource⟩ := h
  refine ⟨top_le_iff.1 (htop.symm.le.trans (hle vertex)), start, hreach.mono hle, ?_⟩
  rcases hsource with hlower | ⟨cycle, hlen, hcycle, hgt⟩
  · exact Or.inl hlower
  · exact Or.inr ⟨cycle, hlen, fun edge hedge => (hcycle edge hedge).mono hle, hgt⟩

/-- A supported or weakly supported top value of a family is a supported or weakly supported top
value of every larger family. -/
theorem isSupportedTop_or_isWeaklySupportedTop_mono {lower y y' : V → ℝ≥0∞} (hle : y ≤ y')
    {vertex : V}
    (h : IsSupportedTop G M lower y vertex ∨ IsWeaklySupportedTop G M lower y vertex) :
    IsSupportedTop G M lower y' vertex ∨ IsWeaklySupportedTop G M lower y' vertex := by
  rcases h with h | ⟨htop, -, start, hreach, cycle, hlen, hcycle, heq⟩
  · exact Or.inl (h.mono hle)
  · by_cases hs : IsSupportedTop G M lower y' vertex
    · exact Or.inl hs
    · exact Or.inr ⟨top_le_iff.1 (htop.symm.le.trans (hle vertex)), hs, start, hreach.mono hle,
        cycle, hlen, fun edge hedge => (hcycle edge hedge).mono hle, heq⟩

/-- **The activating closed walk lies in the zero set.**  Let the edge maps be monotone maps of
`[0, ∞]` given on finite values by nonnegative Möbius matrices.  A Bellman pre-fixed point `y` not
above the activated fixed point vanishes along a nonempty closed walk whose edge maps fix `0` and
are not constant (`b = 0 < a`), and whose walk label `P` has `P 0 1 = 0` and `P 1 1 < P 0 0`:
its holonomy has slope at zero `P 0 0 / P 1 1` above `1`. -/
theorem exists_zeroSet_cycle_of_not_activatedFixedPoint_le {T : Transport G fun _ : V => ℝ≥0∞}
    (hmono : T.IsMonotone) (hM : ∀ edge, IsNonnegMobius (M edge))
    (hT : IsConcaveOnFinite T (ofMobius G M)) {lower y : V → ℝ≥0∞}
    (hy : T.bellman lower y ≤ y) (hle : ¬T.activatedFixedPoint (ofMobius G M) lower ≤ y) :
    ∃ (base : V) (cycle : G.Walk base base), 0 < cycle.length ∧ y base = 0 ∧
      walkLabel M cycle 0 1 = 0 ∧ walkLabel M cycle 1 1 < walkLabel M cycle 0 0 ∧
      ∀ edge ∈ cycle.edges, M edge 0 1 = 0 ∧ 0 < M edge 0 0 ∧ y (G.source edge) = 0 := by
  obtain ⟨base, cycle, s, hlen, hs, hlt, hbase, -⟩ :=
    IsConcaveOnFinite.exists_eq_zero_of_not_activatedFixedPoint_le hy hle
  have hlax := (bellman_le_iff.1 hy).2
  have hP := isNonnegMobius_walkLabel hM cycle
  have h01 : walkLabel M cycle 0 1 = 0 := by
    have h := hlax.holonomy_le hmono cycle
    rw [hbase, holonomy, ← ENNReal.ofReal_zero, hT.walkMap_ofReal cycle le_rfl,
      walkMap_ofMobius hM cycle le_rfl, ENNReal.ofReal_le_ofReal_iff le_rfl, mobius, mul_zero,
      zero_add, mul_zero, zero_add, div_le_iff₀ hP.pos_11, zero_mul] at h
    exact le_antisymm h hP.nonneg_01
  rw [holonomy_ofMobius hM cycle hs.le, mobius, h01, add_zero, lt_div_iff₀ (hP.denom_pos hs.le)]
    at hlt
  have hgap : walkLabel M cycle 1 1 < walkLabel M cycle 0 0 := by
    have h1 : walkLabel M cycle 1 1 * s < walkLabel M cycle 0 0 * s := by
      nlinarith [mul_nonneg hP.nonneg_10 (mul_nonneg hs.le hs.le)]
    exact lt_of_mul_lt_mul_right h1 hs.le
  have hedges := forall_mem_edges_of_walkLabel_zero_one hM cycle h01 (hP.pos_11.trans hgap)
  obtain ⟨-, hzero⟩ := cycle.forall_mem_edges_of_finish (P := fun vertex => y vertex = 0)
    (fun edge hedge => hT.source_eq_zero_of_target_eq_zero hmono hM hlax (hedges edge hedge).1
      (hedges edge hedge).2) hbase
  exact ⟨base, cycle, hlen, hbase, h01, hgap, fun edge hedge =>
    ⟨(hedges edge hedge).1, (hedges edge hedge).2, (hzero edge hedge).1⟩⟩

/-- A finite activated fixed point of the extension to `[0, ∞]` of the linear-fractional maps of
nonnegative Möbius matrices, on finitely many vertices and edges, is Lyapunov stable. -/
theorem isLyapunovStable_activatedFixedPoint_of_ne_top [Finite V] [Finite E]
    (hM : ∀ edge, IsNonnegMobius (M edge)) {lower : V → ℝ≥0∞}
    (hfin : ∀ vertex,
      (ofMobius G M).ennrealExtension.activatedFixedPoint (ofMobius G M) lower vertex ≠ ⊤) :
    IsLyapunovStable ((ofMobius G M).ennrealExtension.bellman lower)
      ((ofMobius G M).ennrealExtension.activatedFixedPoint (ofMobius G M) lower) :=
  (isConcaveOnFinite_ennrealExtension fun edge => (hM edge).isConcaveMonotoneSelfMap
    ).isLyapunovStable_activatedFixedPoint (isMonotone_ennrealExtension _)
    (fun edge => (hM edge).continuousOn_mobius) hfin

/-- An edge map of the extension to `[0, ∞]` whose matrix is diagonal with positive diagonal
entries is injective. -/
private theorem injective_edgeMap_of_diagonal (hM : ∀ edge, IsNonnegMobius (M edge)) {edge : E}
    (h01 : M edge 0 1 = 0) (h10 : M edge 1 0 = 0) (h00 : 0 < M edge 0 0) :
    Function.Injective ((ofMobius G M).ennrealExtension.edgeMap edge) := by
  have hT := isConcaveOnFinite_ennrealExtension (R := ofMobius G M) fun e =>
    (hM e).isConcaveMonotoneSelfMap
  have htop : (ofMobius G M).ennrealExtension.edgeMap edge ⊤ = ⊤ :=
    (ennrealExtension_ofMobius_edgeMap_top_eq_top_iff (hM edge)).2 ⟨h10, h00⟩
  have hfin : ∀ x : ℝ, 0 ≤ x → (ofMobius G M).ennrealExtension.edgeMap edge (ENNReal.ofReal x) =
      ENNReal.ofReal (M edge 0 0 / M edge 1 1 * x) := by
    intro x hx
    rw [hT.edgeMap_ofReal edge hx, ofMobius_edgeMap, mobius_of_one_zero_eq_zero h10, h01,
      zero_div, add_zero]
  have hslope : 0 < M edge 0 0 / M edge 1 1 := div_pos h00 (hM edge).pos_11
  intro x x' hxx'
  rcases eq_or_ne x ⊤ with rfl | hx <;> rcases eq_or_ne x' ⊤ with rfl | hx'
  · rfl
  · rw [htop, ← ENNReal.ofReal_toReal hx', hfin _ ENNReal.toReal_nonneg] at hxx'
    exact absurd hxx'.symm ENNReal.ofReal_ne_top
  · rw [htop, ← ENNReal.ofReal_toReal hx, hfin _ ENNReal.toReal_nonneg] at hxx'
    exact absurd hxx' ENNReal.ofReal_ne_top
  · rw [← ENNReal.ofReal_toReal hx, ← ENNReal.ofReal_toReal hx', hfin _ ENNReal.toReal_nonneg,
      hfin _ ENNReal.toReal_nonneg, ENNReal.ofReal_eq_ofReal_iff (by positivity)
      (by positivity)] at hxx'
    rw [← ENNReal.ofReal_toReal hx, ← ENNReal.ofReal_toReal hx',
      mul_left_cancel₀ hslope.ne' hxx']

/-- With monotone edge maps, if a lax section is carried exactly to its finish value along a walk
of injective edge maps, every edge of the walk is tight at it. -/
private theorem forall_isTightAt_of_walkMap_eq {T : Transport G fun _ : V => ℝ≥0∞}
    (hmono : T.IsMonotone) {f : V → ℝ≥0∞} (hf : T.IsLaxSection f) {start finish : V}
    (walk : G.Walk start finish)
    (hinj : ∀ edge ∈ walk.edges, Function.Injective (T.edgeMap edge))
    (heq : T.walkMap walk (f start) = f finish) : ∀ edge ∈ walk.edges, T.IsTightAt f edge := by
  induction walk with
  | nil => simp
  | concat edge walk ih =>
      rw [walkMap_concat] at heq
      have htight : T.IsTightAt f edge :=
        le_antisymm (hf edge) (heq.symm.le.trans (hmono edge (hf.walkMap_le hmono walk)))
      have hwalk : T.walkMap walk (f start) = f (G.source edge) :=
        hinj edge (by simp) (heq.trans htight.symm)
      intro e he
      rw [EdgeGraph.Walk.edges_concat, List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact ih (fun e he => hinj e (by simp [he])) hwalk e he
      · exact htight

/-- Along a walk of edges with `c = 0 < a`, the extension to `[0, ∞]` carries `∞` to `∞`. -/
private theorem walkMap_top_of_forall (hM : ∀ edge, IsNonnegMobius (M edge)) {start finish : V}
    (walk : G.Walk start finish) (hedges : ∀ edge ∈ walk.edges, M edge 1 0 = 0 ∧ 0 < M edge 0 0) :
    (ofMobius G M).ennrealExtension.walkMap walk ⊤ = ⊤ := by
  induction walk with
  | nil => rfl
  | concat edge walk ih =>
      rw [walkMap_concat, ih fun e he => hedges e (by simp [he])]
      exact (ennrealExtension_ofMobius_edgeMap_top_eq_top_iff (hM edge)).2 (hedges edge (by simp))

/-- The activation threshold read as a growth condition: a closed walk whose walk label has
`P 0 1 = 0`, `P 1 0 > 0` and `P 1 1 < P 0 0` has a real holonomy with `s < h s` for some
`s > 0`. -/
private theorem exists_lt_holonomy_of_walkLabel (hM : ∀ edge, IsNonnegMobius (M edge))
    {base : V} (cycle : G.Walk base base) (h01 : walkLabel M cycle 0 1 = 0)
    (h10 : 0 < walkLabel M cycle 1 0) (hgap : walkLabel M cycle 1 1 < walkLabel M cycle 0 0) :
    ∃ s : ℝ, 0 < s ∧ s < (ofMobius G M).holonomy cycle s := by
  have hP := isNonnegMobius_walkLabel hM cycle
  set s := (walkLabel M cycle 0 0 - walkLabel M cycle 1 1) / (2 * walkLabel M cycle 1 0)
    with hsdef
  have hs : 0 < s := div_pos (sub_pos.2 hgap) (by positivity)
  have hPs : walkLabel M cycle 1 0 * s =
      (walkLabel M cycle 0 0 - walkLabel M cycle 1 1) / 2 := by
    rw [hsdef]
    field_simp
  refine ⟨s, hs, ?_⟩
  rw [holonomy_ofMobius hM cycle hs.le, mobius, h01, add_zero, lt_div_iff₀ (hP.denom_pos hs.le)]
  nlinarith [mul_pos hs (sub_pos.2 hgap)]

variable [Finite V] [Finite E]

omit [Finite V] [Finite E] in
/-- **Sources of top values.**  For the extension to `[0, ∞]` of the linear-fractional maps of
nonnegative Möbius matrices, with no fixed point taking a finite value above the least fixed
point at the base of a nonempty tight closed walk with scalar walk label: at the base of a
nonempty closed walk of edges with `c = 0 < a` whose walk label `P` has `P 1 1 ≤ P 0 0`, so that
its affine holonomy has slope at least `1`, the activated fixed point is `∞`. -/
theorem activatedFixedPoint_eq_top_of_cycle (hM : ∀ edge, IsNonnegMobius (M edge))
    {lower : V → ℝ≥0∞}
    (hray : ∀ w, (ofMobius G M).ennrealExtension.bellman lower w = w →
      ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ edge ∈ cycle.edges, (ofMobius G M).ennrealExtension.IsTightAt w edge) →
      (ofMobius G M).ennrealExtension.leastLaxMajorant lower base < w base →
      walkLabel M cycle 0 1 = 0 → walkLabel M cycle 1 0 = 0 →
      walkLabel M cycle 0 0 = walkLabel M cycle 1 1 → w base = ⊤)
    {base : V} (cycle : G.Walk base base) (hlen : 0 < cycle.length)
    (hedges : ∀ edge ∈ cycle.edges, M edge 1 0 = 0 ∧ 0 < M edge 0 0)
    (hslope : walkLabel M cycle 1 1 ≤ walkLabel M cycle 0 0) :
    (ofMobius G M).ennrealExtension.activatedFixedPoint (ofMobius G M) lower base = ⊤ := by
  classical
  set T := (ofMobius G M).ennrealExtension with hTdef
  have hmono : T.IsMonotone := isMonotone_ennrealExtension _
  have hT : IsConcaveOnFinite T (ofMobius G M) :=
    isConcaveOnFinite_ennrealExtension fun edge => (hM edge).isConcaveMonotoneSelfMap
  have hP := isNonnegMobius_walkLabel hM cycle
  have h10 : walkLabel M cycle 1 0 = 0 :=
    walkLabel_one_zero_eq_zero cycle fun edge hedge => (hedges edge hedge).1
  have h00 : 0 < walkLabel M cycle 0 0 := hP.pos_11.trans_le hslope
  set k := walkLabel M cycle 0 0 / walkLabel M cycle 1 1 with hkdef
  set m := walkLabel M cycle 0 1 / walkLabel M cycle 1 1 with hmdef
  have hk : 1 ≤ k := (one_le_div hP.pos_11).2 hslope
  have hlaxfin : ∀ f : V → ℝ≥0∞, T.IsLaxSection f → f base ≠ ⊤ →
      k * (f base).toReal + m ≤ (f base).toReal := by
    intro f hf hfin
    have h := hf.holonomy_le hmono cycle
    rw [← ENNReal.ofReal_toReal hfin, holonomy, hT.walkMap_ofReal cycle ENNReal.toReal_nonneg,
      walkMap_ofMobius hM cycle ENNReal.toReal_nonneg, mobius_of_one_zero_eq_zero h10,
      ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at h
    exact h
  have hxle : T.leastLaxMajorant lower ≤ T.activatedFixedPoint (ofMobius G M) lower :=
    leastLaxMajorant_le_activatedFixedPoint lower
  have hx := isLaxSection_leastLaxMajorant hmono lower
  rcases hP.nonneg_01.lt_or_eq with h01 | h01
  · -- A positive shift: the least fixed point is `∞` at the base.
    have hm : 0 < m := div_pos h01 hP.pos_11
    have htop : T.leastLaxMajorant lower base = ⊤ := by
      by_contra hne
      have h := hlaxfin _ hx hne
      nlinarith [ENNReal.toReal_nonneg (a := T.leastLaxMajorant lower base)]
    exact top_le_iff.1 (htop ▸ hxle base)
  have hm : m = 0 := by rw [hmdef, ← h01, zero_div]
  rcases hslope.lt_or_eq with hgt | heq
  · -- Zero shift and slope above `1`: the activation generator is `∞` at the base.
    have hk1 : 1 < k := (one_lt_div hP.pos_11).2 hgt
    have hgrowth : (1 : ℝ) < (ofMobius G M).holonomy cycle 1 := by
      rw [holonomy_ofMobius hM cycle zero_le_one, mobius_of_one_zero_eq_zero h10, ← hkdef,
        ← hmdef, hm, add_zero, mul_one]
      exact hk1
    have hA := (hT.isLeast_activationGenerator hmono lower cycle hlen one_pos hgrowth).2
    have hAtop : T.activationGenerator lower base base = ⊤ := by
      by_contra hne
      have h := hlaxfin _ (bellman_le_iff.1 hA.1.1).2 hne
      have hq : 0 < (T.activationGenerator lower base base).toReal :=
        ENNReal.toReal_pos hA.1.2.ne' hne
      rw [hm, add_zero] at h
      nlinarith
    exact top_le_iff.1 (hAtop ▸ activationGenerator_le_activatedFixedPoint lower cycle hlen
      one_pos hgrowth base)
  -- The identity holonomy.
  have hdiag : ∀ edge ∈ cycle.edges, M edge 0 1 = 0 ∧ M edge 1 0 = 0 ∧ 0 < M edge 0 0 :=
    fun edge hedge =>
      let h := forall_mem_edges_of_walkLabel_zero_one hM cycle h01.symm h00 edge hedge
      ⟨h.1, (hedges edge hedge).1, h.2⟩
  have hid : ∀ point, T.holonomy cycle point = point :=
    hT.holonomy_eq_of_walkLabel hmono hM cycle h01.symm h10 heq.symm
  have htight : ∀ f : V → ℝ≥0∞, T.IsLaxSection f → ∀ edge ∈ cycle.edges, T.IsTightAt f edge :=
    fun f hf => forall_isTightAt_of_walkMap_eq hmono hf cycle
      (fun edge hedge => injective_edgeMap_of_diagonal hM (hdiag edge hedge).1
        (hdiag edge hedge).2.1 (hdiag edge hedge).2.2) (hid (f base))
  have hnofin : ∀ w, T.bellman lower w = w → T.leastLaxMajorant lower base < w base →
      w base = ⊤ := fun w hw hlt =>
    hray w hw base cycle hlen (htight w (bellman_le_iff.1 hw.le).2) hlt h01.symm h10 heq.symm
  rcases eq_or_ne (T.leastLaxMajorant lower base) ⊤ with hxtop | hxfin
  · exact top_le_iff.1 (hxtop ▸ hxle base)
  rcases eq_or_ne (T.leastLaxMajorant lower base) 0 with hx0 | hx0
  · -- The least fixed point vanishes at the base: some closed walk there rises above `1`.
    have hG₁ : T.bellman lower (T.leastLaxMajorant (lower ⊔ Function.update ⊥ base 1)) =
        T.leastLaxMajorant (lower ⊔ Function.update ⊥ base 1) :=
      bellman_leastLaxMajorant_sup_update hmono lower cycle hlen (hid 1).ge
    have hG₁top : T.leastLaxMajorant (lower ⊔ Function.update ⊥ base 1) base = ⊤ :=
      hnofin _ hG₁ (hx0 ▸ zero_lt_one.trans_le (le_leastLaxMajorant_sup_update_apply lower base 1))
    have hsup := leastLaxMajorant_sup_update_apply_self
      (preservesNonemptySSup_ennrealExtension_ofMobius (G := G) hM) lower base (1 : ℝ≥0∞)
    rw [hG₁top, hx0, zero_sup] at hsup
    obtain ⟨D, hD⟩ : ∃ D : G.Walk base base, 1 < T.holonomy D 1 := by
      by_contra hnone
      push Not at hnone
      have h : (⨆ D : G.Walk base base, T.holonomy D 1) ≤ 1 := iSup_le hnone
      rw [← hsup, top_le_iff] at h
      exact ENNReal.one_ne_top h
    have hDlen : 0 < D.length := by
      rcases Nat.eq_zero_or_pos D.length with h | h
      · rw [EdgeGraph.Walk.eq_nil_of_length_eq_zero h] at hD
        exact absurd hD (lt_irrefl 1)
      · exact h
    have hDgrowth : (1 : ℝ) < (ofMobius G M).holonomy D 1 := by
      rw [← ENNReal.ofReal_one, holonomy, hT.walkMap_ofReal D zero_le_one] at hD
      exact (ENNReal.ofReal_lt_ofReal_iff'.1 hD).1
    have hA := hT.isLeast_activationGenerator hmono lower D hDlen one_pos hDgrowth
    have hAtop := hnofin _ (hT.bellman_activationGenerator hmono lower D hDlen one_pos hDgrowth)
      (hx0 ▸ hA.2.1.2)
    exact top_le_iff.1 (hAtop ▸ activationGenerator_le_activatedFixedPoint lower D hDlen one_pos
      hDgrowth base)
  · -- The least fixed point is positive and finite at the base: it would start a ray.
    exfalso
    obtain ⟨hfix, hval⟩ := (IsConcaveOnFinite.ray_of_walkLabel hM lower
      (bellman_leastLaxMajorant hmono lower) cycle hlen h01.symm h10 heq.symm
      (pos_iff_ne_zero.2 hx0)).2 (T.leastLaxMajorant lower base + 1)
      (mem_Ici.2 le_self_add)
    have h := hnofin _ hfix (by rw [hval]; exact ENNReal.lt_add_right hxfin one_ne_zero)
    rw [hval] at h
    exact ENNReal.add_ne_top.2 ⟨hxfin, ENNReal.one_ne_top⟩ h

omit [Finite E] in
/-- Under the hypotheses of `Maths.Transport.activatedFixedPoint_eq_top_of_cycle`, the activated
fixed point carries a top value forward along every walk of edges with `c = 0 < a`. -/
theorem activatedFixedPoint_eq_top_of_walk (hM : ∀ edge, IsNonnegMobius (M edge))
    (lower : V → ℝ≥0∞) {start finish : V} (walk : G.Walk start finish)
    (hedges : ∀ edge ∈ walk.edges, M edge 1 0 = 0 ∧ 0 < M edge 0 0)
    (hstart : (ofMobius G M).ennrealExtension.activatedFixedPoint (ofMobius G M) lower start = ⊤) :
    (ofMobius G M).ennrealExtension.activatedFixedPoint (ofMobius G M) lower finish = ⊤ := by
  have hT := isConcaveOnFinite_ennrealExtension (R := ofMobius G M) fun edge =>
    (hM edge).isConcaveMonotoneSelfMap
  have hlax := (bellman_le_iff.1 (hT.bellman_activatedFixedPoint
    (isMonotone_ennrealExtension _) lower).le).2
  have h := hlax.walkMap_le (isMonotone_ennrealExtension _) walk
  rw [hstart, walkMap_top_of_forall hM walk hedges] at h
  exact top_le_iff.1 h

omit [Finite E] in
/-- **Supported top values are top values of the activated fixed point.**  Under the hypotheses
of `Maths.Transport.activatedFixedPoint_eq_top_of_cycle`, every supported or weakly supported top
value of any family is a vertex where the activated fixed point is `∞`. -/
theorem activatedFixedPoint_eq_top_of_isSupportedTop (hM : ∀ edge, IsNonnegMobius (M edge))
    {lower : V → ℝ≥0∞}
    (hray : ∀ w, (ofMobius G M).ennrealExtension.bellman lower w = w →
      ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ edge ∈ cycle.edges, (ofMobius G M).ennrealExtension.IsTightAt w edge) →
      (ofMobius G M).ennrealExtension.leastLaxMajorant lower base < w base →
      walkLabel M cycle 0 1 = 0 → walkLabel M cycle 1 0 = 0 →
      walkLabel M cycle 0 0 = walkLabel M cycle 1 1 → w base = ⊤)
    {y : V → ℝ≥0∞} {vertex : V}
    (hvertex : IsSupportedTop G M lower y vertex ∨ IsWeaklySupportedTop G M lower y vertex) :
    (ofMobius G M).ennrealExtension.activatedFixedPoint (ofMobius G M) lower vertex = ⊤ := by
  obtain ⟨start, ⟨walk, hwalk⟩, hsource⟩ : ∃ start, TopReaches G M y start vertex ∧
      (lower start = ⊤ ∨ ∃ cycle : G.Walk start start, 0 < cycle.length ∧
        (∀ edge ∈ cycle.edges, IsTopEdge G M y edge) ∧
          walkLabel M cycle 1 1 ≤ walkLabel M cycle 0 0) := by
    rcases hvertex with ⟨-, start, hstart, hlower | ⟨cycle, hlen, hcycle, hgt⟩⟩ |
        ⟨-, -, start, hstart, cycle, hlen, hcycle, heq⟩
    · exact ⟨start, hstart, Or.inl hlower⟩
    · exact ⟨start, hstart, Or.inr ⟨cycle, hlen, hcycle, hgt.le⟩⟩
    · exact ⟨start, hstart, Or.inr ⟨cycle, hlen, hcycle, heq.ge⟩⟩
  refine activatedFixedPoint_eq_top_of_walk hM lower walk
    (fun edge hedge => ⟨(hwalk edge hedge).1, (hwalk edge hedge).2.1⟩) ?_
  rcases hsource with hlower | ⟨cycle, hlen, hcycle, hslope⟩
  · refine top_le_iff.1 ((top_le_iff.2 hlower).trans ?_)
    exact (le_leastLaxMajorant lower start).trans
      (leastLaxMajorant_le_activatedFixedPoint lower start)
  · exact activatedFixedPoint_eq_top_of_cycle hM hray cycle hlen
      (fun edge hedge => ⟨(hcycle edge hedge).1, (hcycle edge hedge).2.1⟩) hslope

/-- **Generation.**  For the extension to `[0, ∞]` of the linear-fractional maps of nonnegative
Möbius matrices, on finitely many vertices and edges, with no fixed point taking a finite value
above the least fixed point at the base of a nonempty tight closed walk with scalar walk label: a
Bellman fixed point whose top values are top values of the activated fixed point lies below the
activated fixed point.  Each raised majorant generating it is a top generator at a top value of
the activated fixed point, or an activation generator. -/
theorem le_activatedFixedPoint_of_forall_eq_top (hM : ∀ edge, IsNonnegMobius (M edge))
    {lower : V → ℝ≥0∞}
    (hray : ∀ w, (ofMobius G M).ennrealExtension.bellman lower w = w →
      ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ edge ∈ cycle.edges, (ofMobius G M).ennrealExtension.IsTightAt w edge) →
      (ofMobius G M).ennrealExtension.leastLaxMajorant lower base < w base →
      walkLabel M cycle 0 1 = 0 → walkLabel M cycle 1 0 = 0 →
      walkLabel M cycle 0 0 = walkLabel M cycle 1 1 → w base = ⊤)
    {y : V → ℝ≥0∞} (hy : (ofMobius G M).ennrealExtension.bellman lower y = y)
    (htop : ∀ vertex, y vertex = ⊤ →
      (ofMobius G M).ennrealExtension.activatedFixedPoint (ofMobius G M) lower vertex = ⊤) :
    y ≤ (ofMobius G M).ennrealExtension.activatedFixedPoint (ofMobius G M) lower := by
  classical
  set T := (ofMobius G M).ennrealExtension with hTdef
  have hmono : T.IsMonotone := isMonotone_ennrealExtension _
  have hT : IsConcaveOnFinite T (ofMobius G M) :=
    isConcaveOnFinite_ennrealExtension fun edge => (hM edge).isConcaveMonotoneSelfMap
  have hact := hT.bellman_activatedFixedPoint hmono lower
  refine (eq_leastLaxMajorant_sup_iSup hmono hy).le.trans
    (sup_le (leastLaxMajorant_le_activatedFixedPoint lower)
      (iSup₂_le fun base ⟨⟨cycle, hlen, htight⟩, hlt⟩ => ?_))
  rcases hT.walkLabel_trichotomy_of_isTightAt hmono hM (isLaxSection_leastLaxMajorant hmono lower)
      cycle htight hlt with ⟨h01, h10, h00⟩ | hybase | ⟨-, h01, h10, hgap, hval⟩
  · refine leastLaxMajorant_sup_update_le hact.le ?_
    rw [htop base (hray y hy base cycle hlen htight hlt h01 h10 h00)]
    exact le_top
  · refine leastLaxMajorant_sup_update_le hact.le ?_
    rw [htop base hybase]
    exact le_top
  · obtain ⟨s, hs, hslt⟩ := exists_lt_holonomy_of_walkLabel hM cycle h01 h10 hgap
    have hA := (hT.isLeast_activationGenerator hmono lower cycle hlen hs hslt).2
    have hpos : 0 < T.activatedFixedPoint (ofMobius G M) lower base :=
      hA.1.2.trans_le (activationGenerator_le_activatedFixedPoint lower cycle hlen hs hslt base)
    refine leastLaxMajorant_sup_update_le hact.le ?_
    rw [hval]
    exact hT.ofReal_le_of_isLaxSection hmono hM (bellman_le_iff.1 hact.le).2 cycle h01 h10 hpos

/-- **Fixed points not below the activated fixed point.**  Under the hypotheses of
`Maths.Transport.le_activatedFixedPoint_of_forall_eq_top` on the network, a Bellman fixed point
not below the activated fixed point has an unsupported top value at a vertex where the activated
fixed point is finite. -/
theorem exists_isUnsupportedTop_of_not_le_activatedFixedPoint
    (hM : ∀ edge, IsNonnegMobius (M edge)) {lower : V → ℝ≥0∞}
    (hray : ∀ w, (ofMobius G M).ennrealExtension.bellman lower w = w →
      ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ edge ∈ cycle.edges, (ofMobius G M).ennrealExtension.IsTightAt w edge) →
      (ofMobius G M).ennrealExtension.leastLaxMajorant lower base < w base →
      walkLabel M cycle 0 1 = 0 → walkLabel M cycle 1 0 = 0 →
      walkLabel M cycle 0 0 = walkLabel M cycle 1 1 → w base = ⊤)
    {y : V → ℝ≥0∞} (hy : (ofMobius G M).ennrealExtension.bellman lower y = y)
    (hle : ¬y ≤ (ofMobius G M).ennrealExtension.activatedFixedPoint (ofMobius G M) lower) :
    ∃ vertex, (ofMobius G M).ennrealExtension.activatedFixedPoint (ofMobius G M) lower vertex ≠ ⊤ ∧
      IsUnsupportedTop G M lower y vertex := by
  obtain ⟨vertex, hy', hact⟩ : ∃ vertex, y vertex = ⊤ ∧
      (ofMobius G M).ennrealExtension.activatedFixedPoint (ofMobius G M) lower vertex ≠ ⊤ := by
    by_contra hnone
    push Not at hnone
    exact hle (le_activatedFixedPoint_of_forall_eq_top hM hray hy hnone)
  exact ⟨vertex, hact, hy', fun hs => hact (activatedFixedPoint_eq_top_of_isSupportedTop hM hray
    (Or.inl hs)), fun hw => hact (activatedFixedPoint_eq_top_of_isSupportedTop hM hray
    (Or.inr hw))⟩

/-- **Selection among all fixed points.**  For the extension to `[0, ∞]` of the linear-fractional
maps of nonnegative Möbius matrices, on finitely many vertices and edges, with no fixed point
taking a finite value above the least fixed point at the base of a nonempty tight closed walk with
scalar walk label, every Bellman fixed point other than the activated fixed point is not Lyapunov
stable.  Either it is not above the activated fixed point, and it vanishes at the base of a closed
walk whose holonomy rises above the identity; or it lies strictly above the activated fixed point,
and it has an unsupported top value. -/
theorem not_isLyapunovStable_bellman_of_ne_activatedFixedPoint
    (hM : ∀ edge, IsNonnegMobius (M edge)) {lower : V → ℝ≥0∞}
    (hray : ∀ w, (ofMobius G M).ennrealExtension.bellman lower w = w →
      ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ edge ∈ cycle.edges, (ofMobius G M).ennrealExtension.IsTightAt w edge) →
      (ofMobius G M).ennrealExtension.leastLaxMajorant lower base < w base →
      walkLabel M cycle 0 1 = 0 → walkLabel M cycle 1 0 = 0 →
      walkLabel M cycle 0 0 = walkLabel M cycle 1 1 → w base = ⊤)
    {y : V → ℝ≥0∞} (hy : (ofMobius G M).ennrealExtension.bellman lower y = y)
    (hne : y ≠ (ofMobius G M).ennrealExtension.activatedFixedPoint (ofMobius G M) lower) :
    ¬IsLyapunovStable ((ofMobius G M).ennrealExtension.bellman lower) y := by
  have hmono := isMonotone_ennrealExtension (ofMobius G M)
  have hT : IsConcaveOnFinite (ofMobius G M).ennrealExtension (ofMobius G M) :=
    isConcaveOnFinite_ennrealExtension fun edge => (hM edge).isConcaveMonotoneSelfMap
  by_cases hle : (ofMobius G M).ennrealExtension.activatedFixedPoint (ofMobius G M) lower ≤ y
  · obtain ⟨vertex, -, hvertex⟩ := exists_isUnsupportedTop_of_not_le_activatedFixedPoint hM hray hy
      fun h => hne (le_antisymm h hle)
    exact not_isLyapunovStable_bellman_of_isUnsupportedTop hmono hM hT
      (fun edge h => (ennrealExtension_ofMobius_edgeMap_top_eq_top_iff (hM edge)).1 h) hvertex
  · exact hT.not_isLyapunovStable_bellman_of_not_activatedFixedPoint_le hmono hy.le hle

/-- **At most one stable fixed point.**  Under the hypotheses of
`Maths.Transport.not_isLyapunovStable_bellman_of_ne_activatedFixedPoint`, a Lyapunov stable
Bellman fixed point is the activated fixed point. -/
theorem eq_activatedFixedPoint_of_isLyapunovStable (hM : ∀ edge, IsNonnegMobius (M edge))
    {lower : V → ℝ≥0∞}
    (hray : ∀ w, (ofMobius G M).ennrealExtension.bellman lower w = w →
      ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ edge ∈ cycle.edges, (ofMobius G M).ennrealExtension.IsTightAt w edge) →
      (ofMobius G M).ennrealExtension.leastLaxMajorant lower base < w base →
      walkLabel M cycle 0 1 = 0 → walkLabel M cycle 1 0 = 0 →
      walkLabel M cycle 0 0 = walkLabel M cycle 1 1 → w base = ⊤)
    {y : V → ℝ≥0∞} (hy : (ofMobius G M).ennrealExtension.bellman lower y = y)
    (hstable : IsLyapunovStable ((ofMobius G M).ennrealExtension.bellman lower) y) :
    y = (ofMobius G M).ennrealExtension.activatedFixedPoint (ofMobius G M) lower := by
  by_contra hne
  exact not_isLyapunovStable_bellman_of_ne_activatedFixedPoint hM hray hy hne hstable

/-- **The greatest finite fixed point.**  Under the hypotheses of
`Maths.Transport.le_activatedFixedPoint_of_forall_eq_top` on the network, the activated fixed
point is the greatest finite Bellman fixed point exactly when it has no top value. -/
theorem isGreatest_activatedFixedPoint_iff (hM : ∀ edge, IsNonnegMobius (M edge))
    {lower : V → ℝ≥0∞}
    (hray : ∀ w, (ofMobius G M).ennrealExtension.bellman lower w = w →
      ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ edge ∈ cycle.edges, (ofMobius G M).ennrealExtension.IsTightAt w edge) →
      (ofMobius G M).ennrealExtension.leastLaxMajorant lower base < w base →
      walkLabel M cycle 0 1 = 0 → walkLabel M cycle 1 0 = 0 →
      walkLabel M cycle 0 0 = walkLabel M cycle 1 1 → w base = ⊤) :
    IsGreatest {w | (ofMobius G M).ennrealExtension.bellman lower w = w ∧ ∀ vertex, w vertex ≠ ⊤}
        ((ofMobius G M).ennrealExtension.activatedFixedPoint (ofMobius G M) lower) ↔
      ∀ vertex,
        (ofMobius G M).ennrealExtension.activatedFixedPoint (ofMobius G M) lower vertex ≠ ⊤ :=
  ⟨fun h => h.1.2, fun hfin => ⟨⟨IsConcaveOnFinite.bellman_activatedFixedPoint
    (isMonotone_ennrealExtension _)
    (isConcaveOnFinite_ennrealExtension fun edge => (hM edge).isConcaveMonotoneSelfMap) lower,
    hfin⟩, fun _ ⟨hw, hwfin⟩ => le_activatedFixedPoint_of_forall_eq_top hM hray hw
      fun vertex hvertex => absurd hvertex (hwfin vertex)⟩⟩

/-- **An unstable greatest finite fixed point.**  Under the hypotheses of
`Maths.Transport.not_isLyapunovStable_bellman_of_ne_activatedFixedPoint`, if the activated fixed
point has a top value, the greatest finite Bellman fixed point, if any, is not Lyapunov
stable. -/
theorem not_isLyapunovStable_of_isGreatest_of_eq_top (hM : ∀ edge, IsNonnegMobius (M edge))
    {lower : V → ℝ≥0∞}
    (hray : ∀ w, (ofMobius G M).ennrealExtension.bellman lower w = w →
      ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ edge ∈ cycle.edges, (ofMobius G M).ennrealExtension.IsTightAt w edge) →
      (ofMobius G M).ennrealExtension.leastLaxMajorant lower base < w base →
      walkLabel M cycle 0 1 = 0 → walkLabel M cycle 1 0 = 0 →
      walkLabel M cycle 0 0 = walkLabel M cycle 1 1 → w base = ⊤)
    {vertex : V}
    (hvertex : (ofMobius G M).ennrealExtension.activatedFixedPoint (ofMobius G M) lower vertex = ⊤)
    {y : V → ℝ≥0∞}
    (hy : IsGreatest {w | (ofMobius G M).ennrealExtension.bellman lower w = w ∧
      ∀ vertex, w vertex ≠ ⊤} y) :
    ¬IsLyapunovStable ((ofMobius G M).ennrealExtension.bellman lower) y :=
  not_isLyapunovStable_bellman_of_ne_activatedFixedPoint hM hray hy.1.1
    fun h => hy.1.2 vertex (h ▸ hvertex)

/-- **Top values of the activated fixed point.**  For the extension to `[0, ∞]` of the
linear-fractional maps of nonnegative Möbius matrices, on finitely many vertices and edges, every
top value of the activated fixed point is supported or weakly supported.  It is a top value of
the least fixed point or of an activation generator, where it is supported or weakly supported,
and support persists in larger families. -/
theorem isSupportedTop_or_isWeaklySupportedTop_activatedFixedPoint
    (hM : ∀ edge, IsNonnegMobius (M edge)) (lower : V → ℝ≥0∞) {vertex : V}
    (hvertex :
      (ofMobius G M).ennrealExtension.activatedFixedPoint (ofMobius G M) lower vertex = ⊤) :
    IsSupportedTop G M lower
        ((ofMobius G M).ennrealExtension.activatedFixedPoint (ofMobius G M) lower) vertex ∨
      IsWeaklySupportedTop G M lower
        ((ofMobius G M).ennrealExtension.activatedFixedPoint (ofMobius G M) lower) vertex := by
  classical
  have hmono := isMonotone_ennrealExtension (ofMobius G M)
  have hT : IsConcaveOnFinite (ofMobius G M).ennrealExtension (ofMobius G M) :=
    isConcaveOnFinite_ennrealExtension fun edge => (hM edge).isConcaveMonotoneSelfMap
  have htop : ∀ edge, (ofMobius G M).ennrealExtension.edgeMap edge ⊤ = ⊤ →
      M edge 1 0 = 0 ∧ 0 < M edge 0 0 :=
    fun edge h => (ennrealExtension_ofMobius_edgeMap_top_eq_top_iff (hM edge)).1 h
  have hcases : (ofMobius G M).ennrealExtension.leastLaxMajorant lower vertex = ⊤ ∨
      ∃ base, (∃ (cycle : G.Walk base base) (s : ℝ), 0 < cycle.length ∧ 0 < s ∧
        s < (ofMobius G M).holonomy cycle s) ∧
        (ofMobius G M).ennrealExtension.activationGenerator lower base vertex = ⊤ := by
    by_contra hnone
    push Not at hnone
    obtain ⟨hx, hA⟩ := hnone
    refine (lt_top_iff_ne_top.1 ?_) hvertex
    simp only [activatedFixedPoint, iSup_subtype', Pi.sup_apply, iSup_apply]
    refine sup_lt_iff.2 ⟨lt_top_iff_ne_top.2 hx, ?_⟩
    cases isEmpty_or_nonempty {base // ∃ (cycle : G.Walk base base) (s : ℝ),
        0 < cycle.length ∧ 0 < s ∧ s < (ofMobius G M).holonomy cycle s} with
    | inl _ => simp
    | inr _ =>
        obtain ⟨base, hbase⟩ := exists_eq_ciSup_of_finite (f := fun base : {base //
          ∃ (cycle : G.Walk base base) (s : ℝ), 0 < cycle.length ∧ 0 < s ∧
            s < (ofMobius G M).holonomy cycle s} =>
          (ofMobius G M).ennrealExtension.activationGenerator lower base vertex)
        rw [← hbase]
        exact lt_top_iff_ne_top.2 (hA base.1 base.2)
  rcases hcases with hx | ⟨base, ⟨cycle, s, hlen, hs, hlt⟩, hA⟩
  · exact isSupportedTop_or_isWeaklySupportedTop_mono
      (leastLaxMajorant_le_activatedFixedPoint lower)
      (isSupportedTop_or_isWeaklySupportedTop_leastLaxMajorant hmono hM hT htop lower hx)
  · exact isSupportedTop_or_isWeaklySupportedTop_mono
      (activationGenerator_le_activatedFixedPoint lower cycle hlen hs hlt)
      (isSupportedTop_or_isWeaklySupportedTop_activationGenerator hmono hM hT htop lower cycle
        hlen hs hlt hA)

end Mobius

end Transport

end Maths
