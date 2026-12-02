/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.HolonomyGeneration
public import Maths.Recursion.ConcaveCrossing
public import Mathlib.Basic.ENNReal.Real

/-!
# Uniqueness of Bellman fixed points for concave transports

Consider a transport with fibers `[0, ∞]` and monotone edge maps whose restrictions to finite
values are concave, nondecreasing self-maps of `[0, ∞)`.  The Bellman operator then couples
concave maps by maxima, and its finite fixed points are governed by the holonomies of closed
walks, which on finite values are again concave and nondecreasing.

Fixed points of a single concave map `g` with `0 < g 0` lie below its nonnegative pre-fixed
points.  Combined with the generation of Bellman fixed points by holonomy fixed points, this
gives the network form of the uniqueness theorems of Krause and Yates: if the real holonomy `h`
of every nonempty closed walk has `0 < h 0`, or has no positive fixed point, then every finite
fixed point of the Bellman operator lies below every pre-fixed point, and so equals the least
lax majorant of the lower data.

When some holonomy has `h 0 = 0` and a positive fixed point, uniqueness can fail: the pre-fixed
point `0` lies below the positive fixed point.  Against pre-fixed points that are positive at
every vertex, the comparison survives as long as no holonomy is the identity on an interval
`[0, p]` with `0 < p`.  In particular, with positive lower data, every finite Bellman fixed point
is the least lax majorant.  Zeros of a lax section propagate: if it vanishes at the base of a
closed walk whose real holonomy has a positive fixed point, then no edge map of the closed walk
vanishes on `[0, ∞)`, and the lax section vanishes at every vertex of the closed walk.  So a
positive fixed point `p` of the real holonomy of a closed walk, when the holonomy is not the
identity on `[0, p]`, lies below the value at the base of every lax section that does not vanish
along the whole closed walk.

Finiteness of the fixed point is necessary: an edge map may fix `∞` even when its finite part
is a concave map with a positive value at `0`, so `∞` can be a second fixed point.

Every real transport with concave, nondecreasing self-maps of `[0, ∞)` as edge maps is the finite
part of a monotone transport on `[0, ∞]`, its extension sending `∞` to the limit at infinity.
For edge maps that are linear-fractional maps of nonnegative Möbius matrices, the real holonomy
of a closed walk is, on `[0, ∞)`, the linear-fractional map of its cycle label, the ordered
product of the edge matrices, and the hypotheses of the uniqueness theorems become conditions on
the entries of these products.

## Main definitions

* `Maths.Transport.IsConcaveOnFinite`: a transport with fibers `[0, ∞]` agrees on finite values
  with a real transport whose edge maps are concave, nondecreasing self-maps of `[0, ∞)`.
* `Maths.Transport.ennrealExtension`: the extension of a transport with real fibers to fibers
  `[0, ∞]`.
* `Maths.Transport.ofMobius`: the transport with real fibers whose edge maps are the
  linear-fractional maps of a labelling by `2 × 2` matrices.

## Main results

* `Maths.Transport.IsConcaveOnFinite.isConcaveMonotoneSelfMap_walkMap` and
  `Maths.Transport.IsConcaveOnFinite.walkMap_ofReal`: walk maps are again concave and
  nondecreasing on finite values, and agree there with the real walk maps.
* `Maths.Transport.IsConcaveOnFinite.le_of_bellman_eq_of_bellman_le_of_real`: a finite Bellman
  fixed point lies below a pre-fixed point when the real holonomies compare the two values at
  every base.
* `Maths.Transport.IsConcaveOnFinite.le_of_bellman_eq_of_bellman_le`,
  `Maths.Transport.IsConcaveOnFinite.eq_leastLaxMajorant_of_bellman_eq`, and
  `Maths.Transport.IsConcaveOnFinite.eq_of_bellman_eq`: **uniqueness** of finite Bellman fixed
  points when every real holonomy `h` has `0 < h 0` or no positive fixed point.
* `Maths.Transport.IsConcaveOnFinite.le_of_bellman_eq_of_bellman_le_of_pos`,
  `Maths.Transport.IsConcaveOnFinite.eq_leastLaxMajorant_of_bellman_eq_of_pos`, and
  `Maths.Transport.IsConcaveOnFinite.eq_of_bellman_eq_of_pos`: the comparison with positive
  pre-fixed points, and uniqueness for positive lower data, when no real holonomy is the
  identity on an interval `[0, p]` with `0 < p`.
* `Maths.Transport.IsConcaveOnFinite.walkMap_eq_walkMap_zero_of_mem_edges` and
  `Maths.Transport.IsConcaveOnFinite.source_eq_zero_of_holonomy_eq`: a lax section vanishing at
  the base of a closed walk whose real holonomy has a positive fixed point vanishes along it.
* `Maths.Transport.IsConcaveOnFinite.ofReal_le_or_forall_source_eq_zero`: the comparison of a
  positive holonomy fixed point with a lax section at one base.

* `Maths.Transport.isMonotone_ennrealExtension` and
  `Maths.Transport.isConcaveOnFinite_ennrealExtension`: the extension to `[0, ∞]` is monotone,
  and is concave on finite values when the real edge maps are.
* `Maths.Transport.isNonnegMobius_walkLabel`, `Maths.Transport.walkMap_ofMobius`,
  `Maths.Transport.holonomy_ofMobius`, and `Maths.Transport.isConcaveOnFinite_ofMobius`: walk
  maps of Möbius transports are the linear-fractional maps of the walk labels.
* `Maths.Transport.IsConcaveOnFinite.eq_leastLaxMajorant_of_bellman_eq_of_mobius` and
  `Maths.Transport.IsConcaveOnFinite.eq_leastLaxMajorant_of_bellman_eq_of_pos_of_mobius`:
  **uniqueness for Möbius networks**, with the hypotheses on the entries of cycle labels.

## Implementation notes

The finite parts of the edge maps are recorded as a second transport with real fibers, so that
real walk maps and holonomies are available from the walk calculus.  Only the values of the
real edge maps on `[0, ∞)` matter.  Neither the vertex type nor the lower data need be finite;
finiteness of the edge type enters through holonomy generation.

## References

* U. Krause, *Concave Perron–Frobenius theory and applications*, Nonlinear Anal. 47 (2001),
  1457-1466.
* R. D. Yates, *A framework for uplink power control in cellular radio systems*, IEEE J. Sel.
  Areas Commun. 13 (1995), 1341-1347.

## Tags

Bellman operator, fixed point, uniqueness of fixed points, concave map, standard interference
function, concave Perron–Frobenius, max-coupled network, holonomy, Möbius transformation,
Riccati equation, Beverton–Holt
-/

@[expose] public section

noncomputable section

namespace Maths

universe uV uE

variable {V : Type uV} {E : Type uE}

namespace Transport

open Set ConcaveCrossing
open scoped ENNReal

variable {G : EdgeGraph V E}

/-- A transport with fibers `[0, ∞]` is concave on finite values, relative to a transport `R`
with real fibers, when every edge map of `R` is a concave, nondecreasing self-map of `[0, ∞)`
and every edge map of `T` agrees with it on finite values. -/
structure IsConcaveOnFinite (T : Transport G fun _ : V => ℝ≥0∞)
    (R : Transport G fun _ : V => ℝ) : Prop where
  /-- Every real edge map is a concave, nondecreasing self-map of `[0, ∞)`. -/
  isConcaveMonotoneSelfMap : ∀ edge, IsConcaveMonotoneSelfMap (R.edgeMap edge)
  /-- On finite values the edge maps agree with the real edge maps. -/
  edgeMap_ofReal : ∀ edge {x : ℝ}, 0 ≤ x →
    T.edgeMap edge (ENNReal.ofReal x) = ENNReal.ofReal (R.edgeMap edge x)

/-! ### The extension to `[0, ∞]` -/

/-- The extension of a transport with real fibers to fibers `[0, ∞]`: the edge map at `x` is the
join of the real edge map over the nonnegative reals at most `x`.  For edge maps nondecreasing
on `[0, ∞)` it agrees with the real edge map on finite values
(`Maths.Transport.ennrealExtension_edgeMap_ofReal`), and its value at `∞` is the limit of the
real edge map at infinity. -/
def ennrealExtension (R : Transport G fun _ : V => ℝ) : Transport G fun _ : V => ℝ≥0∞ where
  edgeMap edge x :=
    ⨆ (y : ℝ) (_ : 0 ≤ y) (_ : ENNReal.ofReal y ≤ x), ENNReal.ofReal (R.edgeMap edge y)

/-- The extension to `[0, ∞]` has monotone edge maps. -/
theorem isMonotone_ennrealExtension (R : Transport G fun _ : V => ℝ) :
    R.ennrealExtension.IsMonotone := fun _ _ _ hxx' =>
  iSup₂_mono fun _ _ => iSup_mono' fun hle => ⟨hle.trans hxx', le_rfl⟩

/-- On finite values the extension to `[0, ∞]` of an edge map nondecreasing on `[0, ∞)` is that
edge map. -/
theorem ennrealExtension_edgeMap_ofReal {R : Transport G fun _ : V => ℝ} {edge : E}
    (hR : MonotoneOn (R.edgeMap edge) (Ici 0)) {x : ℝ} (hx : 0 ≤ x) :
    R.ennrealExtension.edgeMap edge (ENNReal.ofReal x) = ENNReal.ofReal (R.edgeMap edge x) := by
  refine le_antisymm (iSup₂_le fun y hy => iSup_le fun hyx => ?_)
    (le_iSup₂_of_le x hx (le_iSup_of_le le_rfl le_rfl))
  exact ENNReal.ofReal_le_ofReal (hR hy hx ((ENNReal.ofReal_le_ofReal_iff hx).1 hyx))

/-- A transport with real fibers whose edge maps are concave, nondecreasing self-maps of
`[0, ∞)` is the finite part of its extension to `[0, ∞]`. -/
theorem isConcaveOnFinite_ennrealExtension {R : Transport G fun _ : V => ℝ}
    (hR : ∀ edge, IsConcaveMonotoneSelfMap (R.edgeMap edge)) :
    IsConcaveOnFinite R.ennrealExtension R :=
  ⟨hR, fun edge _ hx => ennrealExtension_edgeMap_ofReal (hR edge).monotoneOn hx⟩

/-! ### Möbius transports -/

/-- The transport with real fibers whose edge maps are the linear-fractional maps of a labelling
by `2 × 2` matrices. -/
def ofMobius (G : EdgeGraph V E) (M : E → Matrix (Fin 2) (Fin 2) ℝ) :
    Transport G fun _ : V => ℝ :=
  ofEdgeAct G ℝ fun edge => mobius (M edge)

variable {M : E → Matrix (Fin 2) (Fin 2) ℝ}

@[simp] theorem ofMobius_edgeMap (edge : E) : (ofMobius G M).edgeMap edge = mobius (M edge) :=
  rfl

/-- Walk labels of a labelling by nonnegative Möbius matrices are nonnegative Möbius matrices. -/
theorem isNonnegMobius_walkLabel (hM : ∀ edge, IsNonnegMobius (M edge)) {start finish : V}
    (walk : G.Walk start finish) : IsNonnegMobius (walkLabel M walk) := by
  induction walk with
  | nil => exact IsNonnegMobius.one
  | concat edge walk ih => exact (hM edge).mul ih

/-- **Walk maps of Möbius transports.**  For a labelling by nonnegative Möbius matrices, the walk
map on `[0, ∞)` is the linear-fractional map of the walk label, the product of the edge matrices
with the last edge leftmost. -/
theorem walkMap_ofMobius (hM : ∀ edge, IsNonnegMobius (M edge)) {start finish : V}
    (walk : G.Walk start finish) {x : ℝ} (hx : 0 ≤ x) :
    (ofMobius G M).walkMap walk x = mobius (walkLabel M walk) x := by
  induction walk with
  | nil => simp
  | concat edge walk ih =>
      rw [walkMap_concat, ih, walkLabel_concat, ofMobius_edgeMap,
        mobius_mul _ _ ((isNonnegMobius_walkLabel hM walk).denom_pos hx).ne']

/-- For a labelling by nonnegative Möbius matrices, the holonomy of a closed walk on `[0, ∞)` is
the linear-fractional map of its cycle label. -/
theorem holonomy_ofMobius (hM : ∀ edge, IsNonnegMobius (M edge)) {base : V}
    (cycle : G.Walk base base) {x : ℝ} (hx : 0 ≤ x) :
    (ofMobius G M).holonomy cycle x = mobius (walkLabel M cycle) x :=
  walkMap_ofMobius hM cycle hx

/-- A transport with fibers `[0, ∞]` agreeing on finite values with the linear-fractional maps of
nonnegative Möbius matrices is concave on finite values. -/
theorem isConcaveOnFinite_ofMobius {T : Transport G fun _ : V => ℝ≥0∞}
    (hM : ∀ edge, IsNonnegMobius (M edge))
    (hT : ∀ edge {x : ℝ}, 0 ≤ x →
      T.edgeMap edge (ENNReal.ofReal x) = ENNReal.ofReal (mobius (M edge) x)) :
    IsConcaveOnFinite T (ofMobius G M) :=
  ⟨fun edge => (hM edge).isConcaveMonotoneSelfMap, hT⟩

namespace IsConcaveOnFinite

variable {T : Transport G fun _ : V => ℝ≥0∞} {R : Transport G fun _ : V => ℝ}

/-- Real walk maps are concave, nondecreasing self-maps of `[0, ∞)`. -/
theorem isConcaveMonotoneSelfMap_walkMap (hT : IsConcaveOnFinite T R) {start finish : V}
    (walk : G.Walk start finish) : IsConcaveMonotoneSelfMap (R.walkMap walk) := by
  induction walk with
  | nil => exact IsConcaveMonotoneSelfMap.id
  | concat edge walk ih => exact (hT.isConcaveMonotoneSelfMap edge).comp ih

/-- On finite values the walk maps agree with the real walk maps. -/
theorem walkMap_ofReal (hT : IsConcaveOnFinite T R) {start finish : V}
    (walk : G.Walk start finish) {x : ℝ} (hx : 0 ≤ x) :
    T.walkMap walk (ENNReal.ofReal x) = ENNReal.ofReal (R.walkMap walk x) := by
  induction walk with
  | nil => rfl
  | concat edge walk ih =>
      rw [walkMap_concat, walkMap_concat, ih,
        hT.edgeMap_ofReal edge ((hT.isConcaveMonotoneSelfMap_walkMap walk).mapsTo hx)]

/-- **Comparison through real holonomies.**  Let `y` be a finite fixed point and `z` a
pre-fixed point of the Bellman operator.  Suppose that for every nonempty closed walk, every
nonnegative fixed point `p` of its real holonomy lies below every nonnegative pre-fixed point
`q` that is the value of `z` at its base.  Then `y ≤ z`. -/
theorem le_of_bellman_eq_of_bellman_le_of_real [Finite E] (hmono : T.IsMonotone)
    (hT : IsConcaveOnFinite T R) {lower y z : ∀ _ : V, ℝ≥0∞} (hy : T.bellman lower y = y)
    (hyfin : ∀ vertex, y vertex ≠ ∞) (hz : T.bellman lower z ≤ z)
    (hreal : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length → ∀ p q : ℝ,
      0 ≤ p → 0 ≤ q → R.holonomy cycle p = p → R.holonomy cycle q ≤ q →
        ENNReal.ofReal q = z base → p ≤ q) :
    y ≤ z := by
  refine le_of_bellman_eq_of_bellman_le_of_holonomy hmono hy hz
    fun base cycle hpos hfixed hpre => ?_
  rcases eq_or_ne (z base) ∞ with hztop | hztop
  · rw [hztop]
    exact le_top
  have hyb := ENNReal.ofReal_toReal (hyfin base)
  have hzb := ENNReal.ofReal_toReal hztop
  have hp : 0 ≤ (y base).toReal := ENNReal.toReal_nonneg
  have hq : 0 ≤ (z base).toReal := ENNReal.toReal_nonneg
  have hcycle := hT.isConcaveMonotoneSelfMap_walkMap cycle
  rw [← hyb, holonomy, hT.walkMap_ofReal cycle hp] at hfixed
  rw [← hzb, holonomy, hT.walkMap_ofReal cycle hq] at hpre
  have hfixed' : R.holonomy cycle (y base).toReal = (y base).toReal :=
    le_antisymm ((ENNReal.ofReal_le_ofReal_iff hp).1 hfixed.le)
      ((ENNReal.ofReal_le_ofReal_iff (hcycle.mapsTo hp)).1 hfixed.ge)
  have hpre' : R.holonomy cycle (z base).toReal ≤ (z base).toReal :=
    (ENNReal.ofReal_le_ofReal_iff hq).1 hpre
  rw [← hyb, ← hzb]
  exact ENNReal.ofReal_le_ofReal (hreal base cycle hpos _ _ hp hq hfixed' hpre' hzb)

/-- **Comparison for concave transports.**  If the real holonomy `h` of every nonempty closed
walk has `0 < h 0`, or has no positive fixed point, then every finite fixed point of the
Bellman operator lies below every pre-fixed point. -/
theorem le_of_bellman_eq_of_bellman_le [Finite E] (hmono : T.IsMonotone)
    (hT : IsConcaveOnFinite T R)
    (hcycle : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      0 < R.holonomy cycle 0 ∨ ∀ p : ℝ, 0 < p → R.holonomy cycle p ≠ p)
    {lower y z : ∀ _ : V, ℝ≥0∞} (hy : T.bellman lower y = y) (hyfin : ∀ vertex, y vertex ≠ ∞)
    (hz : T.bellman lower z ≤ z) : y ≤ z := by
  refine hT.le_of_bellman_eq_of_bellman_le_of_real hmono hy hyfin hz
    fun base cycle hpos p q hp hq hfixed hpre _ => ?_
  rcases hcycle base cycle hpos with h0 | hnone
  · exact le_of_le_apply_of_apply_le (hT.isConcaveMonotoneSelfMap_walkMap cycle).concaveOn h0
      hfixed.ge hq hpre
  · rcases hp.eq_or_lt with rfl | hp
    · exact hq
    · exact absurd hfixed (hnone p hp)

/-- **Uniqueness of finite Bellman fixed points for concave transports.**  If the real holonomy
`h` of every nonempty closed walk has `0 < h 0`, or has no positive fixed point, then every
finite fixed point of the Bellman operator is the least lax majorant of the lower data.  This
is the form of the uniqueness theorems of Krause and Yates for concave maps coupled by
maxima. -/
theorem eq_leastLaxMajorant_of_bellman_eq [Finite E] (hmono : T.IsMonotone)
    (hT : IsConcaveOnFinite T R)
    (hcycle : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      0 < R.holonomy cycle 0 ∨ ∀ p : ℝ, 0 < p → R.holonomy cycle p ≠ p)
    {lower y : ∀ _ : V, ℝ≥0∞} (hy : T.bellman lower y = y) (hyfin : ∀ vertex, y vertex ≠ ∞) :
    y = T.leastLaxMajorant lower := by
  obtain ⟨hlower, hlax⟩ := bellman_le_iff.1 hy.le
  exact le_antisymm
    (hT.le_of_bellman_eq_of_bellman_le hmono hcycle hy hyfin
      (bellman_leastLaxMajorant hmono lower).le)
    (leastLaxMajorant_le hlower hlax)

/-- Under the hypotheses of `Maths.Transport.IsConcaveOnFinite.eq_leastLaxMajorant_of_bellman_eq`,
two finite fixed points of the Bellman operator coincide. -/
theorem eq_of_bellman_eq [Finite E] (hmono : T.IsMonotone) (hT : IsConcaveOnFinite T R)
    (hcycle : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      0 < R.holonomy cycle 0 ∨ ∀ p : ℝ, 0 < p → R.holonomy cycle p ≠ p)
    {lower y w : ∀ _ : V, ℝ≥0∞} (hy : T.bellman lower y = y) (hyfin : ∀ vertex, y vertex ≠ ∞)
    (hw : T.bellman lower w = w) (hwfin : ∀ vertex, w vertex ≠ ∞) : y = w :=
  (hT.eq_leastLaxMajorant_of_bellman_eq hmono hcycle hy hyfin).trans
    (hT.eq_leastLaxMajorant_of_bellman_eq hmono hcycle hw hwfin).symm

/-- **Comparison with positive pre-fixed points.**  If no real holonomy of a nonempty closed
walk is the identity on an interval `[0, p]` with `0 < p`, then every finite fixed point of the
Bellman operator lies below every pre-fixed point that is positive at every vertex.  Holonomies
with `h 0 = 0` are allowed. -/
theorem le_of_bellman_eq_of_bellman_le_of_pos [Finite E] (hmono : T.IsMonotone)
    (hT : IsConcaveOnFinite T R)
    (hcycle : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      ∀ p : ℝ, 0 < p → ¬EqOn (R.holonomy cycle) id (Icc 0 p))
    {lower y z : ∀ _ : V, ℝ≥0∞} (hy : T.bellman lower y = y) (hyfin : ∀ vertex, y vertex ≠ ∞)
    (hz : T.bellman lower z ≤ z) (hzpos : ∀ vertex, z vertex ≠ 0) : y ≤ z := by
  refine hT.le_of_bellman_eq_of_bellman_le_of_real hmono hy hyfin hz
    fun base cycle hpos p q hp _ hfixed hpre hzq => ?_
  have hq : 0 < q := not_le.1 fun hle => hzpos base (hzq ▸ ENNReal.ofReal_eq_zero.2 hle)
  rcases hp.eq_or_lt with rfl | hp
  · exact hq.le
  have hcycle' := hT.isConcaveMonotoneSelfMap_walkMap cycle
  exact le_of_le_apply_of_apply_le_of_not_eqOn hcycle'.concaveOn
    (hcycle'.mapsTo (mem_Ici.2 le_rfl)) hfixed.ge hq hpre (hcycle base cycle hpos p hp)

/-- **Uniqueness for positive lower data.**  If the lower data is positive at every vertex and
no real holonomy of a nonempty closed walk is the identity on an interval `[0, p]` with
`0 < p`, then every finite fixed point of the Bellman operator is the least lax majorant of the
lower data. -/
theorem eq_leastLaxMajorant_of_bellman_eq_of_pos [Finite E] (hmono : T.IsMonotone)
    (hT : IsConcaveOnFinite T R)
    (hcycle : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      ∀ p : ℝ, 0 < p → ¬EqOn (R.holonomy cycle) id (Icc 0 p))
    {lower y : ∀ _ : V, ℝ≥0∞} (hlowerpos : ∀ vertex, lower vertex ≠ 0)
    (hy : T.bellman lower y = y) (hyfin : ∀ vertex, y vertex ≠ ∞) :
    y = T.leastLaxMajorant lower := by
  obtain ⟨hlower, hlax⟩ := bellman_le_iff.1 hy.le
  refine le_antisymm (hT.le_of_bellman_eq_of_bellman_le_of_pos hmono hcycle hy hyfin
    (bellman_leastLaxMajorant hmono lower).le fun vertex => ?_) (leastLaxMajorant_le hlower hlax)
  exact (pos_iff_ne_zero.2 (hlowerpos vertex)).trans_le (le_leastLaxMajorant lower vertex) |>.ne'

/-- Under the hypotheses of
`Maths.Transport.IsConcaveOnFinite.eq_leastLaxMajorant_of_bellman_eq_of_pos`, two finite fixed
points of the Bellman operator coincide. -/
theorem eq_of_bellman_eq_of_pos [Finite E] (hmono : T.IsMonotone) (hT : IsConcaveOnFinite T R)
    (hcycle : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      ∀ p : ℝ, 0 < p → ¬EqOn (R.holonomy cycle) id (Icc 0 p))
    {lower y w : ∀ _ : V, ℝ≥0∞} (hlowerpos : ∀ vertex, lower vertex ≠ 0)
    (hy : T.bellman lower y = y) (hyfin : ∀ vertex, y vertex ≠ ∞)
    (hw : T.bellman lower w = w) (hwfin : ∀ vertex, w vertex ≠ ∞) : y = w :=
  (hT.eq_leastLaxMajorant_of_bellman_eq_of_pos hmono hcycle hlowerpos hy hyfin).trans
    (hT.eq_leastLaxMajorant_of_bellman_eq_of_pos hmono hcycle hlowerpos hw hwfin).symm

/-! ### Propagation of zeros along closed walks -/

/-- A walk through an edge whose real edge map vanishes on `[0, ∞)` has a real walk map that is
constant on `[0, ∞)`. -/
theorem walkMap_eq_walkMap_zero_of_mem_edges (hT : IsConcaveOnFinite T R) {start finish : V}
    (walk : G.Walk start finish) {edge : E} (hedge : edge ∈ walk.edges)
    (hzero : ∀ x : ℝ, 0 ≤ x → R.edgeMap edge x = 0) {x : ℝ} (hx : 0 ≤ x) :
    R.walkMap walk x = R.walkMap walk 0 := by
  induction walk with
  | nil => simp at hedge
  | concat e walk ih =>
      rw [EdgeGraph.Walk.edges_concat, List.mem_append, List.mem_singleton] at hedge
      rw [walkMap_concat, walkMap_concat]
      rcases hedge with hedge | rfl
      · rw [ih hedge]
      · have hwalk := hT.isConcaveMonotoneSelfMap_walkMap walk
        rw [hzero _ (hwalk.mapsTo hx), hzero _ (hwalk.mapsTo (mem_Ici.2 le_rfl))]

/-- **Zeros propagate along closed walks.**  Let `z` be a lax section vanishing at the base of a
closed walk whose real holonomy has a positive fixed point.  Then `z` vanishes at every vertex
of the closed walk.  Laxity at the base gives `h 0 = 0`, so no edge map of the closed walk
vanishes on `[0, ∞)`, and a concave edge map not vanishing on `[0, ∞)` is positive at every
positive input. -/
theorem source_eq_zero_of_holonomy_eq (hmono : T.IsMonotone) (hT : IsConcaveOnFinite T R)
    {z : V → ℝ≥0∞} (hz : T.IsLaxSection z) {base : V} (cycle : G.Walk base base)
    (hbase : z base = 0) {p : ℝ} (hp : 0 < p) (hfixed : R.holonomy cycle p = p) :
    ∀ edge ∈ cycle.edges, z (G.source edge) = 0 := by
  have hcycle := hT.isConcaveMonotoneSelfMap_walkMap cycle
  have h0 : R.holonomy cycle 0 = 0 := by
    have hle := hz.holonomy_le hmono cycle
    rw [hbase, ← ENNReal.ofReal_zero, holonomy, hT.walkMap_ofReal cycle le_rfl,
      ENNReal.ofReal_le_ofReal_iff le_rfl] at hle
    exact le_antisymm hle (hcycle.mapsTo (mem_Ici.2 le_rfl))
  have hstep : ∀ edge ∈ cycle.edges, z (G.target edge) = 0 → z (G.source edge) = 0 := by
    intro edge hedge htarget
    by_contra hne
    obtain ⟨r, hr, hlt, hrz⟩ := ENNReal.lt_iff_exists_real_btwn.1 (pos_iff_ne_zero.2 hne)
    have hr0 : 0 < r := ENNReal.ofReal_pos.1 hlt
    have hle : T.edgeMap edge (ENNReal.ofReal r) ≤ 0 :=
      ((hmono edge hrz.le).trans (hz edge)).trans htarget.le
    rw [hT.edgeMap_ofReal edge hr, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    have hedgeMap := hT.isConcaveMonotoneSelfMap edge
    have hvanish : ∀ x : ℝ, 0 ≤ x → R.edgeMap edge x = 0 := fun x hx =>
      eq_zero_of_apply_eq_zero hedgeMap hr0 (le_antisymm hle (hedgeMap.mapsTo hr)) hx
    have hconst := hT.walkMap_eq_walkMap_zero_of_mem_edges cycle hedge hvanish hp.le
    change R.holonomy cycle p = R.holonomy cycle 0 at hconst
    rw [hfixed, h0] at hconst
    exact hp.ne' hconst
  obtain ⟨-, hzeros⟩ :=
    cycle.forall_mem_edges_of_finish (P := fun vertex => z vertex = 0) hstep hbase
  exact fun edge hedge => (hzeros edge hedge).1

/-- **Comparison at one base.**  Let `z` be a lax section and `p` a positive fixed point of the
real holonomy `h` of a closed walk, with `h` not the identity on `[0, p]`.  Then `p` lies below
the value of `z` at the base, or `z` vanishes at every vertex of the closed walk. -/
theorem ofReal_le_or_forall_source_eq_zero (hmono : T.IsMonotone) (hT : IsConcaveOnFinite T R)
    {z : V → ℝ≥0∞} (hz : T.IsLaxSection z) {base : V} (cycle : G.Walk base base) {p : ℝ}
    (hp : 0 < p) (hfixed : R.holonomy cycle p = p)
    (hid : ¬EqOn (R.holonomy cycle) id (Icc 0 p)) :
    ENNReal.ofReal p ≤ z base ∨ ∀ edge ∈ cycle.edges, z (G.source edge) = 0 := by
  rcases eq_or_ne (z base) 0 with hzero | hzero
  · exact Or.inr (hT.source_eq_zero_of_holonomy_eq hmono hz cycle hzero hp hfixed)
  refine Or.inl ?_
  rcases eq_or_ne (z base) ⊤ with htop | htop
  · rw [htop]
    exact le_top
  have hcycle := hT.isConcaveMonotoneSelfMap_walkMap cycle
  have hq : 0 < (z base).toReal := ENNReal.toReal_pos hzero htop
  have hpre : R.holonomy cycle (z base).toReal ≤ (z base).toReal := by
    have hle := hz.holonomy_le hmono cycle
    rw [← ENNReal.ofReal_toReal htop, holonomy, hT.walkMap_ofReal cycle hq.le,
      ENNReal.ofReal_le_ofReal_iff hq.le] at hle
    exact hle
  rw [← ENNReal.ofReal_toReal htop]
  exact ENNReal.ofReal_le_ofReal (le_of_le_apply_of_apply_le_of_not_eqOn hcycle.concaveOn
    (hcycle.mapsTo (mem_Ici.2 le_rfl)) hfixed.ge hq hpre hid)

/-! ### Möbius networks -/

/-- **Uniqueness for Möbius networks.**  Let the edge maps be, on finite values, the
linear-fractional maps of nonnegative Möbius matrices, and suppose the cycle label `P` of every
nonempty closed walk has `P 0 1 > 0`, or else has `P 0 0 ≠ P 1 1` when `P 1 0 = 0` and
`P 0 0 ≤ P 1 1` when `P 1 0 > 0`.  Then every finite fixed point of the Bellman operator is the
least lax majorant of the lower data.  Closed walk by closed walk, the condition on `P` is
equivalent to the hypothesis of
`Maths.Transport.IsConcaveOnFinite.eq_leastLaxMajorant_of_bellman_eq` on the real holonomy. -/
theorem eq_leastLaxMajorant_of_bellman_eq_of_mobius [Finite E] (hmono : T.IsMonotone)
    (hM : ∀ edge, IsNonnegMobius (M edge)) (hT : IsConcaveOnFinite T (ofMobius G M))
    (hcycle : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      0 < walkLabel M cycle 0 1 ∨
        (walkLabel M cycle 1 0 = 0 → walkLabel M cycle 0 0 ≠ walkLabel M cycle 1 1) ∧
          (0 < walkLabel M cycle 1 0 → walkLabel M cycle 0 0 ≤ walkLabel M cycle 1 1))
    {lower y : ∀ _ : V, ℝ≥0∞} (hy : T.bellman lower y = y) (hyfin : ∀ vertex, y vertex ≠ ∞) :
    y = T.leastLaxMajorant lower := by
  refine hT.eq_leastLaxMajorant_of_bellman_eq hmono (fun base cycle hpos => ?_) hy hyfin
  have hP := isNonnegMobius_walkLabel hM cycle
  rw [holonomy_ofMobius hM cycle le_rfl]
  rcases hP.nonneg_01.lt_or_eq with h01 | h01
  · exact Or.inl (hP.mobius_zero_pos_iff.2 h01)
  refine Or.inr fun p hp => ?_
  rw [holonomy_ofMobius hM cycle hp.le]
  refine (hP.forall_pos_mobius_ne_iff h01.symm).2 ?_ p hp
  exact (hcycle base cycle hpos).resolve_left h01.not_lt

/-- **Uniqueness for Möbius networks with positive lower data.**  Let the edge maps be, on finite
values, the linear-fractional maps of nonnegative Möbius matrices, let the lower data be positive
at every vertex, and suppose no nonempty closed walk has a positive multiple of the identity
matrix as cycle label.  Then every finite fixed point of the Bellman operator is the least lax
majorant of the lower data. -/
theorem eq_leastLaxMajorant_of_bellman_eq_of_pos_of_mobius [Finite E] (hmono : T.IsMonotone)
    (hM : ∀ edge, IsNonnegMobius (M edge)) (hT : IsConcaveOnFinite T (ofMobius G M))
    (hcycle : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      ¬(walkLabel M cycle 0 1 = 0 ∧ walkLabel M cycle 1 0 = 0 ∧
        walkLabel M cycle 0 0 = walkLabel M cycle 1 1))
    {lower y : ∀ _ : V, ℝ≥0∞} (hlowerpos : ∀ vertex, lower vertex ≠ 0)
    (hy : T.bellman lower y = y) (hyfin : ∀ vertex, y vertex ≠ ∞) :
    y = T.leastLaxMajorant lower := by
  refine hT.eq_leastLaxMajorant_of_bellman_eq_of_pos hmono (fun base cycle hpos p hp hid => ?_)
    hlowerpos hy hyfin
  refine hcycle base cycle hpos (((isNonnegMobius_walkLabel hM cycle).eqOn_id_Icc_iff hp).1 ?_)
  exact fun x hx => (holonomy_ofMobius hM cycle hx.1).symm.trans (hid hx)

end IsConcaveOnFinite

end Transport

end Maths
