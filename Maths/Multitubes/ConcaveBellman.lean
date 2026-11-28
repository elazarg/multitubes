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
is the least lax majorant.

Finiteness of the fixed point is necessary: an edge map may fix `∞` even when its finite part
is a concave map with a positive value at `0`, so `∞` can be a second fixed point.

## Main definitions

* `Maths.Transport.IsConcaveOnFinite`: a transport with fibers `[0, ∞]` agrees on finite values
  with a real transport whose edge maps are concave, nondecreasing self-maps of `[0, ∞)`.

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

end IsConcaveOnFinite

end Transport

end Maths
