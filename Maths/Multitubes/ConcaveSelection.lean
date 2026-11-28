/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.LassoFormula

/-!
# Selection of the greatest finite fixed point of a concave network

Let `T` be a monotone transport with fibers `[0, ∞]`, concave on finite values, with finitely
many edges.  Its Bellman operator can have many finite fixed points.  This file singles out the
greatest one by a condition on its zero set, for arbitrary concave edge maps.

Let `w` be a finite Bellman fixed point and `y` a Bellman pre-fixed point.  By holonomy
generation it suffices to compare `w` and `y` at the bases of closed walks tight at `w`.  At
such a base `b`, with real holonomy `h`, the value `p = w b` is a fixed point of `h` and the
value `q = y b` a pre-fixed point.  If `q > 0`, then `p ≤ q` unless `h` is the identity on
`[0, p]`.  If `q = 0 < p`, then `h 0 = 0`, so no edge map of the closed walk vanishes on
`[0, ∞)`; walking backwards along the closed walk, laxity of `y` and concavity then force `y`
to vanish at every vertex of it
(`Maths.Transport.IsConcaveOnFinite.ofReal_le_or_forall_source_eq_zero`).  Hence `w ≤ y`,
provided no tight closed walk at `w` whose base value exceeds the least fixed point has a real
holonomy that is the identity below that value, and every closed walk inside the zero set of `y`
has a real holonomy that is the identity below each of its positive fixed points.  So a finite
fixed point satisfying the second condition for itself is the greatest finite fixed point, and
there is at most one such.  The comparison contains
`Maths.Transport.IsConcaveOnFinite.le_of_bellman_eq_of_bellman_le`, for holonomies positive at
`0` or without positive fixed points, where no closed walk inside the zero set of a lax section
has a positive holonomy fixed point;
`Maths.Transport.IsConcaveOnFinite.le_of_bellman_eq_of_bellman_le_of_pos`, for pre-fixed points
positive at every vertex, whose zero set is empty; and, for nonnegative Möbius matrices,
`Maths.Transport.IsConcaveOnFinite.le_of_bellman_eq_of_bellman_le_of_zeroSet`, where a zero-set
closed walk of a lax section has edge matrices with upper right entry `0`, so that a positive
fixed point of its holonomy forces a walk label `P` with `P 0 0 > P 1 1` when `P 1 0 > 0`, and a
scalar walk label when `P 1 0 = 0`.  The same comparison along simple cycles gives the lasso
formula for a finite fixed point without simple cycles in its zero set whose holonomies have a
positive fixed point (`Maths.Transport.IsConcaveOnFinite.isGreatest_lassoValues_of_holonomy_ne`).

The condition on tight closed walks can be checked on multipliers: at a positive fixed point of a
map concave on `[0, ∞)` and nonnegative at `0`, a left derivative equals `1` exactly when the map
is the identity below the fixed point (`Maths.ConcaveCrossing.hasDerivWithinAt_Iio_eq_one_iff`).
A multiplier below `1` at the value of a tight closed walk therefore excludes the identity there.

## Main results

* `Maths.Transport.IsConcaveOnFinite.le_of_bellman_eq_of_bellman_le_of_eqOn_id`: **comparison
  through zero sets** for concave transports.
* `Maths.Transport.IsConcaveOnFinite.isGreatest_of_eqOn_id` and
  `Maths.Transport.IsConcaveOnFinite.eq_of_eqOn_id`: **selection**, a finite fixed point
  satisfying the zero-set condition is the greatest finite fixed point, and there is at most one.
* `Maths.Transport.IsConcaveOnFinite.le_of_bellman_eq_of_bellman_le_of_holonomy_ne` and
  `Maths.Transport.IsConcaveOnFinite.isGreatest_of_holonomy_ne`: the same under conditions on
  all closed walks, with zero-set closed walks having no positive holonomy fixed point.

## Implementation notes

Both conditions of the comparison are needed.  On a loop with the identity map and lower data
`0`, every constant is a fixed point, and `0` satisfies the zero-set condition; the condition on
tight closed walks excludes this.  On a loop with the map `x ↦ 2 x / (1 + x)` and lower data
`0`, both `0` and `1` are fixed points; the zero-set condition fails for `0`.  The condition on
tight closed walks is needed only at bases where the value of `w` exceeds the least fixed point,
and only at that value.

## Tags

Bellman operator, fixed point, greatest fixed point, selection, zero set, concave map,
multiplier, max-coupled network, standard interference function
-/

@[expose] public section

noncomputable section

namespace Maths

universe uV uE

open Set

variable {V : Type uV} {E : Type uE}

namespace Transport

open scoped ENNReal

variable {G : EdgeGraph V E}

namespace IsConcaveOnFinite

variable {T : Transport G fun _ : V => ℝ≥0∞} {R : Transport G fun _ : V => ℝ}

/-! ### Selection -/

/-- **Comparison through zero sets.**  Let `T` be a monotone transport with fibers `[0, ∞]`,
concave on finite values, with finitely many edges.  Let `w` be a finite Bellman fixed point
such that no nonempty closed walk tight at `w`, with value of `w` at its base above the least
fixed point, has a real holonomy that is the identity on `[0, w base]`.  Let `y` be a Bellman
pre-fixed point such that the real holonomy of every nonempty closed walk inside the zero set of
`y` is the identity on `[0, p]` for each of its positive fixed points `p`.  Then `w ≤ y`. -/
theorem le_of_bellman_eq_of_bellman_le_of_eqOn_id [Finite E] (hmono : T.IsMonotone)
    (hT : IsConcaveOnFinite T R) {lower w y : V → ℝ≥0∞} (hw : T.bellman lower w = w)
    (hwfin : ∀ vertex, w vertex ≠ ⊤)
    (hray : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ edge ∈ cycle.edges, T.IsTightAt w edge) → T.leastLaxMajorant lower base < w base →
      ¬EqOn (R.holonomy cycle) id (Icc 0 (w base).toReal))
    (hy : T.bellman lower y ≤ y)
    (hzero : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ edge ∈ cycle.edges, y (G.source edge) = 0) → ∀ p : ℝ, 0 < p →
        R.holonomy cycle p = p → EqOn (R.holonomy cycle) id (Icc 0 p)) :
    w ≤ y := by
  obtain ⟨hlower, hlax⟩ := bellman_le_iff.1 hy
  have hleast : T.leastLaxMajorant lower ≤ y := leastLaxMajorant_le hlower hlax
  refine _root_.Maths.Transport.le_of_bellman_eq_of_bellman_le hmono hw hy
    fun base ⟨cycle, hpos, htight⟩ => ?_
  rcases le_or_gt (w base) (T.leastLaxMajorant lower base) with hle | hlt
  · exact hle.trans (hleast base)
  have hp : 0 < (w base).toReal :=
    ENNReal.toReal_pos (zero_le.trans_lt hlt).ne' (hwfin base)
  have hfixed : R.holonomy cycle (w base).toReal = (w base).toReal := by
    have h := walkMap_eq_of_forall_isTightAt cycle htight
    rw [← ENNReal.ofReal_toReal (hwfin base)] at h
    exact (hT.holonomy_ofReal_eq_iff cycle hp.le).1 h
  have hid := hray base cycle hpos htight hlt
  rcases hT.ofReal_le_or_forall_source_eq_zero hmono hlax cycle hp hfixed hid with hle | hsource
  · rwa [ENNReal.ofReal_toReal (hwfin base)] at hle
  · exact absurd (hzero base cycle hpos hsource _ hp hfixed) hid

/-- **Selection of the greatest finite fixed point.**  Let `T` be a monotone transport with fibers
`[0, ∞]`, concave on finite values, with finitely many edges, and suppose no finite Bellman fixed
point `w` has a nonempty tight closed walk, with value of `w` at its base above the least fixed
point, whose real holonomy is the identity on `[0, w base]`.  If the real holonomy of every
nonempty closed walk inside the zero set of a finite Bellman fixed point `y` is the identity on
`[0, p]` for each of its positive fixed points `p`, then `y` is the greatest finite Bellman fixed
point. -/
theorem isGreatest_of_eqOn_id [Finite E] (hmono : T.IsMonotone) (hT : IsConcaveOnFinite T R)
    {lower y : V → ℝ≥0∞}
    (hray : ∀ w, T.bellman lower w = w → (∀ vertex, w vertex ≠ ⊤) →
      ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ edge ∈ cycle.edges, T.IsTightAt w edge) → T.leastLaxMajorant lower base < w base →
      ¬EqOn (R.holonomy cycle) id (Icc 0 (w base).toReal))
    (hy : T.bellman lower y = y) (hyfin : ∀ vertex, y vertex ≠ ⊤)
    (hzero : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ edge ∈ cycle.edges, y (G.source edge) = 0) → ∀ p : ℝ, 0 < p →
        R.holonomy cycle p = p → EqOn (R.holonomy cycle) id (Icc 0 p)) :
    IsGreatest {w | T.bellman lower w = w ∧ ∀ vertex, w vertex ≠ ⊤} y :=
  ⟨⟨hy, hyfin⟩, fun w ⟨hw, hwfin⟩ =>
    hT.le_of_bellman_eq_of_bellman_le_of_eqOn_id hmono hw hwfin (hray w hw hwfin) hy.le hzero⟩

/-- **At most one selected fixed point.**  Under the hypothesis of
`Maths.Transport.IsConcaveOnFinite.isGreatest_of_eqOn_id` on tight closed walks, two finite
Bellman fixed points satisfying its zero-set condition coincide. -/
theorem eq_of_eqOn_id [Finite E] (hmono : T.IsMonotone) (hT : IsConcaveOnFinite T R)
    {lower y y' : V → ℝ≥0∞}
    (hray : ∀ w, T.bellman lower w = w → (∀ vertex, w vertex ≠ ⊤) →
      ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ edge ∈ cycle.edges, T.IsTightAt w edge) → T.leastLaxMajorant lower base < w base →
      ¬EqOn (R.holonomy cycle) id (Icc 0 (w base).toReal))
    (hy : T.bellman lower y = y) (hyfin : ∀ vertex, y vertex ≠ ⊤)
    (hzero : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ edge ∈ cycle.edges, y (G.source edge) = 0) → ∀ p : ℝ, 0 < p →
        R.holonomy cycle p = p → EqOn (R.holonomy cycle) id (Icc 0 p))
    (hy' : T.bellman lower y' = y') (hyfin' : ∀ vertex, y' vertex ≠ ⊤)
    (hzero' : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ edge ∈ cycle.edges, y' (G.source edge) = 0) → ∀ p : ℝ, 0 < p →
        R.holonomy cycle p = p → EqOn (R.holonomy cycle) id (Icc 0 p)) :
    y = y' :=
  (hT.isGreatest_of_eqOn_id hmono hray hy hyfin hzero).unique
    (hT.isGreatest_of_eqOn_id hmono hray hy' hyfin' hzero')

/-- **Comparison through zero sets, with conditions on all closed walks.**  Let `T` be a
monotone transport with fibers `[0, ∞]`, concave on finite values, with finitely many edges, in
which no real holonomy of a nonempty closed walk is the identity on an interval `[0, p]` with
`0 < p`.  If no nonempty closed walk inside the zero set of a Bellman pre-fixed point `y` has a
real holonomy with a positive fixed point, then `y` lies above every finite Bellman fixed
point. -/
theorem le_of_bellman_eq_of_bellman_le_of_holonomy_ne [Finite E] (hmono : T.IsMonotone)
    (hT : IsConcaveOnFinite T R)
    (hcycle : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      ∀ p : ℝ, 0 < p → ¬EqOn (R.holonomy cycle) id (Icc 0 p))
    {lower w y : V → ℝ≥0∞} (hw : T.bellman lower w = w) (hwfin : ∀ vertex, w vertex ≠ ⊤)
    (hy : T.bellman lower y ≤ y)
    (hzero : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ edge ∈ cycle.edges, y (G.source edge) = 0) → ∀ p : ℝ, 0 < p →
        R.holonomy cycle p ≠ p) :
    w ≤ y := by
  refine hT.le_of_bellman_eq_of_bellman_le_of_eqOn_id hmono hw hwfin
    (fun base cycle hpos _ hlt => hcycle base cycle hpos _
      (ENNReal.toReal_pos (zero_le.trans_lt hlt).ne' (hwfin base))) hy
    fun base cycle hpos hsource p hp hfixed => ?_
  exact absurd hfixed (hzero base cycle hpos hsource p hp)

/-- **Selection, with conditions on all closed walks.**  Let `T` be a monotone transport with
fibers `[0, ∞]`, concave on finite values, with finitely many edges, in which no real holonomy of
a nonempty closed walk is the identity on an interval `[0, p]` with `0 < p`.  A finite Bellman
fixed point without nonempty closed walks inside its zero set whose real holonomies have a
positive fixed point is the greatest finite Bellman fixed point. -/
theorem isGreatest_of_holonomy_ne [Finite E] (hmono : T.IsMonotone) (hT : IsConcaveOnFinite T R)
    (hcycle : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      ∀ p : ℝ, 0 < p → ¬EqOn (R.holonomy cycle) id (Icc 0 p))
    {lower y : V → ℝ≥0∞} (hy : T.bellman lower y = y) (hyfin : ∀ vertex, y vertex ≠ ⊤)
    (hzero : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ edge ∈ cycle.edges, y (G.source edge) = 0) → ∀ p : ℝ, 0 < p →
        R.holonomy cycle p ≠ p) :
    IsGreatest {w | T.bellman lower w = w ∧ ∀ vertex, w vertex ≠ ⊤} y :=
  ⟨⟨hy, hyfin⟩, fun _ ⟨hw, hwfin⟩ =>
    hT.le_of_bellman_eq_of_bellman_le_of_holonomy_ne hmono hcycle hw hwfin hy.le hzero⟩

end IsConcaveOnFinite

end Transport

end Maths
