/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.MobiusFixedLattice
public import Maths.Recursion.ConcaveMultiplier

/-!
# Selection of the greatest finite fixed point of a max-coupled Möbius network

Let the edge maps of a transport be monotone maps of `[0, ∞]` given on finite values by
nonnegative Möbius matrices, with finitely many edges.  The finite fixed points of the Bellman
operator `Maths.Transport.bellman` can be very many: the least one joined with lower sets of
join-prime generators.  This file shows that one of them is singled out by its zero set.

Call a closed walk *activating* for a family `y` when it lies in the zero set of `y`, all its
edge matrices have upper right entry `0` (their maps fix `0`), and its walk label `P` has
`P 1 0 > 0` and `P 0 0 > P 1 1`: its holonomy fixes `0` and has the positive fixed point
`(P 0 0 - P 1 1) / P 1 0`, below which it lies strictly above the identity.  If a Bellman
pre-fixed point `y` has no activating closed walk, then `y` lies above every finite Bellman fixed
point, provided no finite fixed point has a ray through a tight closed walk with scalar walk
label.  The proof compares at the bases of tight closed walks: a finite fixed point `w`
exceeding the least fixed point at such a base is, by the classification of holonomy fixed
points, the positive fixed point of a holonomy fixing `0`; if `y` is positive there, the
activation threshold puts `y` above it, and if `y` vanishes there, then `y` vanishes along the
whole closed walk, which is then activating.  Consequently a finite fixed point without
activating closed walks is the greatest finite fixed point, and at most one finite fixed point
has no activating closed walk.

For a closed walk whose edge maps fix `0`, the map of the walk label `P` has derivative, or
multiplier, `P 0 0 / P 1 1` at `0`, the product of the ratios `a / d` of the edge matrices;
activating closed walks are the zero-set closed walks with `P 1 0 > 0` whose multiplier at `0`
exceeds `1` (`Maths.ConcaveCrossing.IsNonnegMobius.deriv_mobius_zero`).  At a positive fixed
point `p` of a map `f` concave on `[0, ∞)`, the derivative is at most `1 - f 0 / p`
(`Maths.ConcaveCrossing.le_one_sub_div_of_hasDerivAt`); for a nonnegative Möbius matrix the
defect is `c p det / (d (c p + d) ^ 2)`, and the derivative equals `1` only for positive
multiples of the identity matrix (`Maths.ConcaveCrossing.IsNonnegMobius.deriv_mobius_eq_one_iff`).
So at a finite fixed point the holonomy of a tight closed walk has derivative at most `1` at a
positive base value, and a derivative above `1` requires the base value `0`.

## Main results

* `Maths.Transport.hasDerivAt_holonomy_ofMobius` and
  `Maths.Transport.deriv_holonomy_ofMobius_le`: the derivative of the real holonomy of a Möbius
  transport at a positive value is that of the map of its walk label, and at a positive fixed
  point `p` it is at most `1 - h 0 / p`.
* `Maths.Transport.IsConcaveOnFinite.le_of_bellman_eq_of_bellman_le_of_zeroSet`: a Bellman
  pre-fixed point without activating closed walks lies above every finite Bellman fixed point
  without finite ray points.
* `Maths.Transport.IsConcaveOnFinite.isGreatest_of_zeroSet` and
  `Maths.Transport.IsConcaveOnFinite.eq_of_zeroSet`: **selection**, a finite fixed point without
  activating closed walks is the greatest finite fixed point, and there is at most one.

## Implementation notes

The hypothesis excluding rays has the form used by
`Maths.Transport.IsConcaveOnFinite.finite_tightRaisedMajorants`.  It is needed: on a loop with
the identity map and lower data `0`, every constant is a fixed point and `0` has no activating
closed walk.  Only closed walks with `P 1 0 > 0` are excluded from the zero set; a zero-set
closed walk with `P 1 0 = 0 < P 0 0 - P 1 1` has a linear expanding holonomy with no positive
fixed point and does not obstruct the comparison.

## Tags

Bellman operator, fixed point, greatest fixed point, Möbius transformation, linear-fractional
map, multiplier, zero set, max-coupled network, Beverton–Holt, Riccati equation
-/

@[expose] public section

noncomputable section

namespace Maths

universe uV uE

open Set

variable {V : Type uV} {E : Type uE}

namespace Transport

open ConcaveCrossing
open scoped ENNReal

variable {G : EdgeGraph V E} {M : E → Matrix (Fin 2) (Fin 2) ℝ}

/-- For a labelling by nonnegative Möbius matrices, the real holonomy of a closed walk has at a
positive value the derivative of the map of the walk label. -/
theorem hasDerivAt_holonomy_ofMobius (hM : ∀ edge, IsNonnegMobius (M edge)) {base : V}
    (cycle : G.Walk base base) {p : ℝ} (hp : 0 < p) :
    HasDerivAt ((ofMobius G M).holonomy cycle) (deriv (mobius (walkLabel M cycle)) p) p := by
  have hP := isNonnegMobius_walkLabel hM cycle
  rw [hP.deriv_mobius hp.le]
  exact (hasDerivAt_mobius _ (hP.denom_pos hp.le).ne').congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioi_mem_nhds hp) fun x hx => holonomy_ofMobius hM cycle hx.le)

/-- **Multiplier bound for closed walks.**  For a labelling by nonnegative Möbius matrices, at a
positive fixed point `p` of the real holonomy `h` of a closed walk, the derivative of `h` is at
most `1 - h 0 / p`. -/
theorem deriv_holonomy_ofMobius_le (hM : ∀ edge, IsNonnegMobius (M edge)) {base : V}
    (cycle : G.Walk base base) {p : ℝ} (hp : 0 < p)
    (hfixed : (ofMobius G M).holonomy cycle p = p) :
    deriv ((ofMobius G M).holonomy cycle) p ≤ 1 - (ofMobius G M).holonomy cycle 0 / p := by
  rw [(hasDerivAt_holonomy_ofMobius hM cycle hp).deriv, holonomy_ofMobius hM cycle le_rfl]
  rw [holonomy_ofMobius hM cycle hp.le] at hfixed
  exact (isNonnegMobius_walkLabel hM cycle).deriv_mobius_le hp hfixed

namespace IsConcaveOnFinite

variable {T : Transport G fun _ : V => ℝ≥0∞}

/-- **Comparison through zero sets.**  Let the edge maps be monotone maps of `[0, ∞]` given on
finite values by nonnegative Möbius matrices, with finitely many edges.  Let `w` be a finite
Bellman fixed point that has no finite value above the least fixed point at the base of a
nonempty tight closed walk with scalar walk label.  Let `y` be a Bellman pre-fixed point such
that no nonempty closed walk inside the zero set of `y`, all of whose edge matrices have upper
right entry `0`, has a walk label `P` with `P 1 0 > 0` and `P 0 0 > P 1 1`.  Then `w ≤ y`. -/
theorem le_of_bellman_eq_of_bellman_le_of_zeroSet [Finite E] (hmono : T.IsMonotone)
    (hM : ∀ edge, IsNonnegMobius (M edge)) (hT : IsConcaveOnFinite T (ofMobius G M))
    {lower w y : V → ℝ≥0∞} (hw : T.bellman lower w = w) (hwfin : ∀ vertex, w vertex ≠ ⊤)
    (hray : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ edge ∈ cycle.edges, T.IsTightAt w edge) → T.leastLaxMajorant lower base < w base →
      walkLabel M cycle 0 1 = 0 → walkLabel M cycle 1 0 = 0 →
      walkLabel M cycle 0 0 = walkLabel M cycle 1 1 → w base = ⊤)
    (hy : T.bellman lower y ≤ y)
    (hzero : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ edge ∈ cycle.edges, M edge 0 1 = 0 ∧ y (G.source edge) = 0) →
      0 < walkLabel M cycle 1 0 → walkLabel M cycle 0 0 ≤ walkLabel M cycle 1 1) :
    w ≤ y := by
  obtain ⟨hlower, hlax⟩ := bellman_le_iff.1 hy
  have hleast : T.leastLaxMajorant lower ≤ y := leastLaxMajorant_le hlower hlax
  refine _root_.Maths.Transport.le_of_bellman_eq_of_bellman_le hmono hw hy
    fun base ⟨cycle, hpos, htight⟩ => ?_
  rcases le_or_gt (w base) (T.leastLaxMajorant lower base) with hle | hlt
  · exact hle.trans (hleast base)
  rcases hT.trichotomy_of_isTightAt hmono hM (isLaxSection_leastLaxMajorant hmono lower) cycle
      htight hlt with ⟨h01, h10, h00, -⟩ | ⟨htop, -⟩ | ⟨-, h01, h10, hgap, hval, hedges⟩
  · exact absurd (hray base cycle hpos htight hlt h01 h10 h00) (hwfin base)
  · exact absurd htop (hwfin base)
  rcases eq_or_ne (y base) 0 with hybase | hybase
  · obtain ⟨-, hvanish⟩ := cycle.forall_mem_edges_of_finish (P := fun vertex => y vertex = 0)
      (fun edge hedge => hT.source_eq_zero_of_target_eq_zero hmono hM hlax
        (hedges edge hedge).1 (hedges edge hedge).2.1) hybase
    exact absurd (hzero base cycle hpos (fun edge hedge =>
      ⟨(hedges edge hedge).1, (hvanish edge hedge).1⟩) h10) (not_le.2 hgap)
  · rw [hval]
    exact hT.ofReal_le_of_isLaxSection hmono hM hlax cycle h01 h10 (pos_iff_ne_zero.2 hybase)

/-- **Selection of the greatest finite fixed point.**  Let the edge maps be monotone maps of
`[0, ∞]` given on finite values by nonnegative Möbius matrices, with finitely many edges, and
suppose no Bellman fixed point takes a finite value above the least fixed point at the base of
a nonempty tight closed walk with scalar walk label.  If a finite Bellman fixed point `y` has
no nonempty closed walk inside its zero set, all of whose edge matrices have upper right entry
`0`, with walk label `P` satisfying `P 1 0 > 0` and `P 0 0 > P 1 1`, then `y` is the greatest
finite Bellman fixed point. -/
theorem isGreatest_of_zeroSet [Finite E] (hmono : T.IsMonotone)
    (hM : ∀ edge, IsNonnegMobius (M edge)) (hT : IsConcaveOnFinite T (ofMobius G M))
    {lower y : V → ℝ≥0∞}
    (hray : ∀ w, T.bellman lower w = w → ∀ (base : V) (cycle : G.Walk base base),
      0 < cycle.length → (∀ edge ∈ cycle.edges, T.IsTightAt w edge) →
      T.leastLaxMajorant lower base < w base → walkLabel M cycle 0 1 = 0 →
      walkLabel M cycle 1 0 = 0 → walkLabel M cycle 0 0 = walkLabel M cycle 1 1 →
      w base = ⊤)
    (hy : T.bellman lower y = y) (hyfin : ∀ vertex, y vertex ≠ ⊤)
    (hzero : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ edge ∈ cycle.edges, M edge 0 1 = 0 ∧ y (G.source edge) = 0) →
      0 < walkLabel M cycle 1 0 → walkLabel M cycle 0 0 ≤ walkLabel M cycle 1 1) :
    IsGreatest {w | T.bellman lower w = w ∧ ∀ vertex, w vertex ≠ ⊤} y :=
  ⟨⟨hy, hyfin⟩, fun w ⟨hw, hwfin⟩ =>
    hT.le_of_bellman_eq_of_bellman_le_of_zeroSet hmono hM hw hwfin (hray w hw) hy.le hzero⟩

/-- **At most one finite fixed point without activating closed walks.**  Under the hypotheses of
`Maths.Transport.IsConcaveOnFinite.isGreatest_of_zeroSet` on the rays, two finite Bellman fixed
points whose zero sets contain no activating closed walk coincide. -/
theorem eq_of_zeroSet [Finite E] (hmono : T.IsMonotone)
    (hM : ∀ edge, IsNonnegMobius (M edge)) (hT : IsConcaveOnFinite T (ofMobius G M))
    {lower y y' : V → ℝ≥0∞}
    (hray : ∀ w, T.bellman lower w = w → ∀ (base : V) (cycle : G.Walk base base),
      0 < cycle.length → (∀ edge ∈ cycle.edges, T.IsTightAt w edge) →
      T.leastLaxMajorant lower base < w base → walkLabel M cycle 0 1 = 0 →
      walkLabel M cycle 1 0 = 0 → walkLabel M cycle 0 0 = walkLabel M cycle 1 1 →
      w base = ⊤)
    (hy : T.bellman lower y = y) (hyfin : ∀ vertex, y vertex ≠ ⊤)
    (hzero : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ edge ∈ cycle.edges, M edge 0 1 = 0 ∧ y (G.source edge) = 0) →
      0 < walkLabel M cycle 1 0 → walkLabel M cycle 0 0 ≤ walkLabel M cycle 1 1)
    (hy' : T.bellman lower y' = y') (hyfin' : ∀ vertex, y' vertex ≠ ⊤)
    (hzero' : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ edge ∈ cycle.edges, M edge 0 1 = 0 ∧ y' (G.source edge) = 0) →
      0 < walkLabel M cycle 1 0 → walkLabel M cycle 0 0 ≤ walkLabel M cycle 1 1) :
    y = y' :=
  (hT.isGreatest_of_zeroSet hmono hM hray hy hyfin hzero).unique
    (hT.isGreatest_of_zeroSet hmono hM hray hy' hyfin' hzero')

end IsConcaveOnFinite

end Transport

end Maths
