/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.LassoFormula
public import Maths.Multitubes.MobiusFixedLevels

/-!
# Activation generators of a concave network

Let `T` be a monotone transport with fibers `[0, ∞]`, concave on finite values, on finitely many
vertices and edges, with least Bellman fixed point `x*`.  The **activation generator** at a
vertex `b` is the infimum `A_b` of the Bellman pre-fixed points positive at `b`.

When the real holonomy `h` of a nonempty closed walk at `b` has `s < h s` for some `s > 0`, every
lax section positive at `b` has value at least `s` there, because the points `q > 0` with
`q < h q` form an initial segment of `(0, ∞)`.  So the raised majorant `G_b(s)`, a Bellman fixed
point since `s` is a post-fixed point of `h`, is the least pre-fixed point positive at `b`, and
it is `A_b`.  Every seed below its value works: `G_b(p) = A_b` for every `p ∈ (0, A_b b]`.

Suppose no finite fixed point `y` has a tight closed walk, with base value above `x*`, whose real
holonomy is the identity below the base value.  At the base `b` of such a tight closed walk, the
holonomy `h` has the fixed point `p = y b`; comparing with the lax section `x*` forces `x* b = 0`,
and `h` lies above the identity on `[0, p]` without being the identity there, so `s < h s` for
`s = p / 2`, and `G_b(y b) = A_b`.  Generation by raised majorants then gives:

* every finite fixed point `y` is `x* ⊔ ⨆ {A_b | y b ≠ 0}`;
* a finite fixed point is determined by its zero set, so there are at most `2 ^ k` finite fixed
  points, where `k` is the number of vertices at which `x*` vanishes;
* when `x*` is finite, `x*` joined with the finite activation generators at bases of closed walks
  with `s < h s` is the greatest finite fixed point.

## Main definitions

* `Maths.Transport.activationGenerator`: the infimum of the Bellman pre-fixed points positive at
  a vertex.

## Main results

* `Maths.Transport.IsConcaveOnFinite.ofReal_le_of_lt_holonomy`: the activation threshold of a
  closed walk whose real holonomy exceeds the identity somewhere.
* `Maths.Transport.IsConcaveOnFinite.isLeast_leastLaxMajorant_sup_update_of_lt_holonomy`,
  `Maths.Transport.IsConcaveOnFinite.isLeast_activationGenerator`, and
  `Maths.Transport.IsConcaveOnFinite.bellman_activationGenerator`: the activation generator is the
  least pre-fixed point positive at its vertex, a raised majorant, and a Bellman fixed point.
* `Maths.Transport.IsConcaveOnFinite.leastLaxMajorant_sup_update_eq_activationGenerator`:
  **independence of the seed**.
* `Maths.Transport.IsConcaveOnFinite.exists_lt_holonomy_of_isTightCycleVertex` and
  `Maths.Transport.IsConcaveOnFinite.activationGenerator_eq_of_isTightCycleVertex`: tight closed
  walks above the least fixed point.
* `Maths.Transport.IsConcaveOnFinite.eq_leastLaxMajorant_sup_iSup_activationGenerator`:
  **generation by activation generators**.
* `Maths.Transport.IsConcaveOnFinite.eq_of_forall_eq_zero_iff` and
  `Maths.Transport.IsConcaveOnFinite.finite_and_natCard_le`: a finite fixed point is determined by
  its zero set, and there are at most `2 ^ k` finite fixed points.
* `Maths.Transport.IsConcaveOnFinite.isGreatest_leastLaxMajorant_sup_iSup_activationGenerator`:
  **the greatest finite fixed point**.

## TODO

The order among the finite activation generators, by reachability along edges whose maps do not
vanish inside the zero set of `x*`, and the order isomorphism of the finite fixed points with the
lower sets of the finite generators (an instance of `Maths.orderIsoLowerSetOfSupPrime`).

## Tags

Bellman operator, fixed point, activation generator, raised majorant, greatest fixed point, zero
set, concave map, max-coupled network, standard interference function
-/

@[expose] public section

noncomputable section

namespace Maths

universe uV uE

variable {V : Type uV} {E : Type uE}

namespace Transport

open Set ConcaveCrossing
open scoped ENNReal

variable {G : EdgeGraph V E} {T : Transport G fun _ : V => ℝ≥0∞}

variable (T) in
/-- The **activation generator** at a vertex `base`: the infimum of the Bellman pre-fixed points
positive at `base`.  When the real holonomy `h` of some nonempty closed walk at `base` has
`s < h s` for some `s > 0`, it is the least Bellman pre-fixed point positive at `base`, a Bellman
fixed point, and the raised majorant at `base` with every seed in `(0, A base]`
(`Maths.Transport.IsConcaveOnFinite.isLeast_activationGenerator`,
`Maths.Transport.IsConcaveOnFinite.leastLaxMajorant_sup_update_eq_activationGenerator`). -/
def activationGenerator (lower : V → ℝ≥0∞) (base : V) : V → ℝ≥0∞ :=
  sInf {family | T.bellman lower family ≤ family ∧ 0 < family base}

/-- The activation generator lies below every Bellman pre-fixed point positive at its vertex. -/
theorem activationGenerator_le {lower family : V → ℝ≥0∞} {base : V}
    (hfamily : T.bellman lower family ≤ family) (hpos : family base ≠ 0) :
    T.activationGenerator lower base ≤ family :=
  sInf_le ⟨hfamily, pos_iff_ne_zero.2 hpos⟩

namespace IsConcaveOnFinite

variable {R : Transport G fun _ : V => ℝ}

/-- A lax section positive at the base of a closed walk whose real holonomy `h` has `s < h s`
has value at least `s` there: the points `q > 0` with `q < h q` form an initial segment of
`(0, ∞)`. -/
theorem ofReal_le_of_lt_holonomy (hmono : T.IsMonotone) (hT : IsConcaveOnFinite T R)
    {family : V → ℝ≥0∞} (hfamily : T.IsLaxSection family) {base : V}
    (cycle : G.Walk base base) {s : ℝ} (hlt : s < R.holonomy cycle s)
    (hpos : family base ≠ 0) : ENNReal.ofReal s ≤ family base := by
  rcases eq_or_ne (family base) ⊤ with htop | hfin
  · rw [htop]
    exact le_top
  have hcycle := hT.isConcaveMonotoneSelfMap_walkMap cycle
  have hq : 0 < (family base).toReal := ENNReal.toReal_pos hpos hfin
  have hpre := hfamily.holonomy_le hmono cycle
  rw [← ENNReal.ofReal_toReal hfin, holonomy, hT.walkMap_ofReal cycle hq.le,
    ENNReal.ofReal_le_ofReal_iff hq.le] at hpre
  rw [← ENNReal.ofReal_toReal hfin]
  refine ENNReal.ofReal_le_ofReal (not_lt.1 fun hqs => hpre.not_gt ?_)
  exact lt_apply_of_le_of_lt_apply hcycle.concaveOn (hcycle.mapsTo (mem_Ici.2 le_rfl)) hq
    hqs.le hlt

variable [DecidableEq V]

/-- **The least pre-fixed point positive at a vertex.**  If the real holonomy `h` of a nonempty
closed walk at `base` has `s < h s` with `s > 0`, the raised majorant at `base` with value `s` is
the least Bellman pre-fixed point positive at `base`. -/
theorem isLeast_leastLaxMajorant_sup_update_of_lt_holonomy (hmono : T.IsMonotone)
    (hT : IsConcaveOnFinite T R) (lower : V → ℝ≥0∞) {base : V} (cycle : G.Walk base base)
    (hlen : 0 < cycle.length) {s : ℝ} (hs : 0 < s) (hlt : s < R.holonomy cycle s) :
    IsLeast {family | T.bellman lower family ≤ family ∧ 0 < family base}
      (T.leastLaxMajorant (lower ⊔ Function.update ⊥ base (ENNReal.ofReal s))) := by
  have hpost : ENNReal.ofReal s ≤ T.holonomy cycle (ENNReal.ofReal s) := by
    rw [holonomy, hT.walkMap_ofReal cycle hs.le]
    exact ENNReal.ofReal_le_ofReal hlt.le
  refine ⟨⟨(bellman_leastLaxMajorant_sup_update hmono lower cycle hlen hpost).le,
    (ENNReal.ofReal_pos.2 hs).trans_le (le_leastLaxMajorant_sup_update_apply lower base _)⟩,
    fun family ⟨hfamily, hpos⟩ => leastLaxMajorant_sup_update_le hfamily ?_⟩
  exact hT.ofReal_le_of_lt_holonomy hmono (bellman_le_iff.1 hfamily).2 cycle hlt hpos.ne'

/-- Under the hypotheses of
`Maths.Transport.IsConcaveOnFinite.isLeast_leastLaxMajorant_sup_update_of_lt_holonomy`, the
activation generator at `base` is the raised majorant at `base` with value `s`, and it is the
least Bellman pre-fixed point positive at `base`. -/
theorem isLeast_activationGenerator (hmono : T.IsMonotone) (hT : IsConcaveOnFinite T R)
    (lower : V → ℝ≥0∞) {base : V} (cycle : G.Walk base base) (hlen : 0 < cycle.length) {s : ℝ}
    (hs : 0 < s) (hlt : s < R.holonomy cycle s) :
    T.activationGenerator lower base =
        T.leastLaxMajorant (lower ⊔ Function.update ⊥ base (ENNReal.ofReal s)) ∧
      IsLeast {family | T.bellman lower family ≤ family ∧ 0 < family base}
        (T.activationGenerator lower base) := by
  have h := hT.isLeast_leastLaxMajorant_sup_update_of_lt_holonomy hmono lower cycle hlen hs hlt
  have heq : T.activationGenerator lower base =
      T.leastLaxMajorant (lower ⊔ Function.update ⊥ base (ENNReal.ofReal s)) :=
    le_antisymm (sInf_le h.1) (le_sInf h.2)
  exact ⟨heq, heq ▸ h⟩

/-- Under the hypotheses of
`Maths.Transport.IsConcaveOnFinite.isLeast_leastLaxMajorant_sup_update_of_lt_holonomy`, the
activation generator at `base` is a Bellman fixed point. -/
theorem bellman_activationGenerator (hmono : T.IsMonotone) (hT : IsConcaveOnFinite T R)
    (lower : V → ℝ≥0∞) {base : V} (cycle : G.Walk base base) (hlen : 0 < cycle.length) {s : ℝ}
    (hs : 0 < s) (hlt : s < R.holonomy cycle s) :
    T.bellman lower (T.activationGenerator lower base) = T.activationGenerator lower base := by
  rw [(hT.isLeast_activationGenerator hmono lower cycle hlen hs hlt).1]
  refine bellman_leastLaxMajorant_sup_update hmono lower cycle hlen ?_
  rw [holonomy, hT.walkMap_ofReal cycle hs.le]
  exact ENNReal.ofReal_le_ofReal hlt.le

/-- **Independence of the seed.**  Under the hypotheses of
`Maths.Transport.IsConcaveOnFinite.isLeast_leastLaxMajorant_sup_update_of_lt_holonomy`, the
raised majorant at `base` with any value `point ∈ (0, A base]`, where `A` is the activation
generator at `base`, is `A`. -/
theorem leastLaxMajorant_sup_update_eq_activationGenerator (hmono : T.IsMonotone)
    (hT : IsConcaveOnFinite T R) (lower : V → ℝ≥0∞) {base : V} (cycle : G.Walk base base)
    (hlen : 0 < cycle.length) {s : ℝ} (hs : 0 < s) (hlt : s < R.holonomy cycle s)
    {point : ℝ≥0∞} (hpoint : point ≠ 0) (hle : point ≤ T.activationGenerator lower base base) :
    T.leastLaxMajorant (lower ⊔ Function.update ⊥ base point) =
      T.activationGenerator lower base := by
  have hA := (hT.isLeast_activationGenerator hmono lower cycle hlen hs hlt).2
  refine le_antisymm (leastLaxMajorant_sup_update_le hA.1.1 hle) (hA.2 ⟨?_, ?_⟩)
  · obtain ⟨hlower, -⟩ := sup_update_bot_le_iff.1 (le_leastLaxMajorant (T := T)
      (lower ⊔ Function.update ⊥ base point))
    exact bellman_le_iff.2 ⟨hlower, isLaxSection_leastLaxMajorant hmono _⟩
  · exact (pos_iff_ne_zero.2 hpoint).trans_le (le_leastLaxMajorant_sup_update_apply lower base _)

omit [DecidableEq V] in
/-- **Tight closed walks above the least fixed point.**  Let `y` be a finite
family and `base` the base of a nonempty closed walk tight at `y`, with `y base`
above the least fixed point, such that no such closed walk has a real holonomy that is the
identity on `[0, y base]`.  Then the least fixed point vanishes at `base`, and the real holonomy
`h` of some nonempty closed walk at `base` has `s < h s` for some `s > 0`. -/
theorem exists_lt_holonomy_of_isTightCycleVertex (hmono : T.IsMonotone)
    (hT : IsConcaveOnFinite T R) {lower y : V → ℝ≥0∞} (hyfin : ∀ vertex, y vertex ≠ ⊤)
    {base : V}
    (hray : ∀ cycle : G.Walk base base, 0 < cycle.length →
      (∀ edge ∈ cycle.edges, T.IsTightAt y edge) →
      ¬EqOn (R.holonomy cycle) id (Icc 0 (y base).toReal))
    (hbase : T.IsTightCycleVertex y base) (hlt : T.leastLaxMajorant lower base < y base) :
    T.leastLaxMajorant lower base = 0 ∧
      ∃ (cycle : G.Walk base base) (s : ℝ), 0 < cycle.length ∧ 0 < s ∧
        s < R.holonomy cycle s := by
  obtain ⟨cycle, hlen, htight⟩ := hbase
  have hcycle := hT.isConcaveMonotoneSelfMap_walkMap cycle
  have h0 : 0 ≤ R.holonomy cycle 0 := hcycle.mapsTo (mem_Ici.2 le_rfl)
  have hp : 0 < (y base).toReal := ENNReal.toReal_pos (zero_le.trans_lt hlt).ne' (hyfin base)
  have hfixed : R.holonomy cycle (y base).toReal = (y base).toReal := by
    have h := walkMap_eq_of_forall_isTightAt cycle htight
    rw [← ENNReal.ofReal_toReal (hyfin base)] at h
    exact (hT.holonomy_ofReal_eq_iff cycle hp.le).1 h
  have hid := hray cycle hlen htight
  refine ⟨?_, cycle, (y base).toReal / 2, hlen, half_pos hp, ?_⟩
  · by_contra hne
    have hleast := isLaxSection_leastLaxMajorant hmono lower
    have hfin : T.leastLaxMajorant lower base ≠ ⊤ := ne_top_of_lt hlt
    have hq : 0 < (T.leastLaxMajorant lower base).toReal := ENNReal.toReal_pos hne hfin
    have hpre := hleast.holonomy_le hmono cycle
    rw [← ENNReal.ofReal_toReal hfin, holonomy, hT.walkMap_ofReal cycle hq.le,
      ENNReal.ofReal_le_ofReal_iff hq.le] at hpre
    have hle := le_of_le_apply_of_apply_le_of_not_eqOn hcycle.concaveOn h0 hfixed.ge hq hpre hid
    exact hlt.not_ge ((ENNReal.toReal_le_toReal (hyfin base) hfin).1 hle)
  · refine (le_apply_of_mem_Icc hcycle.concaveOn h0 hfixed.ge
      ⟨(half_pos hp).le, half_le_self hp.le⟩).lt_of_ne fun heq => hid ?_
    exact eqOn_id_of_apply_le_of_lt hcycle.concaveOn h0 hfixed.ge (half_pos hp) heq.symm.le
      (half_lt_self hp)

/-- **Raised majorants at tight closed walks are activation generators.**  Under the hypotheses
of `Maths.Transport.IsConcaveOnFinite.exists_lt_holonomy_of_isTightCycleVertex`, the activation
generator at `base` is the raised majorant at `base` with value `y base`. -/
theorem activationGenerator_eq_of_isTightCycleVertex
    (hmono : T.IsMonotone) (hT : IsConcaveOnFinite T R) {lower y : V → ℝ≥0∞}
    (hyfin : ∀ vertex, y vertex ≠ ⊤) {base : V}
    (hray : ∀ cycle : G.Walk base base, 0 < cycle.length →
      (∀ edge ∈ cycle.edges, T.IsTightAt y edge) →
      ¬EqOn (R.holonomy cycle) id (Icc 0 (y base).toReal))
    (hbase : T.IsTightCycleVertex y base) (hlt : T.leastLaxMajorant lower base < y base) :
    T.activationGenerator lower base =
      T.leastLaxMajorant (lower ⊔ Function.update ⊥ base (y base)) := by
  obtain ⟨-, cycle', s, hlen', hs, hslt⟩ :=
    hT.exists_lt_holonomy_of_isTightCycleVertex hmono hyfin hray hbase hlt
  have hA := (hT.isLeast_activationGenerator hmono lower cycle' hlen' hs hslt).2
  have hypos : y base ≠ 0 := (zero_le.trans_lt hlt).ne'
  refine (hT.leastLaxMajorant_sup_update_eq_activationGenerator hmono lower cycle' hlen' hs hslt
    hypos ?_).symm
  -- The activation generator is a lax section positive at `base`, so it lies above `y base`.
  obtain ⟨cycle, hlen, htight⟩ := hbase
  set A := T.activationGenerator lower base
  rcases eq_or_ne (A base) ⊤ with htop | hfin
  · rw [htop]
    exact le_top
  have hcycle := hT.isConcaveMonotoneSelfMap_walkMap cycle
  have hp : 0 < (y base).toReal := ENNReal.toReal_pos hypos (hyfin base)
  have hfixed : R.holonomy cycle (y base).toReal = (y base).toReal := by
    have h := walkMap_eq_of_forall_isTightAt cycle htight
    rw [← ENNReal.ofReal_toReal (hyfin base)] at h
    exact (hT.holonomy_ofReal_eq_iff cycle hp.le).1 h
  have hq : 0 < (A base).toReal := ENNReal.toReal_pos hA.1.2.ne' hfin
  have hpre := (bellman_le_iff.1 hA.1.1).2.holonomy_le hmono cycle
  rw [← ENNReal.ofReal_toReal hfin, holonomy, hT.walkMap_ofReal cycle hq.le,
    ENNReal.ofReal_le_ofReal_iff hq.le] at hpre
  have hle := le_of_le_apply_of_apply_le_of_not_eqOn hcycle.concaveOn
    (hcycle.mapsTo (mem_Ici.2 le_rfl)) hfixed.ge hq hpre (hray cycle hlen htight)
  exact (ENNReal.toReal_le_toReal (hyfin base) hfin).1 hle

omit [DecidableEq V] in
/-- **Generation by activation generators.**  Let `T` be a monotone transport with fibers
`[0, ∞]`, concave on finite values, on finitely many vertices and edges, and let `y` be a finite
Bellman fixed point such that no nonempty tight closed walk at `y`, with value of `y` at its base
above the least fixed point, has a real holonomy that is the identity on `[0, y base]`.  Then `y`
is the join of the least fixed point with the activation generators at the vertices where `y` is
positive. -/
theorem eq_leastLaxMajorant_sup_iSup_activationGenerator [Finite V] [Finite E]
    (hmono : T.IsMonotone) (hT : IsConcaveOnFinite T R) {lower y : V → ℝ≥0∞}
    (hy : T.bellman lower y = y) (hyfin : ∀ vertex, y vertex ≠ ⊤)
    (hray : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ edge ∈ cycle.edges, T.IsTightAt y edge) → T.leastLaxMajorant lower base < y base →
      ¬EqOn (R.holonomy cycle) id (Icc 0 (y base).toReal)) :
    y = T.leastLaxMajorant lower ⊔ ⨆ (base : V) (_ : y base ≠ 0),
      T.activationGenerator lower base := by
  classical
  obtain ⟨hlower, hlax⟩ := bellman_le_iff.1 hy.le
  refine le_antisymm ?_ (sup_le (leastLaxMajorant_le hlower hlax)
    (iSup₂_le fun base hbase => activationGenerator_le hy.le hbase))
  refine (eq_leastLaxMajorant_sup_iSup hmono hy).le.trans (sup_le_sup_left
    (iSup₂_le fun base ⟨hbase, hlt⟩ => ?_) _)
  rw [← hT.activationGenerator_eq_of_isTightCycleVertex hmono hyfin
    (fun cycle hlen htight => hray base cycle hlen htight hlt) hbase hlt]
  exact le_iSup₂_of_le (f := fun base (_ : y base ≠ 0) => T.activationGenerator lower base) base
    (zero_le.trans_lt hlt).ne' le_rfl

omit [DecidableEq V] in
/-- **A finite fixed point is determined by its zero set.**  Under the hypotheses of
`Maths.Transport.IsConcaveOnFinite.eq_leastLaxMajorant_sup_iSup_activationGenerator` for two
finite Bellman fixed points, if they vanish at the same vertices then they are equal. -/
theorem eq_of_forall_eq_zero_iff [Finite V] [Finite E] (hmono : T.IsMonotone)
    (hT : IsConcaveOnFinite T R) {lower y y' : V → ℝ≥0∞}
    (hray : ∀ w, T.bellman lower w = w → (∀ vertex, w vertex ≠ ⊤) →
      ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ edge ∈ cycle.edges, T.IsTightAt w edge) → T.leastLaxMajorant lower base < w base →
      ¬EqOn (R.holonomy cycle) id (Icc 0 (w base).toReal))
    (hy : T.bellman lower y = y) (hyfin : ∀ vertex, y vertex ≠ ⊤)
    (hy' : T.bellman lower y' = y') (hyfin' : ∀ vertex, y' vertex ≠ ⊤)
    (hzero : ∀ vertex, y vertex = 0 ↔ y' vertex = 0) : y = y' := by
  calc y = T.leastLaxMajorant lower ⊔ ⨆ (base : V) (_ : y base ≠ 0),
        T.activationGenerator lower base :=
        hT.eq_leastLaxMajorant_sup_iSup_activationGenerator hmono hy hyfin (hray y hy hyfin)
    _ = T.leastLaxMajorant lower ⊔ ⨆ (base : V) (_ : y' base ≠ 0),
        T.activationGenerator lower base := by simp_rw [ne_eq, hzero]
    _ = y' := (hT.eq_leastLaxMajorant_sup_iSup_activationGenerator hmono hy' hyfin'
        (hray y' hy' hyfin')).symm

omit [DecidableEq V] in
/-- **At most `2 ^ |Z(x*)|` finite fixed points.**  Let `T` be a monotone transport with fibers
`[0, ∞]`, concave on finite values, on finitely many vertices and edges, and suppose no finite
Bellman fixed point `w` has a nonempty tight closed walk, with value of `w` at its base above the
least fixed point, whose real holonomy is the identity on `[0, w base]`.  Then a finite Bellman
fixed point is determined by the vertices of the zero set of the least fixed point at which it
is positive.  So the finite fixed points are finitely many, at most `2 ^ k` where `k` is the
number of vertices at which the least fixed point vanishes. -/
theorem finite_and_natCard_le [Finite V] [Finite E] (hmono : T.IsMonotone)
    (hT : IsConcaveOnFinite T R) {lower : V → ℝ≥0∞}
    (hray : ∀ w, T.bellman lower w = w → (∀ vertex, w vertex ≠ ⊤) →
      ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ edge ∈ cycle.edges, T.IsTightAt w edge) → T.leastLaxMajorant lower base < w base →
      ¬EqOn (R.holonomy cycle) id (Icc 0 (w base).toReal)) :
    Finite {y // T.bellman lower y = y ∧ ∀ vertex, y vertex ≠ ⊤} ∧
      Nat.card {y // T.bellman lower y = y ∧ ∀ vertex, y vertex ≠ ⊤} ≤
        2 ^ Nat.card {vertex // T.leastLaxMajorant lower vertex = 0} := by
  classical
  set Z := {vertex // T.leastLaxMajorant lower vertex = 0}
  let φ : {y // T.bellman lower y = y ∧ ∀ vertex, y vertex ≠ ⊤} → Set Z :=
    fun y => {vertex | y.1 vertex ≠ 0}
  have hφ : Function.Injective φ := by
    intro y y' h
    refine Subtype.ext (hT.eq_of_forall_eq_zero_iff hmono hray y.2.1 y.2.2 y'.2.1 y'.2.2
      fun vertex => ?_)
    by_cases hv : T.leastLaxMajorant lower vertex = 0
    · have hmem := congrArg (fun S : Set Z => (⟨vertex, hv⟩ : Z) ∈ S) h
      simp only [φ, eq_iff_iff] at hmem
      exact not_iff_not.1 hmem
    · have hpos : ∀ w : V → ℝ≥0∞, T.bellman lower w = w → w vertex ≠ 0 := fun w hw =>
        ne_of_gt ((pos_iff_ne_zero.2 hv).trans_le (leastLaxMajorant_le
          (bellman_le_iff.1 hw.le).1 (bellman_le_iff.1 hw.le).2 vertex))
      exact iff_of_false (hpos _ y.2.1) (hpos _ y'.2.1)
  have := Fintype.ofFinite Z
  refine ⟨Finite.of_injective φ hφ, (Nat.card_le_card_of_injective φ hφ).trans_eq ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_set]

omit [DecidableEq V] in
/-- **The greatest finite fixed point.**  Let `T` be a monotone transport with fibers `[0, ∞]`,
concave on finite values, on finitely many vertices and edges, with a finite least fixed point,
and suppose no finite Bellman fixed point `w` has a nonempty tight closed walk, with value of `w`
at its base above the least fixed point, whose real holonomy is the identity on `[0, w base]`.
Then the join of the least fixed point with the finite activation generators at the bases of
closed walks whose real holonomy `h` has `s < h s` for some `s > 0` is the greatest finite
Bellman fixed point. -/
theorem isGreatest_leastLaxMajorant_sup_iSup_activationGenerator [Finite V] [Finite E]
    (hmono : T.IsMonotone) (hT : IsConcaveOnFinite T R) {lower : V → ℝ≥0∞}
    (hray : ∀ w, T.bellman lower w = w → (∀ vertex, w vertex ≠ ⊤) →
      ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ edge ∈ cycle.edges, T.IsTightAt w edge) → T.leastLaxMajorant lower base < w base →
      ¬EqOn (R.holonomy cycle) id (Icc 0 (w base).toReal))
    (hfin : ∀ vertex, T.leastLaxMajorant lower vertex ≠ ⊤) :
    IsGreatest {w | T.bellman lower w = w ∧ ∀ vertex, w vertex ≠ ⊤}
      (T.leastLaxMajorant lower ⊔ ⨆ (base : V) (_ : (∃ (cycle : G.Walk base base) (s : ℝ),
          0 < cycle.length ∧ 0 < s ∧ s < R.holonomy cycle s) ∧
          ∀ vertex, T.activationGenerator lower base vertex ≠ ⊤),
        T.activationGenerator lower base) := by
  classical
  set P : V → Prop := fun base => (∃ (cycle : G.Walk base base) (s : ℝ),
    0 < cycle.length ∧ 0 < s ∧ s < R.holonomy cycle s) ∧
    ∀ vertex, T.activationGenerator lower base vertex ≠ ⊤
  set J := T.leastLaxMajorant lower ⊔ ⨆ (base : V) (_ : P base),
    T.activationGenerator lower base
  have hAfix : ∀ base, P base →
      T.bellman lower (T.activationGenerator lower base) = T.activationGenerator lower base :=
    fun base ⟨⟨cycle, s, hlen, hs, hlt⟩, _⟩ =>
      hT.bellman_activationGenerator hmono lower cycle hlen hs hlt
  have hJ : T.bellman lower J = J := by
    have hlax : T.IsLaxSection J := by
      simp only [J, iSup_subtype']
      exact IsLaxSection.sup_iSup hmono (isLaxSection_leastLaxMajorant hmono lower)
        fun base => (bellman_le_iff.1 (hAfix base.1 base.2).le).2
    refine le_antisymm (bellman_le_iff.2 ⟨(le_leastLaxMajorant lower).trans le_sup_left, hlax⟩)
      (sup_le ?_ (iSup₂_le fun base hbase => ?_))
    · exact (bellman_leastLaxMajorant hmono lower).ge.trans
        (hmono.monotone_bellman lower le_sup_left)
    · exact (hAfix base hbase).ge.trans (hmono.monotone_bellman lower
        (le_sup_of_le_right (le_iSup₂_of_le (f := fun base (_ : P base) =>
          T.activationGenerator lower base) base hbase le_rfl)))
  have hJfin : ∀ vertex, J vertex ≠ ⊤ := by
    intro vertex
    simp only [J, iSup_subtype', Pi.sup_apply, iSup_apply]
    refine (sup_lt_iff.2 ⟨lt_top_iff_ne_top.2 (hfin vertex), ?_⟩).ne
    cases isEmpty_or_nonempty {base // P base} with
    | inl _ => simp
    | inr _ =>
        obtain ⟨base, hbase⟩ := exists_eq_ciSup_of_finite
          (f := fun base : {base // P base} => T.activationGenerator lower base vertex)
        rw [← hbase]
        exact lt_top_iff_ne_top.2 (base.2.2 vertex)
  refine ⟨⟨hJ, hJfin⟩, fun y ⟨hy, hyfin⟩ => ?_⟩
  refine (eq_leastLaxMajorant_sup_iSup hmono hy).le.trans
    (sup_le_sup_left (iSup₂_le fun base ⟨hbase, hlt⟩ => ?_) _)
  have hray' : ∀ cycle : G.Walk base base, 0 < cycle.length →
      (∀ edge ∈ cycle.edges, T.IsTightAt y edge) →
      ¬EqOn (R.holonomy cycle) id (Icc 0 (y base).toReal) :=
    fun cycle hlen htight => hray y hy hyfin base cycle hlen htight hlt
  obtain ⟨-, hgrowth⟩ := hT.exists_lt_holonomy_of_isTightCycleVertex hmono hyfin hray' hbase hlt
  rw [← hT.activationGenerator_eq_of_isTightCycleVertex hmono hyfin hray' hbase hlt]
  have hAy : T.activationGenerator lower base ≤ y :=
    activationGenerator_le hy.le (zero_le.trans_lt hlt).ne'
  exact le_iSup₂_of_le (f := fun base (_ : P base) => T.activationGenerator lower base) base
    ⟨hgrowth, fun vertex => ne_top_of_le_ne_top (hyfin vertex) (hAy vertex)⟩ le_rfl

end IsConcaveOnFinite

end Transport

end Maths
