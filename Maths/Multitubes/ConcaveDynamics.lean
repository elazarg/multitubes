/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.ConcaveSelection
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Data.Set.Finite.List
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.Order.Filter.Interval
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Dynamics of the Bellman operator of a concave network

Let `T` be a monotone transport with fibers `[0, ∞]`, concave on finite values, with continuous
real edge maps, on finitely many vertices and edges, and let `B = T.bellman lower` be its Bellman
operator.  This file studies the iteration `x ↦ B x` around finite fixed points.

The **slope at zero** of a self-map `f` of `[0, ∞)` is the supremum of `f s / s` over `s > 0`;
for a concave map fixing `0` it is the right slope at `0`.  A slope at zero at most `1` means
`f ≤ id`, and a concave map of slope at zero at most `1` is the identity below each of its
positive fixed points.
The slopes at zero of the real holonomies of the closed walks inside the zero set of a finite fixed
point `y` decide the behaviour of the orbits near `y`.

* **Instability.**  If `y` vanishes at the base of a closed walk of length `L` whose real holonomy
  `h` has slope at zero above `1`, that is `s < h s` for some `s > 0`, as when `h` has a positive
  fixed point `p` and is not the identity on `[0, p]`, then `y` is not Lyapunov stable: raising `y`
  at the base to any `δ > 0`, the value there after `k * L` iterations is at least `h^[k] δ`, which
  eventually exceeds `s`, and increases to `p` when `δ ≤ p`.  With the selection theorem, a
  Bellman pre-fixed point that does not lie above a finite fixed point satisfying the identity
  exclusion on its tight closed walks is not Lyapunov stable; so at most the greatest finite
  fixed point can be.  At a vertex where every finite fixed point vanishes, such a closed walk
  makes every orbit positive there unbounded.
* **Stability.**  If every closed walk inside the zero set of `y` has slope at zero at most `1`,
  then `y` is Lyapunov stable.  If moreover no finite fixed point has a tight closed walk above the
  least fixed point whose real holonomy is the identity below its base value, then `y` is the
  greatest finite fixed point, the orbit of every finite family positive on the support of `y`
  converges to `y`, and `y` is asymptotically stable.

Both stability statements rest on a sandwich.  For `t ≤ 1` concavity gives `t • B y ≤ B (t • y)`,
so the orbit of `t • y` increases; for a finite `c ≥ 1` subhomogeneity gives `f (c x) ≤ c f x`,
and `c • y ⊔ K` is a pre-fixed point whose orbit decreases, where `K` joins the starting family
transported along the walks inside the zero set of `y` with pairwise distinct vertices.  `K` is
a lax section there because closed walks of slope at zero at most `1` can be pruned from walks
without lowering the transported value.  Monotone orbits converge in `[0, ∞]`, and their limits are
fixed points by continuity of `B` at finite families.

## Main definitions

* `Maths.IsLyapunovStable` and `Maths.IsAsymptoticallyStable`: stability of a point under a
  self-map of a topological space.
* `Maths.ConcaveCrossing.slopeAtZero`: the slope at zero of a map of `[0, ∞)`.

## Main results

* `Maths.ConcaveCrossing.tendsto_slopeAtZero`: the slope at zero is the right slope at `0`.
* `Maths.ConcaveCrossing.slopeAtZero_le_one_iff_forall_le`,
  `Maths.ConcaveCrossing.one_lt_slopeAtZero_iff`,
  `Maths.ConcaveCrossing.eqOn_id_of_slopeAtZero_le_one`, and
  `Maths.ConcaveCrossing.one_lt_slopeAtZero_of_not_eqOn`: slopes at zero of concave maps and their
  fixed points.
* `Maths.ConcaveCrossing.exists_lt_iterate` and
  `Maths.ConcaveCrossing.tendsto_iterate_of_not_eqOn`: iterates of a concave map escape past
  every point below the identity, and increase to the fixed point above.
* `Maths.Transport.exists_nodup_walkMap_le`: **pruning** closed walks with holonomy below the
  identity.
* `Maths.Transport.walkMap_le_bellman_iterate` and
  `Maths.Transport.holonomy_iterate_le_bellman_iterate`: iterates of the Bellman operator
  dominate transport along walks.
* `Maths.Transport.IsConcaveOnFinite.continuousAt_bellman` and
  `Maths.Transport.IsConcaveOnFinite.bellman_iSup`: continuity of the Bellman operator at finite
  families.
* `Maths.Transport.IsConcaveOnFinite.edgeMap_eq_zero_of_isLaxSection`: edges into the zero set of
  a lax section from its support vanish at finite values.
* `Maths.Transport.IsConcaveOnFinite.smul_bellman_le` and
  `Maths.Transport.IsConcaveOnFinite.edgeMap_mul_le`: concave scaling and subhomogeneity.
* `Maths.Transport.IsConcaveOnFinite.isGreatest_of_slopeAtZero_le_one`: **selection by slopes at
  zero**.
* `Maths.Transport.IsConcaveOnFinite.tendsto_bellman_iterate`: **global attraction**.
* `Maths.Transport.IsConcaveOnFinite.isLyapunovStable_bellman` and
  `Maths.Transport.IsConcaveOnFinite.isAsymptoticallyStable_bellman`: **stability from the zero
  set**.
* `Maths.Transport.IsConcaveOnFinite.ofReal_holonomy_iterate_le_bellman_iterate`,
  `Maths.Transport.IsConcaveOnFinite.not_isLyapunovStable_bellman`,
  `Maths.Transport.IsConcaveOnFinite.not_isLyapunovStable_bellman_of_one_lt_slopeAtZero`,
  `Maths.Transport.IsConcaveOnFinite.not_isLyapunovStable_bellman_of_not_eqOn`, and
  `Maths.Transport.IsConcaveOnFinite.not_isLyapunovStable_bellman_of_not_le`: **instability**,
  and instability of every finite fixed point other than the greatest.
* `Maths.Transport.IsConcaveOnFinite.exists_iSup_bellman_iterate_eq_top`: **unbounded orbits**.

## Implementation notes

Stability is meant in the product topology of `[0, ∞]` over the vertices.  No continuity at `∞`
is needed: the edge maps of `T` are continuous at finite values because the real edge maps are
continuous on `[0, ∞)`.  The identity exclusion on tight closed walks is used for attraction
but not for Lyapunov stability, which holds for every finite fixed point all of whose zero-set
closed walks have slope at zero at most `1`.  Without the identity exclusion, a loop with the map
`x ↦ min x (x / 2 + 1 / 2)` and lower data `0` has every point of `[0, 1]` as a fixed point, each
Lyapunov stable and none attracting.

Rates of convergence are in `Maths.Multitubes.ConcaveLinearization`: geometric decay when every
zero-set slope at zero is below `1` and the edge maps are Hölder at `0`, and decay slower than every
geometric sequence when a zero-set slope at zero is `1`.

## References

* M. W. Hirsch and H. L. Smith, *Monotone maps: a review*, J. Difference Equ. Appl. 11 (2005),
  379-398.

## Tags

Lyapunov stability, asymptotic stability, global attraction, selection of equilibria, monotone
dynamical system, concave map, slope at zero, right derivative, Bellman operator, max-coupled
network
-/

@[expose] public section

noncomputable section

namespace Maths

open Set Filter Topology
open scoped ENNReal

/-! ### Stability of a point under a self-map -/

section Stability

variable {X : Type*} [TopologicalSpace X]

/-- A point `y` is **Lyapunov stable** for a self-map `f` when every neighborhood `U` of `y`
contains a neighborhood of `y` whose orbits under `f` stay in `U`. -/
def IsLyapunovStable (f : X → X) (y : X) : Prop :=
  ∀ U ∈ 𝓝 y, ∀ᶠ x in 𝓝 y, ∀ n : ℕ, f^[n] x ∈ U

/-- A point `y` is **asymptotically stable** for a self-map `f` when it is Lyapunov stable and
the orbit of every point of some neighborhood of `y` converges to `y`. -/
def IsAsymptoticallyStable (f : X → X) (y : X) : Prop :=
  IsLyapunovStable f y ∧ ∀ᶠ x in 𝓝 y, Tendsto (fun n : ℕ => f^[n] x) atTop (𝓝 y)

end Stability

/-! ### Slopes at zero and iterates of concave maps -/

namespace ConcaveCrossing

/-- The **slope at zero** of a map `f : ℝ → ℝ`: the supremum of `f s / s` over `s > 0`, in `[0, ∞]`.
 For `f` concave on `[0, ∞)` with `0 ≤ f 0` the quotient `f s / s` is nonincreasing in `s > 0`, so
the slope at zero is its limit as `s` decreases to `0`
(`Maths.ConcaveCrossing.tendsto_slopeAtZero`); when `f 0 = 0` it is the right derivative of `f` at
`0`. -/
def slopeAtZero (f : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ (s : ℝ) (_ : 0 < s), ENNReal.ofReal (f s / s)

/-- The slope at zero is at most `1` exactly when `f s ≤ s` for every `s > 0`. -/
theorem slopeAtZero_le_one_iff {f : ℝ → ℝ} : slopeAtZero f ≤ 1 ↔ ∀ s, 0 < s → f s ≤ s := by
  simp only [slopeAtZero, iSup_le_iff]
  refine forall_congr' fun s => forall_congr' fun hs => ?_
  rw [ENNReal.ofReal_le_one, div_le_one hs]

/-- The slope at zero exceeds `1` exactly when `s < f s` for some `s > 0`. -/
theorem one_lt_slopeAtZero_iff {f : ℝ → ℝ} : 1 < slopeAtZero f ↔ ∃ s, 0 < s ∧ s < f s := by
  rw [← not_le, slopeAtZero_le_one_iff]
  simp only [not_forall, not_le, exists_prop]

/-- For `f` concave on `[0, ∞)` with `0 ≤ f 0`, the slope at zero is the limit of `f s / s` as `s`
decreases to `0`. -/
theorem tendsto_slopeAtZero {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ici 0) f) (h0 : 0 ≤ f 0) :
    Tendsto (fun s => ENNReal.ofReal (f s / s)) (𝓝[>] 0) (𝓝 (slopeAtZero f)) := by
  set g : ℝ → ℝ≥0∞ := fun s => if 0 < s then ENNReal.ofReal (f s / s) else ⊤ with hg
  have hanti : Antitone g := by
    intro s s' hss'
    by_cases hs : 0 < s
    · have hs' : 0 < s' := hs.trans_le hss'
      simp only [hg, hs, hs', ↓reduceIte]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_le_div_iff₀ hs' hs]
      have ht0 : 0 ≤ s / s' := div_nonneg hs.le hs'.le
      have ht1 : 0 ≤ 1 - s / s' := sub_nonneg.2 ((div_le_one hs').2 hss')
      have h := hf.2 (mem_Ici.2 (le_refl (0 : ℝ))) (show s' ∈ Ici (0 : ℝ) from hs'.le)
        ht1 ht0 (by ring)
      have hpt : (1 - s / s') • (0 : ℝ) + (s / s') • s' = s := by
        simp only [smul_eq_mul]
        field_simp
        ring
      rw [hpt, smul_eq_mul, smul_eq_mul] at h
      have hmul := mul_le_mul_of_nonneg_right h hs'.le
      have hk : s / s' * f s' * s' = s * f s' := by field_simp
      nlinarith [mul_nonneg (mul_nonneg ht1 h0) hs'.le]
    · simp only [hg, hs, ↓reduceIte]
      exact le_top
  have hsup : sSup (g '' Ioi 0) = slopeAtZero f := by
    rw [sSup_image, slopeAtZero]
    exact iSup_congr fun s => iSup_congr fun (hs : 0 < s) => by simp only [hg, hs, ↓reduceIte]
  rw [← hsup]
  refine (hanti.tendsto_nhdsGT 0).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  simp only [hg, hs, ↓reduceIte]

/-- For `f` concave on `[0, ∞)` with `0 ≤ f 0`, scaling the input by `t ∈ [0, 1]` scales the
value by at least `t`. -/
theorem mul_apply_le_apply_mul {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ici 0) f) (h0 : 0 ≤ f 0)
    {t x : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hx : 0 ≤ x) : t * f x ≤ f (t * x) := by
  have h := hf.2 (mem_Ici.2 (le_refl (0 : ℝ))) (show x ∈ Ici (0 : ℝ) from hx)
    (sub_nonneg.2 ht1) ht0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add] at h
  nlinarith [mul_nonneg (sub_nonneg.2 ht1) h0]

/-- For `f` concave and nonnegative on `[0, ∞)`, the slope at zero is at most `1` exactly when `f`
lies below the identity on `[0, ∞)`; in particular `f 0 = 0` then. -/
theorem slopeAtZero_le_one_iff_forall_le {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ici 0) f)
    (hnonneg : ∀ s, 0 ≤ s → 0 ≤ f s) : slopeAtZero f ≤ 1 ↔ ∀ s, 0 ≤ s → f s ≤ s := by
  rw [slopeAtZero_le_one_iff]
  refine ⟨fun h s hs => ?_, fun h s hs => h s hs.le⟩
  rcases hs.eq_or_lt with rfl | hs
  · by_contra hpos
    push Not at hpos
    have hs : 0 < f 0 / 4 := by positivity
    have hconc := hf.2 (mem_Ici.2 (le_refl (0 : ℝ)))
      (show 4 * (f 0 / 4) ∈ Ici (0 : ℝ) from by simp only [mem_Ici]; positivity)
      (show (0 : ℝ) ≤ 3 / 4 by norm_num) (show (0 : ℝ) ≤ 1 / 4 by norm_num) (by norm_num)
    have hpt : (3 / 4 : ℝ) • (0 : ℝ) + (1 / 4 : ℝ) • (4 * (f 0 / 4)) = f 0 / 4 := by
      simp only [smul_eq_mul]
      ring
    rw [hpt, smul_eq_mul, smul_eq_mul] at hconc
    have h4 := hnonneg (4 * (f 0 / 4)) (by positivity)
    have hle := h _ hs
    nlinarith
  · exact h s hs

/-- For `f` concave and nonnegative on `[0, ∞)` with slope at zero at most `1`, a post-fixed point
`p` makes `f` the identity on `[0, p]`. -/
theorem eqOn_id_of_slopeAtZero_le_one {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ici 0) f)
    (hnonneg : ∀ s, 0 ≤ s → 0 ≤ f s) (hslope : slopeAtZero f ≤ 1) {p : ℝ} (hp : p ≤ f p) :
    EqOn f id (Icc 0 p) := fun s hs =>
  le_antisymm ((slopeAtZero_le_one_iff_forall_le hf hnonneg).1 hslope s hs.1)
    (le_apply_of_mem_Icc hf (hnonneg 0 le_rfl) hp hs)

/-- For `f` concave on `[0, ∞)` with `0 ≤ f 0`, a post-fixed point `p` such that `f` is not the
identity on `[0, p]` has `s < f s` for every `s ∈ (0, p)`. -/
theorem lt_apply_of_not_eqOn {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ici 0) f) (h0 : 0 ≤ f 0) {p s : ℝ}
    (hp : p ≤ f p) (hid : ¬EqOn f id (Icc 0 p)) (hs : 0 < s) (hsp : s < p) : s < f s :=
  (le_apply_of_mem_Icc hf h0 hp ⟨hs.le, hsp.le⟩).lt_of_ne fun heq =>
    hid (eqOn_id_of_apply_le_of_lt hf h0 hp hs heq.symm.le hsp)

/-- For `f` concave on `[0, ∞)` with `0 ≤ f 0`, a positive post-fixed point `p` such that `f` is
not the identity on `[0, p]` forces slope at zero above `1`. -/
theorem one_lt_slopeAtZero_of_not_eqOn {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ici 0) f) (h0 : 0 ≤ f 0)
    {p : ℝ} (hp0 : 0 < p) (hp : p ≤ f p) (hid : ¬EqOn f id (Icc 0 p)) : 1 < slopeAtZero f :=
  one_lt_slopeAtZero_iff.2 ⟨p / 2, by positivity,
    lt_apply_of_not_eqOn hf h0 hp hid (by positivity) (by linarith)⟩

/-- **Escape of iterates.**  For `f` concave on `[0, ∞)` with `0 ≤ f 0` and `s < f s`, the
iterates of `f` from every `δ > 0` eventually exceed `s`: on `[δ, s]` the concave map `f - id`
is bounded below by a positive constant. -/
theorem exists_lt_iterate {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ici 0) f) (h0 : 0 ≤ f 0) {s δ : ℝ}
    (hδ : 0 < δ) (hs : s < f s) : ∃ k : ℕ, s < f^[k] δ := by
  rcases lt_or_ge s δ with hsδ | hδs
  · exact ⟨0, hsδ⟩
  have hfδ : δ < f δ := lt_apply_of_le_of_lt_apply hf h0 hδ hδs hs
  set η := min (f δ - δ) (f s - s) with hη
  have hηpos : 0 < η := lt_min (by linarith) (by linarith)
  have hstep : ∀ t ∈ Icc δ s, t + η ≤ f t := by
    intro t ht
    have hg : ConcaveOn ℝ (Ici 0) (f - id) := hf.sub (convexOn_id (convex_Ici 0))
    have := hg.ge_on_segment (show δ ∈ Ici (0 : ℝ) from hδ.le)
      (show s ∈ Ici (0 : ℝ) from hδ.le.trans hδs) (by rwa [segment_eq_Icc hδs])
    simp only [Pi.sub_apply, id] at this
    linarith
  by_contra hnot
  push Not at hnot
  have hgrow : ∀ k : ℕ, δ + k * η ≤ f^[k] δ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        have hmem : f^[k] δ ∈ Icc δ s :=
          ⟨le_trans (by nlinarith [hηpos.le, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) ih, hnot k⟩
        have := hstep _ hmem
        push_cast
        linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (s / η)
  have := (hgrow k).trans (hnot k)
  rw [div_lt_iff₀ hηpos] at hk
  linarith

/-- **Iterates below a fixed point.**  Let `f` be a concave, nondecreasing self-map of `[0, ∞)`
with a positive fixed point `p`, not the identity on `[0, p]`.  Then the iterates of `f` from
every `δ ∈ (0, p]` increase to `p`. -/
theorem tendsto_iterate_of_not_eqOn {f : ℝ → ℝ} (hf : IsConcaveMonotoneSelfMap f) {p δ : ℝ}
    (hp : f p = p) (hid : ¬EqOn f id (Icc 0 p)) (hδ : 0 < δ) (hδp : δ ≤ p) :
    Tendsto (fun k => f^[k] δ) atTop (𝓝 p) := by
  have h0 : 0 ≤ f 0 := hf.mapsTo (mem_Ici.2 le_rfl)
  have hbound : ∀ k : ℕ, f^[k] δ ∈ Icc 0 p := by
    intro k
    induction k with
    | zero => exact ⟨hδ.le, hδp⟩
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact ⟨hf.mapsTo ih.1, hp ▸ hf.monotoneOn ih.1 (ih.1.trans ih.2) ih.2⟩
  have hmonoseq : Monotone fun k => f^[k] δ := monotone_nat_of_le_succ fun k => by
    rw [Function.iterate_succ_apply']
    exact le_apply_of_mem_Icc hf.concaveOn h0 hp.ge (hbound k)
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc =>
    Eventually.of_forall fun k => (hbound k).2.trans_lt hc⟩
  rcases hδp.eq_or_lt with rfl | hδp
  · exact Eventually.of_forall fun k => hc.trans_le (hmonoseq (Nat.zero_le k))
  have hmax : 0 < max c δ := hδ.trans_le (le_max_right _ _)
  obtain ⟨k₀, hk₀⟩ := exists_lt_iterate hf.concaveOn h0 hδ
    (lt_apply_of_not_eqOn hf.concaveOn h0 hp.ge hid hmax (max_lt hc hδp))
  exact eventually_atTop.2 ⟨k₀, fun k hk =>
    (le_max_left c δ).trans_lt (hk₀.trans_le (hmonoseq hk))⟩

end ConcaveCrossing

/-! ### Orbits of the Bellman operator -/

namespace Transport

open ConcaveCrossing

universe uV uE uF

variable {V : Type uV} {E : Type uE} {G : EdgeGraph V E}

section General

variable {Fiber : V → Type uF}

/-- **Pruning closed walks.**  With monotone edge maps, if every nonempty closed walk with edges
in `Q` has a holonomy below the identity, then every walk with edges in `Q` transports each
point below some walk with the same endpoints, pairwise distinct vertices, and edges among its
own. -/
theorem exists_nodup_walkMap_le [∀ vertex, Preorder (Fiber vertex)] {T : Transport G Fiber}
    (hmono : T.IsMonotone) {Q : E → Prop}
    (hcycle : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ edge ∈ cycle.edges, Q edge) → ∀ point, T.holonomy cycle point ≤ point)
    {start finish : V} (walk : G.Walk start finish) (hwalk : ∀ edge ∈ walk.edges, Q edge)
    (point : Fiber start) :
    ∃ pruned : G.Walk start finish, pruned.visited.Nodup ∧ pruned.edges ⊆ walk.edges ∧
      T.walkMap walk point ≤ T.walkMap pruned point := by
  suffices key : ∀ (n : ℕ) (finish : V) (walk : G.Walk start finish), walk.length = n →
      (∀ edge ∈ walk.edges, Q edge) → ∃ pruned : G.Walk start finish, pruned.visited.Nodup ∧
        pruned.edges ⊆ walk.edges ∧ T.walkMap walk point ≤ T.walkMap pruned point from
    key _ finish walk rfl hwalk
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro finish walk hlength hwalk
    by_cases hnodup : walk.visited.Nodup
    · exact ⟨walk, hnodup, List.Subset.refl _, le_rfl⟩
    obtain ⟨vertex, before, cycle, after, hpos, hedges⟩ :=
      walk.exists_closedSubwalk_of_not_nodup hnodup
    have hwalk' : walk = (before.append cycle).append after := EdgeGraph.Walk.ext (by
      rw [hedges, EdgeGraph.Walk.edges_append, EdgeGraph.Walk.edges_append])
    have hsub : (before.append after).edges ⊆ walk.edges := by
      intro edge hedge
      rw [EdgeGraph.Walk.edges_append, List.mem_append] at hedge
      rw [hedges, List.mem_append, List.mem_append]
      rcases hedge with hedge | hedge
      · exact Or.inl (Or.inl hedge)
      · exact Or.inr hedge
    have hshort : (before.append after).length < n := by
      have hcongr := congrArg List.length hedges
      simp only [EdgeGraph.Walk.edges_length, List.length_append] at hcongr
      rw [EdgeGraph.Walk.length_append]
      omega
    obtain ⟨pruned, hpruned, hpsub, hle⟩ :=
      ih _ hshort finish (before.append after) rfl fun edge hedge => hwalk edge (hsub hedge)
    refine ⟨pruned, hpruned, fun edge hedge => hsub (hpsub hedge), le_trans ?_ hle⟩
    rw [hwalk', walkMap_append, walkMap_append, walkMap_append]
    exact hmono.walkMap after (hcycle vertex cycle hpos (fun edge hedge => hwalk edge (by
      rw [hedges, List.mem_append, List.mem_append]
      exact Or.inl (Or.inr hedge))) _)

variable [∀ vertex, CompleteLattice (Fiber vertex)] {T : Transport G Fiber}

/-- With monotone edge maps, iterating the Bellman operator as many times as a walk has edges
dominates the transport of the start value along the walk. -/
theorem walkMap_le_bellman_iterate (hmono : T.IsMonotone) (lower family : ∀ vertex, Fiber vertex)
    {start finish : V} (walk : G.Walk start finish) :
    T.walkMap walk (family start) ≤ (T.bellman lower)^[walk.length] family finish := by
  induction walk with
  | nil => exact le_rfl
  | concat edge walk ih =>
      rw [walkMap_concat, EdgeGraph.Walk.length_concat, Function.iterate_succ_apply']
      exact (hmono edge ih).trans ((edgeMap_le_incomingSup _ edge).trans
        ((le_sup_right : T.incomingSup _ ≤ T.bellman lower _) _))

/-- With monotone edge maps, `k` turns of a closed walk of length `L` are dominated by `k * L`
iterations of the Bellman operator at the base. -/
theorem holonomy_iterate_le_bellman_iterate (hmono : T.IsMonotone)
    (lower family : ∀ vertex, Fiber vertex) {base : V} (cycle : G.Walk base base) (k : ℕ) :
    (T.holonomy cycle)^[k] (family base) ≤
      (T.bellman lower)^[k * cycle.length] family base := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply]
      exact (hmono.walkMap cycle ih).trans (walkMap_le_bellman_iterate hmono lower _ cycle)

end General

/-- A join over a finite index of maps into `[0, ∞]` continuous at a point is continuous
there. -/
private theorem continuousAt_iSup_of_finite {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {g : ι → X → ℝ≥0∞} {x : X} (hg : ∀ i, ContinuousAt (g i) x) :
    ContinuousAt (fun y => ⨆ i, g i y) x := by
  have := Fintype.ofFinite ι
  simp only [← Finset.sup_univ_eq_iSup]
  exact ContinuousAt.finset_sup_apply fun i _ => hg i

/-- Over a finite index, a positive multiple of each of finitely many values below `⊤` bounds
each of them, with a common finite factor at least `1`. -/
private theorem exists_le_mul {ι : Type*} [Finite ι] (a b : ι → ℝ≥0∞) (ha : ∀ i, a i ≠ ⊤)
    (hb0 : ∀ i, b i ≠ 0) (hbtop : ∀ i, b i ≠ ⊤) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ 1 ≤ c ∧ ∀ i, a i ≤ c * b i := by
  refine ⟨1 ⊔ ⨆ i, a i / b i, ?_, le_sup_left, fun i => ?_⟩
  · refine (sup_lt_iff.2 ⟨ENNReal.one_lt_top, ?_⟩).ne
    cases isEmpty_or_nonempty ι with
    | inl _ => simp
    | inr _ =>
        obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => a i / b i)
        rw [← hi]
        exact lt_top_iff_ne_top.2 (ENNReal.div_ne_top (ha i) (hb0 i))
  · calc a i = a i / b i * b i := (ENNReal.div_mul_cancel (hb0 i) (hbtop i)).symm
      _ ≤ _ := mul_le_mul_left (le_sup_of_le_right (le_iSup (fun i => a i / b i) i)) _

variable {T : Transport G fun _ : V => ℝ≥0∞} {R : Transport G fun _ : V => ℝ}

/-- The join of a family transported along the walks with edges in `Q` and pairwise distinct
vertices. -/
private def prunedClosure (T : Transport G fun _ : V => ℝ≥0∞) (Q : E → Prop)
    (family : V → ℝ≥0∞) (vertex : V) : ℝ≥0∞ :=
  ⨆ walk : (Σ start : V, {walk : G.Walk start vertex //
      walk.visited.Nodup ∧ ∀ edge ∈ walk.edges, Q edge}),
    T.walkMap walk.2.1 (family walk.1)

/-- Walks with pairwise distinct vertices between two vertices are finitely many. -/
private theorem finite_nodupWalks [Finite E] (Q : E → Prop) (start finish : V) :
    Finite {walk : G.Walk start finish // walk.visited.Nodup ∧ ∀ edge ∈ walk.edges, Q edge} := by
  have := Fintype.ofFinite E
  have : Finite {l : List E // l.length ≤ Fintype.card E} :=
    (List.finite_length_le E _).to_subtype
  exact Finite.of_injective (fun walk => (⟨walk.1.edges,
      (walk.1.edges_nodup_of_visited_nodup walk.2.1).length_le_card⟩ :
        {l : List E // l.length ≤ Fintype.card E}))
    fun walk walk' h => Subtype.ext (EdgeGraph.Walk.ext (congrArg Subtype.val h))

private theorem le_prunedClosure (Q : E → Prop) (family : V → ℝ≥0∞) :
    family ≤ prunedClosure T Q family := fun vertex =>
  le_iSup_of_le (⟨vertex, .nil, List.nodup_singleton _, by simp⟩ :
    (Σ start : V, {walk : G.Walk start vertex //
      walk.visited.Nodup ∧ ∀ edge ∈ walk.edges, Q edge})) le_rfl

private theorem prunedClosure_le (hmono : T.IsMonotone) (Q : E → Prop) {family y : V → ℝ≥0∞}
    (hy : T.IsLaxSection y) (hle : family ≤ y) : prunedClosure T Q family ≤ y := fun _ =>
  iSup_le fun walk => (hmono.walkMap walk.2.1 (hle walk.1)).trans (hy.walkMap_le hmono _)

namespace IsConcaveOnFinite

/-- Edge maps send finite values to finite values. -/
theorem edgeMap_ne_top (hT : IsConcaveOnFinite T R) (edge : E) {x : ℝ≥0∞} (hx : x ≠ ⊤) :
    T.edgeMap edge x ≠ ⊤ := by
  rw [← ENNReal.ofReal_toReal hx, hT.edgeMap_ofReal edge ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_ne_top

/-- Walk maps send finite values to finite values. -/
theorem walkMap_ne_top (hT : IsConcaveOnFinite T R) {start finish : V}
    (walk : G.Walk start finish) {x : ℝ≥0∞} (hx : x ≠ ⊤) : T.walkMap walk x ≠ ⊤ := by
  rw [← ENNReal.ofReal_toReal hx, hT.walkMap_ofReal walk ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_ne_top

/-- Iterated holonomies agree on finite values with the iterated real holonomies. -/
theorem holonomy_iterate_ofReal (hT : IsConcaveOnFinite T R) {base : V}
    (cycle : G.Walk base base) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (T.holonomy cycle)^[k] (ENNReal.ofReal x) = ENNReal.ofReal ((R.holonomy cycle)^[k] x) := by
  have hcycle := hT.isConcaveMonotoneSelfMap_walkMap cycle
  have hmaps : ∀ k : ℕ, 0 ≤ (R.holonomy cycle)^[k] x := by
    intro k
    induction k with
    | zero => exact hx
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact hcycle.mapsTo ih
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, holonomy,
        hT.walkMap_ofReal cycle (hmaps k), holonomy]

/-- An edge map that vanishes at a positive finite value vanishes at every finite value. -/
theorem edgeMap_eq_zero_of_edgeMap_eq_zero (hT : IsConcaveOnFinite T R) {edge : E}
    {a : ℝ≥0∞} (ha0 : a ≠ 0) (hatop : a ≠ ⊤) (hzero : T.edgeMap edge a = 0) {x : ℝ≥0∞}
    (hx : x ≠ ⊤) : T.edgeMap edge x = 0 := by
  have hR := hT.isConcaveMonotoneSelfMap edge
  have hpos : 0 < a.toReal := ENNReal.toReal_pos ha0 hatop
  rw [← ENNReal.ofReal_toReal hatop, hT.edgeMap_ofReal edge hpos.le,
    ENNReal.ofReal_eq_zero] at hzero
  rw [← ENNReal.ofReal_toReal hx, hT.edgeMap_ofReal edge ENNReal.toReal_nonneg,
    eq_zero_of_apply_eq_zero hR hpos (le_antisymm hzero (hR.mapsTo hpos.le))
      ENNReal.toReal_nonneg, ENNReal.ofReal_zero]

/-- **Edges into the zero set.**  An edge from a vertex where a lax section is positive and
finite to a vertex where it vanishes has an edge map vanishing at every finite value. -/
theorem edgeMap_eq_zero_of_isLaxSection (hT : IsConcaveOnFinite T R) {y : V → ℝ≥0∞}
    (hy : T.IsLaxSection y) {edge : E} (hsource : y (G.source edge) ≠ 0)
    (hfin : y (G.source edge) ≠ ⊤) (htarget : y (G.target edge) = 0) {x : ℝ≥0∞} (hx : x ≠ ⊤) :
    T.edgeMap edge x = 0 :=
  hT.edgeMap_eq_zero_of_edgeMap_eq_zero hsource hfin
    (le_antisymm ((hy edge).trans htarget.le) zero_le) hx

/-- **Concave scaling.**  Scaling the input of an edge map by `t ≤ 1` scales its value by at
least `t`. -/
theorem mul_edgeMap_le (hT : IsConcaveOnFinite T R) (edge : E) {t : ℝ≥0∞} (ht : t ≤ 1)
    (x : ℝ≥0∞) : t * T.edgeMap edge x ≤ T.edgeMap edge (t * x) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  rcases eq_or_ne x ⊤ with rfl | hx
  · rw [ENNReal.mul_top ht0]
    exact mul_le_of_le_one_left zero_le ht
  have httop : t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ht
  obtain ⟨t', ht', rfl⟩ : ∃ t' : ℝ, 0 ≤ t' ∧ ENNReal.ofReal t' = t :=
    ⟨t.toReal, ENNReal.toReal_nonneg, ENNReal.ofReal_toReal httop⟩
  obtain ⟨x', hx', rfl⟩ : ∃ x' : ℝ, 0 ≤ x' ∧ ENNReal.ofReal x' = x :=
    ⟨x.toReal, ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx⟩
  have hR := hT.isConcaveMonotoneSelfMap edge
  rw [← ENNReal.ofReal_mul ht', hT.edgeMap_ofReal edge hx',
    hT.edgeMap_ofReal edge (mul_nonneg ht' hx'), ← ENNReal.ofReal_mul ht']
  exact ENNReal.ofReal_le_ofReal (mul_apply_le_apply_mul hR.concaveOn
    (hR.mapsTo (mem_Ici.2 le_rfl)) ht' (ENNReal.ofReal_le_one.1 ht) hx')

/-- **Subhomogeneity.**  Scaling the input of an edge map by a finite `c ≥ 1` scales its value
by at most `c`. -/
theorem edgeMap_mul_le (hT : IsConcaveOnFinite T R) (edge : E) {c : ℝ≥0∞} (hc : 1 ≤ c)
    (hctop : c ≠ ⊤) (x : ℝ≥0∞) : T.edgeMap edge (c * x) ≤ c * T.edgeMap edge x := by
  have hc0 : c ≠ 0 := (zero_lt_one.trans_le hc).ne'
  have h := hT.mul_edgeMap_le edge (ENNReal.inv_le_one.2 hc) (c * x)
  rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul] at h
  calc T.edgeMap edge (c * x) = c * (c⁻¹ * T.edgeMap edge (c * x)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hctop, one_mul]
    _ ≤ c * T.edgeMap edge x := mul_le_mul_right h c

/-- **Concave scaling of the Bellman operator.**  For `t ≤ 1`, the Bellman operator at `t • x`
is at least `t` times its value at `x`. -/
theorem smul_bellman_le (hT : IsConcaveOnFinite T R) {t : ℝ≥0∞} (ht : t ≤ 1)
    (lower family : V → ℝ≥0∞) : t • T.bellman lower family ≤ T.bellman lower (t • family) := by
  intro vertex
  change t * (lower vertex ⊔ T.incomingSup family vertex) ≤
    lower vertex ⊔ T.incomingSup (t • family) vertex
  rw [(show Monotone (t * ·) from fun _ _ h => mul_le_mul_right h t).map_max]
  refine sup_le_sup (mul_le_of_le_one_left zero_le ht) ?_
  simp only [incomingSup, fiberCast_const, ENNReal.mul_iSup, Pi.smul_apply, smul_eq_mul]
  exact iSup_mono fun edge => hT.mul_edgeMap_le edge.1 ht _

/-- A closed walk whose real holonomy has slope at zero at most `1` has a holonomy below the
identity. -/
theorem holonomy_le_of_slopeAtZero_le_one (hT : IsConcaveOnFinite T R) {base : V}
    (cycle : G.Walk base base) (hslope : slopeAtZero (R.holonomy cycle) ≤ 1) (x : ℝ≥0∞) :
    T.holonomy cycle x ≤ x := by
  rcases eq_or_ne x ⊤ with rfl | hx
  · exact le_top
  have hcycle := hT.isConcaveMonotoneSelfMap_walkMap cycle
  have hle :=
    (slopeAtZero_le_one_iff_forall_le hcycle.concaveOn fun s hs => hcycle.mapsTo hs).1 hslope
    x.toReal ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_toReal hx, holonomy, hT.walkMap_ofReal cycle ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal hle

/-- Edge maps are continuous at finite values when the real edge maps are continuous. -/
theorem continuousAt_edgeMap (hT : IsConcaveOnFinite T R) {edge : E}
    (hcont : ContinuousOn (R.edgeMap edge) (Ici 0)) {x : ℝ≥0∞} (hx : x ≠ ⊤) :
    ContinuousAt (T.edgeMap edge) x := by
  have heq : (fun z => ENNReal.ofReal (R.edgeMap edge z.toReal)) =ᶠ[𝓝 x] T.edgeMap edge := by
    filter_upwards [ENNReal.isOpen_ne_top.mem_nhds hx] with z hz
    rw [← hT.edgeMap_ofReal edge ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hz]
  refine ContinuousAt.congr ?_ heq
  have htoReal : Tendsto ENNReal.toReal (𝓝 x) (𝓝[Ici 0] x.toReal) :=
    tendsto_nhdsWithin_iff.2 ⟨ENNReal.tendsto_toReal hx,
      Eventually.of_forall fun _ => ENNReal.toReal_nonneg⟩
  exact (ENNReal.continuous_ofReal.tendsto _).comp
    ((hcont _ ENNReal.toReal_nonneg).tendsto.comp htoReal)

/-- Walk maps are continuous at finite values when the real edge maps are continuous. -/
theorem continuousAt_walkMap (hT : IsConcaveOnFinite T R)
    (hcont : ∀ edge, ContinuousOn (R.edgeMap edge) (Ici 0)) {start finish : V}
    (walk : G.Walk start finish) {x : ℝ≥0∞} (hx : x ≠ ⊤) : ContinuousAt (T.walkMap walk) x := by
  induction walk with
  | nil => exact continuousAt_id
  | concat edge walk ih =>
      exact (hT.continuousAt_edgeMap (hcont edge) (hT.walkMap_ne_top walk hx)).comp ih

/-- **Continuity of the Bellman operator.**  With finitely many edges and continuous real edge
maps, the Bellman operator is continuous at every finite family. -/
theorem continuousAt_bellman [Finite E] (hT : IsConcaveOnFinite T R)
    (hcont : ∀ edge, ContinuousOn (R.edgeMap edge) (Ici 0)) (lower : V → ℝ≥0∞)
    {family : V → ℝ≥0∞} (hfamily : ∀ vertex, family vertex ≠ ⊤) :
    ContinuousAt (T.bellman lower) family := by
  refine continuousAt_pi.2 fun vertex => ?_
  change ContinuousAt (fun x : V → ℝ≥0∞ => lower vertex ⊔ T.incomingSup x vertex) family
  refine continuousAt_const.sup ?_
  simp only [incomingSup, fiberCast_const]
  exact continuousAt_iSup_of_finite fun edge =>
    (hT.continuousAt_edgeMap (hcont edge.1) (hfamily (G.source edge.1))).comp
      (f := fun x : V → ℝ≥0∞ => x (G.source edge.1)) (continuous_apply _).continuousAt

/-- **Joins commute with the Bellman operator.**  With monotone edge maps whose real parts are
continuous, the Bellman operator commutes with the join of a nonempty family whose join is
finite. -/
theorem bellman_iSup (hmono : T.IsMonotone) (hT : IsConcaveOnFinite T R)
    (hcont : ∀ edge, ContinuousOn (R.edgeMap edge) (Ici 0)) (lower : V → ℝ≥0∞) {ι : Sort*}
    [Nonempty ι] {family : ι → V → ℝ≥0∞} (hfin : ∀ vertex, (⨆ i, family i) vertex ≠ ⊤) :
    T.bellman lower (⨆ i, family i) = ⨆ i, T.bellman lower (family i) := by
  funext vertex
  have hedge : ∀ edge : E, T.edgeMap edge (⨆ i, family i (G.source edge)) =
      ⨆ i, T.edgeMap edge (family i (G.source edge)) := fun edge =>
    Monotone.map_ciSup_of_continuousAt (hT.continuousAt_edgeMap (hcont edge)
      (by simpa only [iSup_apply] using hfin (G.source edge))) (hmono edge)
  change lower vertex ⊔ T.incomingSup (⨆ i, family i) vertex =
    (⨆ i, T.bellman lower (family i)) vertex
  rw [iSup_apply]
  change _ = ⨆ i, (lower vertex ⊔ T.incomingSup (family i) vertex)
  rw [← sup_iSup]
  congr 1
  simp only [incomingSup, fiberCast_const, iSup_apply, hedge]
  exact iSup_comm

/-! ### The zero-set majorant -/

private theorem prunedClosure_ne_top [Finite V] [Finite E] (hT : IsConcaveOnFinite T R)
    (Q : E → Prop) {family : V → ℝ≥0∞} (hfamily : ∀ vertex, family vertex ≠ ⊤) (vertex : V) :
    prunedClosure T Q family vertex ≠ ⊤ := by
  have := fun start => finite_nodupWalks (G := G) Q start vertex
  have : Nonempty (Σ start : V, {walk : G.Walk start vertex //
      walk.visited.Nodup ∧ ∀ edge ∈ walk.edges, Q edge}) :=
    ⟨⟨vertex, .nil, List.nodup_singleton _, by simp⟩⟩
  obtain ⟨walk, hwalk⟩ := exists_eq_ciSup_of_finite (f := fun walk : (Σ start : V,
    {walk : G.Walk start vertex // walk.visited.Nodup ∧ ∀ edge ∈ walk.edges, Q edge}) =>
      T.walkMap walk.2.1 (family walk.1))
  rw [prunedClosure, ← hwalk]
  exact hT.walkMap_ne_top _ (hfamily _)

private theorem edgeMap_prunedClosure_le [Finite V] [Finite E] (hmono : T.IsMonotone)
    {Q : E → Prop}
    (hcycle : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ edge ∈ cycle.edges, Q edge) → ∀ point, T.holonomy cycle point ≤ point)
    (family : V → ℝ≥0∞) {edge : E} (hedge : Q edge) :
    T.edgeMap edge (prunedClosure T Q family (G.source edge)) ≤
      prunedClosure T Q family (G.target edge) := by
  have := fun start => finite_nodupWalks (G := G) Q start (G.source edge)
  have : Nonempty (Σ start : V, {walk : G.Walk start (G.source edge) //
      walk.visited.Nodup ∧ ∀ edge ∈ walk.edges, Q edge}) :=
    ⟨⟨G.source edge, .nil, List.nodup_singleton _, by simp⟩⟩
  obtain ⟨⟨start, walk, hnodup₀, hwalk⟩, hmax⟩ := exists_eq_ciSup_of_finite (f := fun walk :
    (Σ start : V, {walk : G.Walk start (G.source edge) //
      walk.visited.Nodup ∧ ∀ edge ∈ walk.edges, Q edge}) => T.walkMap walk.2.1 (family walk.1))
  rw [prunedClosure, ← hmax]
  have hQ : ∀ e ∈ (walk.concat edge).edges, Q e := by
    intro e he
    rw [EdgeGraph.Walk.edges_concat, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hwalk e he
    · exact hedge
  obtain ⟨pruned, hnodup, hsub, hle⟩ :=
    exists_nodup_walkMap_le hmono hcycle (walk.concat edge) hQ (family start)
  exact hle.trans (le_iSup_of_le (⟨start, pruned, hnodup, fun e he => hQ e (hsub he)⟩ :
    (Σ start : V, {walk : G.Walk start (G.target edge) //
      walk.visited.Nodup ∧ ∀ edge ∈ walk.edges, Q edge})) le_rfl)

private theorem continuousAt_prunedClosure [Finite V] [Finite E] (hT : IsConcaveOnFinite T R)
    (hcont : ∀ edge, ContinuousOn (R.edgeMap edge) (Ici 0)) (Q : E → Prop)
    {family : V → ℝ≥0∞} (hfamily : ∀ vertex, family vertex ≠ ⊤) :
    ContinuousAt (prunedClosure T Q) family := by
  refine continuousAt_pi.2 fun vertex => ?_
  have := fun start => finite_nodupWalks (G := G) Q start vertex
  exact continuousAt_iSup_of_finite fun walk =>
    (hT.continuousAt_walkMap hcont walk.2.1 (hfamily walk.1)).comp
      (f := fun x : V → ℝ≥0∞ => x walk.1) (continuous_apply _).continuousAt

/-- **Pre-fixed points from a scaled fixed point.**  Let `y` be a finite Bellman pre-fixed point
and `K` a finite family that is a lax section on the edges inside the zero set of `y`.  For a
finite `c ≥ 1` with `c • y` above the image of `K` along every edge into the support of `y`, the
family `c • y ⊔ K` is a Bellman pre-fixed point. -/
private theorem bellman_smul_sup_le (hmono : T.IsMonotone) (hT : IsConcaveOnFinite T R)
    {lower y K : V → ℝ≥0∞} (hy : T.bellman lower y ≤ y) (hyfin : ∀ vertex, y vertex ≠ ⊤)
    (hKfin : ∀ vertex, K vertex ≠ ⊤)
    (hK : ∀ edge, y (G.source edge) = 0 → y (G.target edge) = 0 →
      T.edgeMap edge (K (G.source edge)) ≤ K (G.target edge))
    {c : ℝ≥0∞} (hc : 1 ≤ c) (hctop : c ≠ ⊤)
    (hcK : ∀ edge, y (G.target edge) ≠ 0 →
      T.edgeMap edge (K (G.source edge)) ≤ c * y (G.target edge)) :
    T.bellman lower (c • y ⊔ K) ≤ c • y ⊔ K := by
  obtain ⟨hlower, hlax⟩ := bellman_le_iff.1 hy
  refine bellman_le_iff.2 ⟨fun vertex => (hlower vertex).trans
    (le_sup_of_le_left (le_mul_of_one_le_left zero_le hc)), fun edge => ?_⟩
  simp only [Pi.sup_apply, Pi.smul_apply, smul_eq_mul]
  rw [(hmono edge).map_max]
  by_cases htarget : y (G.target edge) = 0
  · by_cases hsource : y (G.source edge) = 0
    · refine sup_le ?_ (le_sup_of_le_right (hK edge hsource htarget))
      calc T.edgeMap edge (c * y (G.source edge)) = T.edgeMap edge (y (G.source edge)) := by
            rw [hsource, mul_zero]
        _ ≤ y (G.target edge) := hlax edge
        _ = 0 := htarget
        _ ≤ _ := zero_le
    · rw [hT.edgeMap_eq_zero_of_isLaxSection hlax hsource (hyfin _) htarget
          (ENNReal.mul_ne_top hctop (hyfin _)),
        hT.edgeMap_eq_zero_of_isLaxSection hlax hsource (hyfin _) htarget (hKfin _)]
      exact sup_le zero_le zero_le
  · refine sup_le (le_sup_of_le_left ?_) (le_sup_of_le_left (hcK edge htarget))
    exact (hT.edgeMap_mul_le edge hc hctop _).trans (mul_le_mul_right (hlax edge) c)

/-! ### Selection by slopes at zero and global attraction -/

/-- A zero-set condition on slopes at zero gives the zero-set condition of the selection theorem: if
every nonempty closed walk inside the zero set of `y` has a real holonomy of slope at zero at most
`1`, then the real holonomy of every nonempty closed walk inside the zero set of a family `z`
vanishing only where `y` does is the identity below each of its post-fixed points. -/
theorem eqOn_id_of_slopeAtZero_le_one (hT : IsConcaveOnFinite T R) {y z : V → ℝ≥0∞}
    (hslope : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ edge ∈ cycle.edges, y (G.source edge) = 0) → slopeAtZero (R.holonomy cycle) ≤ 1)
    (hzy : ∀ vertex, z vertex = 0 → y vertex = 0) {base : V} (cycle : G.Walk base base)
    (hpos : 0 < cycle.length) (hzero : ∀ edge ∈ cycle.edges, z (G.source edge) = 0) {p : ℝ}
    (hp : p ≤ R.holonomy cycle p) : EqOn (R.holonomy cycle) id (Icc 0 p) := by
  have hcycle := hT.isConcaveMonotoneSelfMap_walkMap cycle
  exact ConcaveCrossing.eqOn_id_of_slopeAtZero_le_one hcycle.concaveOn
    (fun s hs => hcycle.mapsTo hs)
    (hslope base cycle hpos fun edge hedge => hzy _ (hzero edge hedge)) hp

/-- **Selection by slopes at zero.**  Let `T` be a monotone transport with fibers `[0, ∞]`, concave
on finite values, with finitely many edges, and suppose no finite Bellman fixed point `w` has a
nonempty tight closed walk, with value of `w` at its base above the least fixed point, whose
real holonomy is the identity on `[0, w base]`.  A finite Bellman fixed point all of whose
nonempty closed walks inside its zero set have real holonomies of slope at zero at most `1` is the
greatest finite Bellman fixed point. -/
theorem isGreatest_of_slopeAtZero_le_one [Finite E] (hmono : T.IsMonotone)
    (hT : IsConcaveOnFinite T R) {lower y : V → ℝ≥0∞}
    (hray : ∀ w, T.bellman lower w = w → (∀ vertex, w vertex ≠ ⊤) →
      ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ edge ∈ cycle.edges, T.IsTightAt w edge) → T.leastLaxMajorant lower base < w base →
      ¬EqOn (R.holonomy cycle) id (Icc 0 (w base).toReal))
    (hy : T.bellman lower y = y) (hyfin : ∀ vertex, y vertex ≠ ⊤)
    (hslope : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ edge ∈ cycle.edges, y (G.source edge) = 0) → slopeAtZero (R.holonomy cycle) ≤ 1) :
    IsGreatest {w | T.bellman lower w = w ∧ ∀ vertex, w vertex ≠ ⊤} y :=
  hT.isGreatest_of_eqOn_id hmono hray hy hyfin fun _ cycle hpos hzero _ _ hfixed =>
    hT.eqOn_id_of_slopeAtZero_le_one hslope (fun _ h => h) cycle hpos hzero hfixed.ge

/-- **Global attraction.**  Let `T` be a monotone transport with fibers `[0, ∞]`, concave on
finite values with continuous real edge maps, on finitely many vertices and edges, and suppose
no finite Bellman fixed point `w` has a nonempty tight closed walk, with value of `w` at its base
above the least fixed point, whose real holonomy is the identity on `[0, w base]`.  Let `y` be a
finite Bellman fixed point all of whose nonempty closed walks inside its zero set have real
holonomies of slope at zero at most `1`.  Then the orbit under the Bellman operator of every finite
family positive wherever `y` is positive converges to `y`.

The orbit lies between the orbit of `t • y`, which increases for `t ≤ 1` by concavity, and the
orbit of a pre-fixed point `c • y ⊔ K`, which decreases; here `K` is the join of the starting
family transported along walks inside the zero set of `y` with pairwise distinct vertices, a
lax section there because closed walks of slope at zero at most `1` can be pruned.  Both monotone
orbits converge to finite fixed points by continuity, and the selection theorem forces both limits
to be `y`. -/
theorem tendsto_bellman_iterate [Finite V] [Finite E] (hmono : T.IsMonotone)
    (hT : IsConcaveOnFinite T R) (hcont : ∀ edge, ContinuousOn (R.edgeMap edge) (Ici 0))
    {lower y x : V → ℝ≥0∞}
    (hray : ∀ w, T.bellman lower w = w → (∀ vertex, w vertex ≠ ⊤) →
      ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ edge ∈ cycle.edges, T.IsTightAt w edge) → T.leastLaxMajorant lower base < w base →
      ¬EqOn (R.holonomy cycle) id (Icc 0 (w base).toReal))
    (hy : T.bellman lower y = y) (hyfin : ∀ vertex, y vertex ≠ ⊤)
    (hslope : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ edge ∈ cycle.edges, y (G.source edge) = 0) → slopeAtZero (R.holonomy cycle) ≤ 1)
    (hxfin : ∀ vertex, x vertex ≠ ⊤) (hxpos : ∀ vertex, y vertex ≠ 0 → x vertex ≠ 0) :
    Tendsto (fun n => (T.bellman lower)^[n] x) atTop (𝓝 y) := by
  set B := T.bellman lower with hB
  have hBmono : Monotone B := hmono.monotone_bellman lower
  have hgreat := hT.isGreatest_of_slopeAtZero_le_one hmono hray hy hyfin hslope
  -- The increasing orbit of `t • y`.
  obtain ⟨c₀, hc₀top, hc₀, hyx⟩ := exists_le_mul (fun v : {v // y v ≠ 0} => y v)
    (fun v => x v) (fun v => hyfin v) (fun v => hxpos v v.2) (fun v => hxfin v)
  have hc₀0 : c₀ ≠ 0 := (zero_lt_one.trans_le hc₀).ne'
  set t := c₀⁻¹ with ht
  have ht0 : t ≠ 0 := ENNReal.inv_ne_zero.2 hc₀top
  have ht1 : t ≤ 1 := ENNReal.inv_le_one.2 hc₀
  have htx : t • y ≤ x := by
    intro v
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hv : y v = 0
    · rw [hv, mul_zero]
      exact zero_le
    · calc t * y v ≤ t * (c₀ * x v) := mul_le_mul_right (hyx ⟨v, hv⟩) t
        _ = x v := by rw [← mul_assoc, ht, ENNReal.inv_mul_cancel hc₀0 hc₀top, one_mul]
  have hty : t • y ≤ y := fun v => mul_le_of_le_one_left zero_le ht1
  have htpost : t • y ≤ B (t • y) := by
    have h := hT.smul_bellman_le ht1 lower y
    rwa [← hB, hy] at h
  have hlowmono : Monotone fun n => B^[n] (t • y) := hBmono.monotone_iterate_of_le_map htpost
  have hlowle : ∀ n, B^[n] (t • y) ≤ y := fun n =>
    (hBmono.iterate n hty).trans_eq (Function.iterate_fixed hy n)
  set ℓ := ⨆ n, B^[n] (t • y) with hℓdef
  have hℓ : Tendsto (fun n => B^[n] (t • y)) atTop (𝓝 ℓ) := tendsto_atTop_iSup hlowmono
  have hℓy : ℓ ≤ y := iSup_le hlowle
  have hℓfin : ∀ v, ℓ v ≠ ⊤ := fun v => ne_top_of_le_ne_top (hyfin v) (hℓy v)
  have hℓfix : B ℓ = ℓ :=
    isFixedPt_of_tendsto_iterate hℓ (hT.continuousAt_bellman hcont lower hℓfin)
  have htℓ : t • y ≤ ℓ := le_iSup_of_le 0 le_rfl
  have hℓzero : ∀ v, ℓ v = 0 → y v = 0 := fun v hv => by
    have h := htℓ v
    rw [hv, Pi.smul_apply, smul_eq_mul, nonpos_iff_eq_zero, mul_eq_zero] at h
    exact h.resolve_left ht0
  have hyℓ : y ≤ ℓ := hT.le_of_bellman_eq_of_bellman_le_of_eqOn_id hmono hy hyfin
    (hray y hy hyfin) hℓfix.le fun _ cycle hpos hzero _ _ hfixed =>
      hT.eqOn_id_of_slopeAtZero_le_one hslope hℓzero cycle hpos hzero hfixed.ge
  have hℓeq : ℓ = y := le_antisymm hℓy hyℓ
  -- The decreasing orbit of a pre-fixed point above `x`.
  set Q : E → Prop := fun edge => y (G.source edge) = 0 ∧ y (G.target edge) = 0
  have hQcycle : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ edge ∈ cycle.edges, Q edge) → ∀ point, T.holonomy cycle point ≤ point :=
    fun base cycle hpos hQ => hT.holonomy_le_of_slopeAtZero_le_one cycle
      (hslope base cycle hpos fun edge hedge => (hQ edge hedge).1)
  set K := prunedClosure T Q x
  have hKfin : ∀ v, K v ≠ ⊤ := prunedClosure_ne_top hT Q hxfin
  have hKlax : ∀ edge, y (G.source edge) = 0 → y (G.target edge) = 0 →
      T.edgeMap edge (K (G.source edge)) ≤ K (G.target edge) := fun edge hs ht =>
    edgeMap_prunedClosure_le hmono hQcycle x ⟨hs, ht⟩
  obtain ⟨c₁, hc₁top, hc₁, -⟩ := exists_le_mul (fun v : {v // y v ≠ 0} => x v)
    (fun v => y v) (fun v => hxfin v) (fun v => v.2) (fun v => hyfin v)
  obtain ⟨c₂, hc₂top, -, hKc⟩ := exists_le_mul
    (fun e : {e // y (G.target e) ≠ 0} => T.edgeMap e (K (G.source e)))
    (fun e => y (G.target e)) (fun e => hT.edgeMap_ne_top _ (hKfin _)) (fun e => e.2)
    (fun e => hyfin _)
  set c := c₁ ⊔ c₂
  have hctop : c ≠ ⊤ := (sup_lt_iff.2 ⟨lt_top_iff_ne_top.2 hc₁top,
    lt_top_iff_ne_top.2 hc₂top⟩).ne
  have hc : 1 ≤ c := hc₁.trans le_sup_left
  set u := c • y ⊔ K
  have hu : B u ≤ u := bellman_smul_sup_le hmono hT hy.le hyfin hKfin hKlax hc hctop
    fun edge hedge => (hKc ⟨edge, hedge⟩).trans (mul_le_mul_left le_sup_right _)
  have hxu : x ≤ u := (le_prunedClosure Q x).trans le_sup_right
  have hyu : y ≤ u := fun v => le_sup_of_le_left (le_mul_of_one_le_left zero_le hc)
  have hufin : ∀ v, u v ≠ ⊤ := fun v => (sup_lt_iff.2
    ⟨lt_top_iff_ne_top.2 (ENNReal.mul_ne_top hctop (hyfin v)),
      lt_top_iff_ne_top.2 (hKfin v)⟩).ne
  have hupanti : Antitone fun n => B^[n] u := hBmono.antitone_iterate_of_map_le hu
  set ū := ⨅ n, B^[n] u with hūdef
  have hū : Tendsto (fun n => B^[n] u) atTop (𝓝 ū) := tendsto_atTop_iInf hupanti
  have hūu : ū ≤ u := iInf_le_of_le 0 le_rfl
  have hūfin : ∀ v, ū v ≠ ⊤ := fun v => ne_top_of_le_ne_top (hufin v) (hūu v)
  have hūfix : B ū = ū :=
    isFixedPt_of_tendsto_iterate hū (hT.continuousAt_bellman hcont lower hūfin)
  have hūy : ū ≤ y := hgreat.2 ⟨hūfix, hūfin⟩
  have hyū : y ≤ ū := le_iInf fun n =>
    (Function.iterate_fixed hy n).symm.le.trans (hBmono.iterate n hyu)
  have hūeq : ū = y := le_antisymm hūy hyū
  -- The squeeze.
  refine tendsto_pi_nhds.2 fun v => tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_pi_nhds.1 (hℓeq ▸ hℓ) v) (tendsto_pi_nhds.1 (hūeq ▸ hū) v)
    (fun n => hBmono.iterate n htx v) (fun n => hBmono.iterate n hxu v)

/-! ### Stability and instability -/

/-- **Growth along a closed walk.**  If a family has value at least `s ≥ 0` at the base of a
closed walk of length `L`, then after `k * L` iterations of the Bellman operator its value there
is at least the `k`-th iterate of the real holonomy at `s`. -/
theorem ofReal_holonomy_iterate_le_bellman_iterate (hmono : T.IsMonotone)
    (hT : IsConcaveOnFinite T R) (lower family : V → ℝ≥0∞) {base : V}
    (cycle : G.Walk base base) {s : ℝ} (hs : 0 ≤ s) (hfamily : ENNReal.ofReal s ≤ family base)
    (k : ℕ) :
    ENNReal.ofReal ((R.holonomy cycle)^[k] s) ≤
      (T.bellman lower)^[k * cycle.length] family base := by
  rw [← hT.holonomy_iterate_ofReal cycle k hs]
  exact ((show Monotone (T.holonomy cycle) from hmono.walkMap cycle).iterate k hfamily).trans
    (holonomy_iterate_le_bellman_iterate hmono lower family cycle k)

/-- **Instability.**  Let `y` vanish at the base of a closed walk whose real holonomy `h` has
`s < h s` for some `s > 0`.  Then `y` is not Lyapunov stable for the Bellman operator: from `y`
raised at the base to any `δ > 0`, the value at the base after `k` turns of the closed walk is at
least `h^[k] δ`, which eventually exceeds `s`. -/
theorem not_isLyapunovStable_bellman (hmono : T.IsMonotone) (hT : IsConcaveOnFinite T R)
    {lower y : V → ℝ≥0∞} {base : V} (hbase : y base = 0) (cycle : G.Walk base base) {s : ℝ}
    (hs : 0 < s) (hlt : s < R.holonomy cycle s) :
    ¬IsLyapunovStable (T.bellman lower) y := by
  classical
  intro hstable
  have hcycle := hT.isConcaveMonotoneSelfMap_walkMap cycle
  have hU : (fun x : V → ℝ≥0∞ => x base) ⁻¹' Iio (ENNReal.ofReal s) ∈ 𝓝 y :=
    (continuous_apply base).continuousAt
      (Iio_mem_nhds (by rw [hbase]; exact ENNReal.ofReal_pos.2 hs))
  have hpert : Tendsto (fun δ : ℝ => Function.update y base (ENNReal.ofReal δ)) (𝓝[>] 0)
      (𝓝 y) := by
    refine tendsto_pi_nhds.2 fun v => ?_
    by_cases hv : v = base
    · subst hv
      simp only [Function.update_self]
      rw [hbase, ← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (tendsto_id.mono_left nhdsWithin_le_nhds)
    · simp only [Function.update_of_ne hv]
      exact tendsto_const_nhds
  obtain ⟨δ, hδ, hδpos⟩ :=
    ((hpert.eventually (hstable _ hU)).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  obtain ⟨k, hk⟩ := exists_lt_iterate hcycle.concaveOn (hcycle.mapsTo (mem_Ici.2 le_rfl))
    (show 0 < δ from hδpos) hlt
  have hle := hT.ofReal_holonomy_iterate_le_bellman_iterate hmono lower
    (Function.update y base (ENNReal.ofReal δ)) cycle (le_of_lt hδpos) (by simp) k
  have hlt' : (T.bellman lower)^[k * cycle.length]
      (Function.update y base (ENNReal.ofReal δ)) base < ENNReal.ofReal s := hδ _
  exact lt_irrefl _ ((((ENNReal.ofReal_lt_ofReal_iff (hs.trans hk)).2 hk).trans_le hle).trans
    hlt')

/-- **Instability from a slope at zero above `1`.**  A family vanishing at the base of a closed walk
whose real holonomy has slope at zero above `1` is not Lyapunov stable for the Bellman operator. -/
theorem not_isLyapunovStable_bellman_of_one_lt_slopeAtZero (hmono : T.IsMonotone)
    (hT : IsConcaveOnFinite T R) {lower y : V → ℝ≥0∞} {base : V} (hbase : y base = 0)
    (cycle : G.Walk base base) (hslope : 1 < slopeAtZero (R.holonomy cycle)) :
    ¬IsLyapunovStable (T.bellman lower) y :=
  let ⟨_, hs, hlt⟩ := one_lt_slopeAtZero_iff.1 hslope
  hT.not_isLyapunovStable_bellman hmono hbase cycle hs hlt

/-- **Instability from an activating closed walk.**  A family vanishing at the base of a closed
walk whose real holonomy has a positive fixed point `p` and is not the identity on `[0, p]` is
not Lyapunov stable for the Bellman operator. -/
theorem not_isLyapunovStable_bellman_of_not_eqOn (hmono : T.IsMonotone)
    (hT : IsConcaveOnFinite T R) {lower y : V → ℝ≥0∞} {base : V} (hbase : y base = 0)
    (cycle : G.Walk base base) {p : ℝ} (hp : 0 < p) (hfixed : R.holonomy cycle p = p)
    (hid : ¬EqOn (R.holonomy cycle) id (Icc 0 p)) :
    ¬IsLyapunovStable (T.bellman lower) y := by
  have hcycle := hT.isConcaveMonotoneSelfMap_walkMap cycle
  exact hT.not_isLyapunovStable_bellman hmono hbase cycle (half_pos hp)
    (lt_apply_of_not_eqOn hcycle.concaveOn (hcycle.mapsTo (mem_Ici.2 le_rfl)) hfixed.ge hid
      (half_pos hp) (half_lt_self hp))

/-- **Only the greatest finite fixed point can be stable.**  Let `y` be a finite Bellman fixed
point such that no nonempty tight closed walk at `y`, with value of `y` at its base above the
least fixed point, has a real holonomy that is the identity on `[0, y base]`.  Every Bellman
pre-fixed point `w` not above `y` is not Lyapunov stable: by the selection theorem its zero set
contains an activating closed walk. -/
theorem not_isLyapunovStable_bellman_of_not_le [Finite E] (hmono : T.IsMonotone)
    (hT : IsConcaveOnFinite T R) {lower y w : V → ℝ≥0∞} (hy : T.bellman lower y = y)
    (hyfin : ∀ vertex, y vertex ≠ ⊤)
    (hray : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ edge ∈ cycle.edges, T.IsTightAt y edge) → T.leastLaxMajorant lower base < y base →
      ¬EqOn (R.holonomy cycle) id (Icc 0 (y base).toReal))
    (hw : T.bellman lower w ≤ w) (hle : ¬y ≤ w) : ¬IsLyapunovStable (T.bellman lower) w := by
  intro hstable
  refine hle (hT.le_of_bellman_eq_of_bellman_le_of_eqOn_id hmono hy hyfin hray hw
    fun base cycle hpos hzero p hp hfixed => ?_)
  by_contra hid
  have hne : cycle.edges ≠ [] :=
    List.ne_nil_of_length_pos (by rwa [EdgeGraph.Walk.edges_length])
  have hbase : w base = 0 := by
    have h := hzero _ (List.head_mem hne)
    rwa [EdgeGraph.Walk.source_head] at h
  exact hT.not_isLyapunovStable_bellman_of_not_eqOn hmono hbase cycle hp hfixed hid hstable

/-- **Lyapunov stability from the zero set.**  Let `T` be a monotone transport with fibers
`[0, ∞]`, concave on finite values with continuous real edge maps, on finitely many vertices and
edges.  A finite Bellman fixed point all of whose nonempty closed walks inside its zero set have
real holonomies of slope at zero at most `1` is Lyapunov stable.  Orbits near `y` stay above the
increasing orbit of `(1 - r) • y` and below the pre-fixed point `(1 + r) • y ⊔ K`, where `K` is
the starting family transported along walks inside the zero set with pairwise distinct
vertices, close to `y` by continuity. -/
theorem isLyapunovStable_bellman [Finite V] [Finite E] (hmono : T.IsMonotone)
    (hT : IsConcaveOnFinite T R) (hcont : ∀ edge, ContinuousOn (R.edgeMap edge) (Ici 0))
    {lower y : V → ℝ≥0∞} (hy : T.bellman lower y = y) (hyfin : ∀ vertex, y vertex ≠ ⊤)
    (hslope : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ edge ∈ cycle.edges, y (G.source edge) = 0) → slopeAtZero (R.holonomy cycle) ≤ 1) :
    IsLyapunovStable (T.bellman lower) y := by
  intro U hU
  set B := T.bellman lower with hB
  have hBmono : Monotone B := hmono.monotone_bellman lower
  obtain ⟨-, hlax⟩ := bellman_le_iff.1 hy.le
  -- Order intervals around `y` shrinking to `y`.
  set L : ℝ≥0∞ → V → ℝ≥0∞ := fun r => (1 - r) • y with hLdef
  set H : ℝ≥0∞ → V → ℝ≥0∞ := fun r => (1 + r) • y ⊔ fun _ => r with hHdef
  have hL : Tendsto L (𝓝 0) (𝓝 y) := by
    refine tendsto_pi_nhds.2 fun v => ?_
    have h1 : Tendsto (fun r : ℝ≥0∞ => 1 - r) (𝓝 0) (𝓝 1) := by
      simpa using (ENNReal.continuous_sub_left ENNReal.one_ne_top).tendsto 0
    simpa [hLdef] using ENNReal.Tendsto.mul_const h1 (Or.inl one_ne_zero) (b := y v)
  have hH : Tendsto H (𝓝 0) (𝓝 y) := by
    refine tendsto_pi_nhds.2 fun v => ?_
    have h1 : Tendsto (fun r : ℝ≥0∞ => 1 + r) (𝓝 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ≥0∞))).add (tendsto_id (x := 𝓝 (0 : ℝ≥0∞)))
    simpa [hHdef] using
      (ENNReal.Tendsto.mul_const h1 (Or.inl one_ne_zero) (b := y v)).sup_nhds tendsto_id
  have hIcc : ∀ᶠ r in 𝓝 0, Icc (L r) (H r) ⊆ U :=
    (hL.Icc hH).eventually (eventually_smallSets_subset.2 hU)
  obtain ⟨n, hn, hn1⟩ :=
    ((ENNReal.tendsto_inv_nat_nhds_zero.eventually hIcc).and (eventually_ge_atTop 1)).exists
  set r : ℝ≥0∞ := (n : ℝ≥0∞)⁻¹ with hrdef
  have hr0 : r ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n)
  have hrtop : r ≠ ⊤ := ENNReal.inv_ne_top.2 (by exact_mod_cast (show n ≠ 0 by omega))
  -- The zero-set majorant and its continuity.
  set Q : E → Prop := fun edge => y (G.source edge) = 0 ∧ y (G.target edge) = 0
  have hQcycle : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ edge ∈ cycle.edges, Q edge) → ∀ point, T.holonomy cycle point ≤ point :=
    fun base cycle hpos hQ => hT.holonomy_le_of_slopeAtZero_le_one cycle
      (hslope base cycle hpos fun edge hedge => (hQ edge hedge).1)
  set K := prunedClosure T Q
  have hKcont : ContinuousAt K y := continuousAt_prunedClosure hT hcont Q hyfin
  have hKy : K y = y := le_antisymm (prunedClosure_le hmono Q hlax le_rfl) (le_prunedClosure Q y)
  have hgrow : ∀ v, y v ≠ 0 → y v < (1 + r) * y v := fun v hv => by
    calc y v = 1 * y v := (one_mul _).symm
      _ < (1 + r) * y v :=
        ENNReal.mul_lt_mul_left hv (hyfin v) (ENNReal.lt_add_right ENNReal.one_ne_top hr0)
  -- Conditions holding near `y`.
  have hE1 : ∀ᶠ x in 𝓝 y, ∀ v, L r v ≤ x v := eventually_all.2 fun v => by
    by_cases hv : y v = 0
    · exact Eventually.of_forall fun x => by simp [hLdef, hv]
    · have hlt : L r v < y v := by
        simp only [hLdef, Pi.smul_apply, smul_eq_mul]
        calc (1 - r) * y v < 1 * y v := ENNReal.mul_lt_mul_left hv (hyfin v)
              (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hr0)
          _ = y v := one_mul _
      exact ((continuous_apply v).continuousAt.eventually (lt_mem_nhds hlt)).mono
        fun x hx => hx.le
  have hE2 : ∀ᶠ x in 𝓝 y, ∀ v, x v ≠ ⊤ := eventually_all.2 fun v =>
    (continuous_apply v).continuousAt.eventually (eventually_ne_nhds (hyfin v))
  have hE3 : ∀ᶠ x in 𝓝 y, ∀ v, K x v < H r v := eventually_all.2 fun v => by
    have hlt : y v < H r v := by
      by_cases hv : y v = 0
      · rw [hv]
        exact (pos_iff_ne_zero.2 hr0).trans_le (show r ≤ H r v from le_sup_right)
      · exact (hgrow v hv).trans_le (show (1 + r) * y v ≤ H r v from le_sup_left)
    have hKv : Tendsto (fun x => K x v) (𝓝 y) (𝓝 (y v)) := by
      have h := continuousAt_pi.1 hKcont v
      rwa [ContinuousAt, hKy] at h
    exact hKv.eventually (gt_mem_nhds hlt)
  have hE4 : ∀ᶠ x in 𝓝 y, ∀ e : {e // y (G.target e) ≠ 0},
      T.edgeMap e.1 (K x (G.source e.1)) < (1 + r) * y (G.target e.1) :=
    eventually_all.2 fun e => by
      have hlt : T.edgeMap e.1 (y (G.source e.1)) < (1 + r) * y (G.target e.1) :=
        (hlax e.1).trans_lt (hgrow _ e.2)
      have hcomp : Tendsto (fun x => T.edgeMap e.1 (K x (G.source e.1))) (𝓝 y)
          (𝓝 (T.edgeMap e.1 (y (G.source e.1)))) := by
        have h := continuousAt_pi.1 hKcont (G.source e.1)
        rw [ContinuousAt, hKy] at h
        exact (hT.continuousAt_edgeMap (hcont e.1) (hyfin _)).tendsto.comp h
      exact hcomp.eventually (gt_mem_nhds hlt)
  -- Orbits from such points stay in the order interval.
  have hLpost : L r ≤ B (L r) := by
    have h := hT.smul_bellman_le (tsub_le_self : 1 - r ≤ 1) lower y
    rwa [← hB, hy] at h
  filter_upwards [hE1, hE2, hE3, hE4] with x hx1 hx2 hx3 hx4 m
  have hKxfin : ∀ v, K x v ≠ ⊤ := prunedClosure_ne_top hT Q hx2
  set u := (1 + r) • y ⊔ K x
  have hu : B u ≤ u := bellman_smul_sup_le hmono hT hy.le hyfin hKxfin
    (fun edge hs ht => edgeMap_prunedClosure_le hmono hQcycle x ⟨hs, ht⟩) le_self_add
    (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hrtop⟩) fun edge hedge => (hx4 ⟨edge, hedge⟩).le
  have hxu : x ≤ u := (le_prunedClosure Q x).trans le_sup_right
  have huH : u ≤ H r := sup_le le_sup_left fun v => (hx3 v).le
  refine hn ⟨?_, ?_⟩
  · exact (hBmono.monotone_iterate_of_le_map hLpost (Nat.zero_le m)).trans
      (hBmono.iterate m hx1)
  · exact (hBmono.iterate m hxu).trans
      ((hBmono.antitone_iterate_of_map_le hu (Nat.zero_le m)).trans huH)

/-- **Asymptotic stability from the zero set.**  Under the hypotheses of
`Maths.Transport.IsConcaveOnFinite.tendsto_bellman_iterate`, the finite Bellman fixed point `y`
is asymptotically stable. -/
theorem isAsymptoticallyStable_bellman [Finite V] [Finite E] (hmono : T.IsMonotone)
    (hT : IsConcaveOnFinite T R) (hcont : ∀ edge, ContinuousOn (R.edgeMap edge) (Ici 0))
    {lower y : V → ℝ≥0∞}
    (hray : ∀ w, T.bellman lower w = w → (∀ vertex, w vertex ≠ ⊤) →
      ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ edge ∈ cycle.edges, T.IsTightAt w edge) → T.leastLaxMajorant lower base < w base →
      ¬EqOn (R.holonomy cycle) id (Icc 0 (w base).toReal))
    (hy : T.bellman lower y = y) (hyfin : ∀ vertex, y vertex ≠ ⊤)
    (hslope : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ edge ∈ cycle.edges, y (G.source edge) = 0) → slopeAtZero (R.holonomy cycle) ≤ 1) :
    IsAsymptoticallyStable (T.bellman lower) y := by
  refine ⟨hT.isLyapunovStable_bellman hmono hcont hy hyfin hslope, ?_⟩
  have hfin : ∀ᶠ x in 𝓝 y, ∀ v, x v ≠ ⊤ := eventually_all.2 fun v =>
    (continuous_apply v).continuousAt.eventually (eventually_ne_nhds (hyfin v))
  have hpos : ∀ᶠ x in 𝓝 y, ∀ v, y v ≠ 0 → x v ≠ 0 := eventually_all.2 fun v => by
    by_cases hv : y v = 0
    · exact Eventually.of_forall fun _ h => absurd hv h
    · exact ((continuous_apply v).continuousAt.eventually (eventually_ne_nhds hv)).mono
        fun _ hx _ => hx
  filter_upwards [hfin, hpos] with x hx hxpos
  exact hT.tendsto_bellman_iterate hmono hcont hray hy hyfin hslope hx hxpos

/-- **Unbounded orbits.**  Let `T` be a monotone transport with fibers `[0, ∞]`, concave on
finite values with continuous real edge maps, and let `base` be a vertex at which every finite
Bellman fixed point vanishes, as the greatest finite fixed point does at a vertex of its zero
set.  If the real holonomy `h` of a closed walk at `base` has `s < h s` for some `s > 0`, then the
orbit under the Bellman operator of every family positive at `base` is unbounded at some vertex.
Otherwise the join of the orbit of a small seed at `base` would be a finite fixed point positive
at `base`. -/
theorem exists_iSup_bellman_iterate_eq_top (hmono : T.IsMonotone) (hT : IsConcaveOnFinite T R)
    (hcont : ∀ edge, ContinuousOn (R.edgeMap edge) (Ici 0)) {lower x : V → ℝ≥0∞} {base : V}
    (hbase : ∀ w : V → ℝ≥0∞, T.bellman lower w = w → (∀ vertex, w vertex ≠ ⊤) → w base = 0)
    (cycle : G.Walk base base) {s : ℝ} (hs : 0 < s) (hlt : s < R.holonomy cycle s)
    (hx : x base ≠ 0) : ∃ vertex, ⨆ n, (T.bellman lower)^[n] x vertex = ⊤ := by
  classical
  by_contra hbdd
  push Not at hbdd
  set B := T.bellman lower with hB
  have hBmono : Monotone B := hmono.monotone_bellman lower
  have hcycle := hT.isConcaveMonotoneSelfMap_walkMap cycle
  have hlen : 0 < cycle.length := by
    rcases Nat.eq_zero_or_pos cycle.length with h | h
    · rw [EdgeGraph.Walk.eq_nil_of_length_eq_zero h, holonomy_nil] at hlt
      exact absurd hlt (lt_irrefl s)
    · exact h
  have hxfin : x base ≠ ⊤ :=
    ne_top_of_le_ne_top (hbdd base) (le_iSup_of_le 0 le_rfl)
  set s' := min s (x base).toReal with hs'def
  have hs' : 0 < s' := lt_min hs (ENNReal.toReal_pos hx hxfin)
  have hlt' : s' < R.holonomy cycle s' := lt_apply_of_le_of_lt_apply hcycle.concaveOn
    (hcycle.mapsTo (mem_Ici.2 le_rfl)) hs' (min_le_left _ _) hlt
  set z : V → ℝ≥0∞ := Function.update ⊥ base (ENNReal.ofReal s') with hzdef
  have hzbase : z base = ENNReal.ofReal s' := by simp [hzdef]
  have hzx : z ≤ x := by
    intro v
    by_cases hv : v = base
    · subst hv
      rw [hzbase, ← ENNReal.ofReal_toReal hxfin]
      exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
    · simp [hzdef, Function.update_of_ne hv]
  have hzL : z ≤ B^[cycle.length] z := by
    intro v
    by_cases hv : v = base
    · subst hv
      have h := hT.ofReal_holonomy_iterate_le_bellman_iterate hmono lower z cycle hs'.le
        hzbase.ge 1
      rw [Function.iterate_one, one_mul] at h
      rw [hzbase]
      exact (ENNReal.ofReal_le_ofReal hlt'.le).trans h
    · simp [hzdef, Function.update_of_ne hv]
  set M := ⨆ n, B^[n] z with hMdef
  have hMfin : ∀ v, M v ≠ ⊤ := fun v => ne_top_of_le_ne_top (hbdd v) (by
    rw [hMdef, iSup_apply]
    exact iSup_mono fun n => hBmono.iterate n hzx v)
  have hBM : B M = ⨆ n, B^[n + 1] z := by
    simp only [Function.iterate_succ_apply']
    exact hT.bellman_iSup hmono hcont lower (family := fun n => B^[n] z) hMfin
  have hMfix : B M = M := by
    refine le_antisymm (hBM.le.trans (iSup_le fun n => le_iSup_of_le (n + 1) le_rfl)) ?_
    rw [hBM, hMdef, ← sup_iSup_nat_succ (fun n => B^[n] z)]
    refine sup_le ?_ le_rfl
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hlen
    exact hzL.trans (le_iSup_of_le m (by rw [hm, Nat.zero_add]))
  have hzM : z ≤ M := le_iSup_of_le 0 le_rfl
  have hpos : 0 < M base := (ENNReal.ofReal_pos.2 hs').trans_le (hzbase ▸ hzM base)
  exact hpos.ne' (hbase M hMfix hMfin)


end IsConcaveOnFinite

end Transport

end Maths
