/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.MinMaxBellman
public import Maths.Recursion.Subhomogeneous

/-!
# Recovery and certification of least fixed points of min-max networks

Let `B` be the min-max Bellman operator `Maths.Transport.minMaxBellman` of a transport with
monotone edge maps, and `x*` its least fixed point.  This file shows how `x*` is recovered exactly
from one strategy of the minimizer, how its support is computed on sets of vertices, how a
candidate is certified by substitution, and how far a family with a small residual can be from a
fixed point.

**Exact recovery.**  Pinning the minimizer to a strategy turns `B` into the Bellman operator of an
edge subgraph (`Maths.Transport.strategyBellmanOrderHom`), whose least fixed point is a least lax
majorant.  Pinning can only raise the least fixed point, and pinning to a strategy tight at `x*`,
whose options attain `B` at `x*` with the upper data counted as an option, gives back `x*`
(`Maths.Transport.lfp_strategyBellmanOrderHom_eq_lfp`).  Only monotone edge maps are used, and
infinite values are allowed.  On chains with finitely many edges `x*` is therefore the least of
the least fixed points of the strategy operators.

**Positivity.**  The sign operator (`Maths.Transport.minMaxSign`) acts on sets of vertices: a
maximizing vertex is kept when its lower data are positive or some incoming edge is positive from
the set, a minimizing vertex when its upper data are positive and every incoming edge is.  An edge
is positive from a set when its edge map is positive at `⊥`, or its source is in the set and its
edge map is positive at every positive input (`Maths.Transport.IsPositiveFrom`).  When every edge
map is positive at every positive input or vanishes there, the support of `B y` is the image of
the support of `y`, so the support of `x*` is the least fixed point of the sign operator
(`Maths.Transport.setOf_bot_lt_lfp_minMaxBellmanOrderHom`).  The inclusion of that least fixed
point in the support of `x*` uses monotone edge maps alone.

**The certificate.**  A post-fixed point lies below a pre-fixed point as soon as the holonomy
comparison holds on the closed walks inside the set where the first exceeds the second
(`Maths.Transport.le_of_le_minMaxBellman_of_minMaxBellman_le_of_lt`).  For transports concave on
finite values this set lies in the support of the post-fixed point, so the comparison only needs
the exclusion of real holonomies equal to the identity on an interval `[0, p]` there.  Hence a
finite fixed point whose support lies inside the least fixed point of the sign operator, with no
simple cycle inside its support whose real holonomy is the identity on such an interval, is `x*`
(`Maths.Transport.IsConcaveOnFinite.eq_lfp_of_minMaxBellman_eq_of_subset_lfp_minMaxSign`).  For
nonnegative Möbius edge maps the exclusion says that no simple cycle inside the support consists
of linear edges with slope product `1`.

**Small residual means close.**  On `[0, ∞]`, with nondecreasing subhomogeneous edge maps, let
`a ≤ lam * B a` and `B b ≤ lam' * b`.  Tracing a vertex where `a > (lam * lam') ^ n * rho * b`
backwards along edges attaining the operators, each step loses one factor `lam * lam'`, so after
`n` steps a simple cycle closes inside the set where `a > rho * b`, along which
`a ≤ lam ^ k * h a` and `h b ≤ lam' ^ k * b` for its holonomy `h`
(`Maths.Transport.le_pow_mul_of_le_mul_minMaxBellman`).  So a bound `a ≤ rho * b` at the bases
of simple cycles gives `a ≤ (lam * lam') ^ n * rho * b` everywhere: the constants of different
simple cycles do not compound.
With `lam = lam' = rho = 1` this is the comparison through simple cycles behind the certificate.
For a fixed point `x` and a family `y` with residual factor `lam`, that is `y ≤ lam * B y` and
`B y ≤ lam * y`, it bounds `y / x` and `x / y` by `lam ^ n` times constants attached to simple
cycles (`Maths.Transport.le_pow_mul_of_minMaxBellman_eq_of_residual`).  For concave holonomies
these constants come from a point `t` where the holonomy lies above the identity and a
positive fixed point `π`, through chord bounds (`Maths.ConcaveCrossing.le_mul_of_le_mul_apply`,
`Maths.ConcaveCrossing.le_mul_of_apply_le_mul`), and give the factor
`lam ^ n * (1 + κ * (lam ^ n - 1))` with `κ` bounding `2 (π - t) / (h t - t)`
(`Maths.Transport.IsConcaveOnFinite.le_pow_mul_of_minMaxBellman_eq_of_residual`).

## Main definitions

* `Maths.Transport.strategyBellmanOrderHom`: the strategy operator of a strategy of the
  minimizer, as an order homomorphism.
* `Maths.Transport.IsPositiveFrom`: an edge positive from a set of vertices.
* `Maths.Transport.minMaxSign` and `Maths.Transport.minMaxSignOrderHom`: the sign operator of a
  min-max network.

## Main results

* `Maths.Transport.lfp_minMaxBellmanOrderHom_le_lfp_strategyBellmanOrderHom` and
  `Maths.Transport.lfp_strategyBellmanOrderHom_eq_lfp`: **exact recovery from a tight strategy**.
* `Maths.Transport.isLeast_lfp_strategyBellmanOrderHom` and
  `Maths.Transport.lfp_minMaxBellmanOrderHom_eq_iInf`: the least fixed point is the least value
  of a pinned minimizer.
* `Maths.Transport.setOf_bot_lt_minMaxBellman`, `Maths.Transport.lfp_minMaxSignOrderHom_subset`,
  `Maths.Transport.setOf_bot_lt_lfp_minMaxBellmanOrderHom`, and
  `Maths.Transport.IsConcaveOnFinite.setOf_pos_lfp_minMaxBellmanOrderHom`: **two-player
  positivity**.
* `Maths.Transport.le_of_le_bellman_of_bellman_le_of_holonomy_of_lt` and
  `Maths.Transport.le_of_le_minMaxBellman_of_minMaxBellman_le_of_lt`: comparison through the
  closed walks inside the set where a post-fixed point exceeds a pre-fixed point.
* `Maths.Transport.IsConcaveOnFinite.le_of_le_minMaxBellman_of_minMaxBellman_le_of_support`,
  `Maths.Transport.IsConcaveOnFinite.le_of_le_minMaxBellman_of_minMaxBellman_le_of_isSimpleCycle`,
  and `Maths.Transport.IsConcaveOnFinite.eq_of_minMaxBellman_eq_of_support`: comparison and
  uniqueness on a common support.
* `Maths.Transport.IsConcaveOnFinite.eq_lfp_of_minMaxBellman_eq_of_support` and
  `Maths.Transport.IsConcaveOnFinite.eq_lfp_of_minMaxBellman_eq_of_subset_lfp_minMaxSign`:
  **the certificate**.
* `Maths.Transport.le_pow_mul_of_le_mul_minMaxBellman` and
  `Maths.Transport.le_pow_mul_of_minMaxBellman_eq_of_residual`: **quantitative comparison**,
  small residual means close.
* `Maths.ConcaveCrossing.le_of_le_apply_of_apply_le_of_lt_apply`,
  `Maths.ConcaveCrossing.le_mul_of_le_mul_apply`, and
  `Maths.ConcaveCrossing.le_mul_of_apply_le_mul`: comparison and bounds for approximate
  post-fixed and pre-fixed points of concave maps.
* `Maths.Transport.IsConcaveOnFinite.le_pow_mul_of_minMaxBellman_eq_of_residual`: small residual
  means close for concave networks, with an explicit constant.

## Implementation notes

Supports are the sets `{v | ⊥ < y v}`, and the sign operator is an order homomorphism of
`Set V`, so its least fixed point is `OrderHom.lfp`.  The quantitative comparison traces edges in
the graph itself rather than in a strategy subgraph, so the simple cycle it closes is one of the
graph.  Residuals are multiplicative: for families finite and positive at every vertex,
`y ≤ lam * B y` and `B y ≤ lam * y` say that `ln B y` and `ln y` are within `ln lam` in the sup
norm.

## Tags

min-max function, least fixed point, strategy, exact recovery, certificate, support, positivity,
Boolean fixed point, residual, condition number, Thompson metric, subhomogeneous map, concave map,
deterministic game
-/

@[expose] public section

noncomputable section

namespace Maths

universe uV uE uF

variable {V : Type uV} {E : Type uE}

/-! ### Approximate fixed points of concave maps -/

namespace ConcaveCrossing

open Set

variable {f : ℝ → ℝ}

/-- **Crossing comparison.**  Let `f` be a concave nondecreasing self-map of `[0, ∞)` lying
strictly above the identity at some `t ≥ 0`.  Every post-fixed point `p` of `f` lies below every
positive pre-fixed point `x`.  With `t = 0` this is the comparison for maps positive at `0`. -/
theorem le_of_le_apply_of_apply_le_of_lt_apply (hf : IsConcaveMonotoneSelfMap f) {t p x : ℝ}
    (ht : 0 ≤ t) (hft : t < f t) (hp : p ≤ f p) (hx : 0 < x) (hfx : f x ≤ x) : p ≤ x := by
  refine not_lt.1 fun hxp => ?_
  rcases le_or_gt x t with hxt | htx
  · have ht0 : 0 < t := hx.trans_le hxt
    have hw : 0 ≤ 1 - x / t := sub_nonneg.2 ((div_le_one ht0).2 hxt)
    have hconc := hf.concaveOn.2 (show (0 : ℝ) ∈ Ici (0 : ℝ) from le_rfl)
      (show t ∈ Ici (0 : ℝ) from ht) hw (div_nonneg hx.le ht0.le) (sub_add_cancel 1 (x / t))
    have hpoint : (1 - x / t) • (0 : ℝ) + (x / t) • t = x := by
      simp only [smul_eq_mul, mul_zero, zero_add]
      exact div_mul_cancel₀ x ht0.ne'
    rw [hpoint] at hconc
    simp only [smul_eq_mul] at hconc
    have hf0 : 0 ≤ f 0 := hf.mapsTo (show (0 : ℝ) ∈ Ici (0 : ℝ) from le_rfl)
    have h1 : 0 ≤ (1 - x / t) * f 0 := mul_nonneg hw hf0
    have h2 : x / t * t < x / t * f t := mul_lt_mul_of_pos_left hft (div_pos hx ht0)
    have h3 : x / t * t = x := div_mul_cancel₀ x ht0.ne'
    linarith
  · have hpt : 0 < p - t := by linarith
    have hconc := hf.concaveOn.2 (show t ∈ Ici (0 : ℝ) from ht)
      (show p ∈ Ici (0 : ℝ) from by simp only [mem_Ici]; linarith)
      (div_nonneg (sub_nonneg.2 hxp.le) hpt.le) (div_nonneg (sub_nonneg.2 htx.le) hpt.le)
      (by rw [← add_div, div_eq_one_iff_eq hpt.ne']; ring)
    have hpoint : ((p - x) / (p - t)) • t + ((x - t) / (p - t)) • p = x := by
      simp only [smul_eq_mul]
      field_simp
      ring
    rw [hpoint] at hconc
    simp only [smul_eq_mul] at hconc
    have h2 : (p - x) / (p - t) * t < (p - x) / (p - t) * f t :=
      mul_lt_mul_of_pos_left hft (div_pos (sub_pos.2 hxp) hpt)
    have h3 : (x - t) / (p - t) * p ≤ (x - t) / (p - t) * f p :=
      mul_le_mul_of_nonneg_left hp (div_nonneg (sub_nonneg.2 htx.le) hpt.le)
    have h4 : (p - x) / (p - t) * t + (x - t) / (p - t) * p = x := by
      field_simp
      ring
    linarith

/-- **Approximate post-fixed points, bound from above.**  Let `f` be a concave nondecreasing
self-map of `[0, ∞)`, and `0 ≤ t < π` with `t < f t` and `f π ≤ π`.  If `1 ≤ lam` and
`2 (lam - 1) (π - t) ≤ f t - t`, then every `p ≥ 0` with `p ≤ lam * f p` satisfies
`p ≤ (1 + 2 (π - t) / (f t - t) * (lam - 1)) * q` for every `q ≥ π`.  The chord of `f` from `t`
to `π` has slope at most `1 - (f t - t) / (π - t)`, and beyond `π` the map stays below it. -/
theorem le_mul_of_le_mul_apply (hf : IsConcaveMonotoneSelfMap f) {t π q p lam : ℝ}
    (ht : 0 ≤ t) (htπ : t < π) (hft : t < f t) (hfπ : f π ≤ π) (hπq : π ≤ q) (hlam : 1 ≤ lam)
    (hsmall : 2 * (lam - 1) * (π - t) ≤ f t - t) (hp : 0 ≤ p) (hpf : p ≤ lam * f p) :
    p ≤ (1 + 2 * (π - t) / (f t - t) * (lam - 1)) * q := by
  have hD : 0 < π - t := sub_pos.2 htπ
  have he : 0 < f t - t := sub_pos.2 hft
  have hcoef : 0 ≤ 2 * (π - t) / (f t - t) * (lam - 1) :=
    mul_nonneg (div_nonneg (by linarith) he.le) (sub_nonneg.2 hlam)
  suffices hmain : p ≤ (1 + 2 * (π - t) / (f t - t) * (lam - 1)) * π from
    hmain.trans (mul_le_mul_of_nonneg_left hπq (by linarith))
  rcases le_or_gt p π with hpπ | hpπ
  · exact hpπ.trans (le_mul_of_one_le_left (ht.trans htπ.le) (by linarith))
  have hpt : 0 < p - t := by linarith
  have hconc := hf.concaveOn.2 (show t ∈ Ici (0 : ℝ) from ht) (show p ∈ Ici (0 : ℝ) from hp)
    (div_nonneg (sub_nonneg.2 hpπ.le) hpt.le) (div_nonneg hD.le hpt.le)
    (by rw [← add_div, div_eq_one_iff_eq hpt.ne']; ring)
  have hpoint : ((p - π) / (p - t)) • t + ((π - t) / (p - t)) • p = π := by
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [hpoint] at hconc
  simp only [smul_eq_mul] at hconc
  have h1 : (p - π) * f t + (π - t) * f p ≤ (p - t) * π := by
    have hmul := mul_le_mul_of_nonneg_left (hconc.trans hfπ) hpt.le
    have hexp : (p - t) * ((p - π) / (p - t) * f t + (π - t) / (p - t) * f p) =
        (p - π) * f t + (π - t) * f p := by
      field_simp
    linarith
  have s1 : (π - t) * p ≤ (π - t) * (lam * f p) := mul_le_mul_of_nonneg_left hpf hD.le
  have s2 : lam * ((π - t) * f p) ≤ lam * ((p - t) * π - (p - π) * f t) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have s3 : (p - π) * (2 * (lam - 1) * (π - t)) ≤ (p - π) * (f t - t) :=
    mul_le_mul_of_nonneg_left hsmall (by linarith)
  have s4 : 0 ≤ (p - π) * ((lam - 1) * (f t - t)) :=
    mul_nonneg (by linarith) (mul_nonneg (by linarith) he.le)
  have hs : (p - π) * (f t - t) ≤ 2 * (lam - 1) * (π - t) * π := by linarith
  rw [add_mul, one_mul, show 2 * (π - t) / (f t - t) * (lam - 1) * π =
    2 * (lam - 1) * (π - t) * π / (f t - t) by ring, ← sub_le_iff_le_add', le_div_iff₀ he]
  exact hs

/-- **Approximate pre-fixed points, bound from below.**  Let `f` be a concave nondecreasing
self-map of `[0, ∞)`, and `0 ≤ t < π` with `t < f t` and `π ≤ f π`.  If `1 ≤ lam` and
`(lam - 1) t < f t - t`, then for every `p ≤ π`, every `q > 0` with `f q ≤ lam * q` satisfies
`p ≤ (1 + (π - t) / (f t - t) * (lam - 1)) * q`.  Below `π` the map stays above its chord from
`t` to `π`, and below `t` above the chord from `0`. -/
theorem le_mul_of_apply_le_mul (hf : IsConcaveMonotoneSelfMap f) {t π p q lam : ℝ}
    (ht : 0 ≤ t) (htπ : t < π) (hft : t < f t) (hfπ : π ≤ f π) (hpπ : p ≤ π) (hlam : 1 ≤ lam)
    (hsmall : (lam - 1) * t < f t - t) (hq : 0 < q) (hfq : f q ≤ lam * q) :
    p ≤ (1 + (π - t) / (f t - t) * (lam - 1)) * q := by
  have hD : 0 < π - t := sub_pos.2 htπ
  have he : 0 < f t - t := sub_pos.2 hft
  have hcoef : 0 ≤ (π - t) / (f t - t) * (lam - 1) :=
    mul_nonneg (div_nonneg hD.le he.le) (sub_nonneg.2 hlam)
  refine hpπ.trans ?_
  rcases le_or_gt π q with hπq | hqπ
  · exact hπq.trans (le_mul_of_one_le_left hq.le (by linarith))
  rcases le_or_gt q t with hqt | htq
  · exfalso
    have ht0 : 0 < t := hq.trans_le hqt
    have hw : 0 ≤ 1 - q / t := sub_nonneg.2 ((div_le_one ht0).2 hqt)
    have hconc := hf.concaveOn.2 (show (0 : ℝ) ∈ Ici (0 : ℝ) from le_rfl)
      (show t ∈ Ici (0 : ℝ) from ht) hw (div_nonneg hq.le ht0.le) (sub_add_cancel 1 (q / t))
    have hpoint : (1 - q / t) • (0 : ℝ) + (q / t) • t = q := by
      simp only [smul_eq_mul, mul_zero, zero_add]
      exact div_mul_cancel₀ q ht0.ne'
    rw [hpoint] at hconc
    simp only [smul_eq_mul] at hconc
    have hf0 : 0 ≤ f 0 := hf.mapsTo (show (0 : ℝ) ∈ Ici (0 : ℝ) from le_rfl)
    have h1 : q / t * f t ≤ lam * q := by nlinarith [mul_nonneg hw hf0]
    have h2 : q * f t ≤ q * (lam * t) := by
      have h3 : q / t * f t * t = q * f t := by field_simp
      have h4 := mul_le_mul_of_nonneg_right h1 ht0.le
      nlinarith
    have h5 : f t ≤ lam * t := le_of_mul_le_mul_left h2 hq
    linarith
  · have hconc := hf.concaveOn.2 (show t ∈ Ici (0 : ℝ) from ht)
      (show π ∈ Ici (0 : ℝ) from ht.trans htπ.le)
      (div_nonneg (sub_nonneg.2 hqπ.le) hD.le) (div_nonneg (sub_nonneg.2 htq.le) hD.le)
      (by rw [← add_div, div_eq_one_iff_eq hD.ne']; ring)
    have hpoint : ((π - q) / (π - t)) • t + ((q - t) / (π - t)) • π = q := by
      simp only [smul_eq_mul]
      field_simp
      ring
    rw [hpoint] at hconc
    simp only [smul_eq_mul] at hconc
    have h1 : (π - q) * f t + (q - t) * π ≤ (π - t) * (lam * q) := by
      have hmul := mul_le_mul_of_nonneg_left (hconc.trans hfq) hD.le
      have hexp : (π - t) * ((π - q) / (π - t) * f t + (q - t) / (π - t) * f π) =
          (π - q) * f t + (q - t) * f π := by
        field_simp
      have h3 : (q - t) * π ≤ (q - t) * f π := mul_le_mul_of_nonneg_left hfπ (by linarith)
      linarith
    rw [add_mul, one_mul, show (π - t) / (f t - t) * (lam - 1) * q =
      (π - t) * (lam - 1) * q / (f t - t) by ring, ← sub_le_iff_le_add', le_div_iff₀ he]
    linarith

end ConcaveCrossing

namespace Transport

open Set ConcaveCrossing
open scoped ENNReal

variable {G : EdgeGraph V E} {Fiber : V → Type uF} {T : Transport G Fiber}

/-! ### Pinning the minimizer -/

section CompleteLattice

variable [∀ vertex : V, CompleteLattice (Fiber vertex)]

variable (T) in
/-- The strategy operator of a strategy of the minimizer, bundled as an order homomorphism. -/
def strategyBellmanOrderHom (hmono : T.IsMonotone) (isMax : V → Prop)
    (lower upper : ∀ vertex, Fiber vertex) (strategy : MinStrategy G) :
    (∀ vertex, Fiber vertex) →o (∀ vertex, Fiber vertex) :=
  bellmanOrderHom (T := T.restrictEdges (strategyEdges isMax strategy)) (fun edge => hmono edge.1)
    (strategyLower isMax lower upper strategy)

variable {isMax : V → Prop} {lower upper : ∀ vertex, Fiber vertex}

/-- The bundled strategy operator is the strategy operator. -/
@[simp] theorem coe_strategyBellmanOrderHom (hmono : T.IsMonotone) (strategy : MinStrategy G) :
    ⇑(T.strategyBellmanOrderHom hmono isMax lower upper strategy) =
      T.strategyBellman isMax lower upper strategy := rfl

/-- The least fixed point of a strategy operator is the least lax majorant, in the strategy
subgraph, of the strategy lower data. -/
theorem lfp_strategyBellmanOrderHom (hmono : T.IsMonotone) (strategy : MinStrategy G) :
    OrderHom.lfp (T.strategyBellmanOrderHom hmono isMax lower upper strategy) =
      (T.restrictEdges (strategyEdges isMax strategy)).leastLaxMajorant
        (strategyLower isMax lower upper strategy) :=
  (leastLaxMajorant_eq_lfp (fun edge => hmono edge.1) _).symm

/-- **Pinning the minimizer can only raise the least fixed point.**  The least fixed point of the
min-max Bellman operator lies below the least fixed point of every strategy operator. -/
theorem lfp_minMaxBellmanOrderHom_le_lfp_strategyBellmanOrderHom (hmono : T.IsMonotone)
    (strategy : MinStrategy G) :
    OrderHom.lfp (minMaxBellmanOrderHom hmono isMax lower upper) ≤
      OrderHom.lfp (T.strategyBellmanOrderHom hmono isMax lower upper strategy) :=
  OrderHom.lfp_le _ ((minMaxBellman_le_strategyBellman strategy _).trans
    (OrderHom.map_lfp (T.strategyBellmanOrderHom hmono isMax lower upper strategy)).le)

/-- The least fixed point of a strategy operator lies below every fixed point of the min-max
Bellman operator at which the strategy is tight. -/
theorem lfp_strategyBellmanOrderHom_le (hmono : T.IsMonotone) {family : ∀ vertex, Fiber vertex}
    (hfamily : T.minMaxBellman isMax lower upper family = family) {strategy : MinStrategy G}
    (hstrategy : T.IsTightStrategy isMax upper strategy family) :
    OrderHom.lfp (T.strategyBellmanOrderHom hmono isMax lower upper strategy) ≤ family :=
  OrderHom.lfp_le _ ((strategyBellman_eq_of_isTightStrategy (lower := lower) hstrategy).trans
    hfamily).le

/-- **Exact recovery from a tight strategy.**  If a strategy of the minimizer is tight at the
least fixed point of the min-max Bellman operator at every minimizing vertex, its option
attaining the meet of the upper data with the incoming meet there, then the least fixed point
of its strategy operator is the least fixed point of the min-max operator.  Only monotone edge
maps are used; infinite values are allowed. -/
theorem lfp_strategyBellmanOrderHom_eq_lfp (hmono : T.IsMonotone) {strategy : MinStrategy G}
    (hstrategy : T.IsTightStrategy isMax upper strategy
      (OrderHom.lfp (minMaxBellmanOrderHom hmono isMax lower upper))) :
    OrderHom.lfp (T.strategyBellmanOrderHom hmono isMax lower upper strategy) =
      OrderHom.lfp (minMaxBellmanOrderHom hmono isMax lower upper) :=
  le_antisymm
    (lfp_strategyBellmanOrderHom_le hmono (minMaxBellmanOrderHom hmono isMax lower upper).map_lfp
      hstrategy)
    (lfp_minMaxBellmanOrderHom_le_lfp_strategyBellmanOrderHom hmono strategy)

end CompleteLattice

section CompleteLinearOrder

variable [∀ vertex : V, CompleteLinearOrder (Fiber vertex)]

variable {isMax : V → Prop} {lower upper : ∀ vertex, Fiber vertex}

/-- **The least fixed point as the best pinned value.**  On chains with finitely many edges, the
least fixed point of the min-max Bellman operator is the least of the least fixed points of the
strategy operators, attained by every strategy tight at it. -/
theorem isLeast_lfp_strategyBellmanOrderHom [Finite E] (hmono : T.IsMonotone) :
    IsLeast (range fun strategy : MinStrategy G =>
        OrderHom.lfp (T.strategyBellmanOrderHom hmono isMax lower upper strategy))
      (OrderHom.lfp (minMaxBellmanOrderHom hmono isMax lower upper)) := by
  obtain ⟨strategy, hstrategy⟩ := T.exists_isTightStrategy isMax upper
    (OrderHom.lfp (minMaxBellmanOrderHom hmono isMax lower upper))
  refine ⟨⟨strategy, lfp_strategyBellmanOrderHom_eq_lfp hmono hstrategy⟩, ?_⟩
  rintro _ ⟨strategy', rfl⟩
  exact lfp_minMaxBellmanOrderHom_le_lfp_strategyBellmanOrderHom hmono strategy'

/-- On chains with finitely many edges, the least fixed point of the min-max Bellman operator is
the meet over the strategies of the minimizer of the least fixed points of their strategy
operators. -/
theorem lfp_minMaxBellmanOrderHom_eq_iInf [Finite E] (hmono : T.IsMonotone) :
    OrderHom.lfp (minMaxBellmanOrderHom hmono isMax lower upper) =
      ⨅ strategy : MinStrategy G,
        OrderHom.lfp (T.strategyBellmanOrderHom hmono isMax lower upper strategy) := by
  rw [← sInf_range]
  exact (isLeast_lfp_strategyBellmanOrderHom hmono).isGLB.sInf_eq.symm

end CompleteLinearOrder

/-! ### The sign operator -/

section Sign

variable [∀ vertex : V, CompleteLattice (Fiber vertex)]

variable (T) in
/-- An edge is positive from a set of vertices when its edge map is above `⊥` at `⊥`, or its
source lies in the set and its edge map is above `⊥` at every point above `⊥`. -/
def IsPositiveFrom (S : Set V) (edge : E) : Prop :=
  ⊥ < T.edgeMap edge ⊥ ∨ G.source edge ∈ S ∧ ∀ point, ⊥ < point → ⊥ < T.edgeMap edge point

variable (T) in
/-- The sign operator of a min-max network, on sets of vertices: a maximizing vertex belongs to
the image of `S` when its lower data are above `⊥` or some incoming edge is positive from `S`,
and a minimizing vertex when its upper data are above `⊥` and every incoming edge is positive
from `S`. -/
def minMaxSign (isMax : V → Prop) (lower upper : ∀ vertex, Fiber vertex) (S : Set V) : Set V :=
  {vertex | (isMax vertex → ⊥ < lower vertex ∨
      ∃ edge, G.target edge = vertex ∧ T.IsPositiveFrom S edge) ∧
    (¬isMax vertex → ⊥ < upper vertex ∧ ∀ edge, G.target edge = vertex → T.IsPositiveFrom S edge)}

variable {isMax : V → Prop} {lower upper : ∀ vertex, Fiber vertex} {vertex : V} {S : Set V}

/-- Membership in the image of the sign operator at a maximizing vertex. -/
theorem mem_minMaxSign_of_isMax (hvertex : isMax vertex) :
    vertex ∈ T.minMaxSign isMax lower upper S ↔
      ⊥ < lower vertex ∨ ∃ edge, G.target edge = vertex ∧ T.IsPositiveFrom S edge :=
  ⟨fun h => h.1 hvertex, fun h => ⟨fun _ => h, fun hnot => absurd hvertex hnot⟩⟩

/-- Membership in the image of the sign operator at a minimizing vertex. -/
theorem mem_minMaxSign_of_not_isMax (hvertex : ¬isMax vertex) :
    vertex ∈ T.minMaxSign isMax lower upper S ↔
      ⊥ < upper vertex ∧ ∀ edge, G.target edge = vertex → T.IsPositiveFrom S edge :=
  ⟨fun h => h.2 hvertex, fun h => ⟨fun hmax => absurd hmax hvertex, fun _ => h⟩⟩

/-- Positivity from a set passes to larger sets. -/
theorem IsPositiveFrom.mono {S' : Set V} (hS : S ⊆ S') {edge : E}
    (hedge : T.IsPositiveFrom S edge) : T.IsPositiveFrom S' edge :=
  hedge.imp_right fun h => ⟨hS h.1, h.2⟩

/-- The sign operator is monotone. -/
theorem monotone_minMaxSign : Monotone (T.minMaxSign isMax lower upper) :=
  fun _ _ hS _ hvertex =>
    ⟨fun hmax => (hvertex.1 hmax).imp_right fun ⟨edge, hedge, hpos⟩ => ⟨edge, hedge, hpos.mono hS⟩,
      fun hmin => ⟨(hvertex.2 hmin).1, fun edge hedge => ((hvertex.2 hmin).2 edge hedge).mono hS⟩⟩

variable (T) in
/-- The sign operator bundled as an order homomorphism. -/
def minMaxSignOrderHom (isMax : V → Prop) (lower upper : ∀ vertex, Fiber vertex) :
    Set V →o Set V where
  toFun := T.minMaxSign isMax lower upper
  monotone' := monotone_minMaxSign

/-- An edge positive from the support of a family transports it above `⊥`. -/
theorem IsMonotone.bot_lt_edgeMap_of_isPositiveFrom (hmono : T.IsMonotone)
    {family : ∀ vertex, Fiber vertex} {edge : E}
    (hedge : T.IsPositiveFrom {vertex | ⊥ < family vertex} edge) :
    ⊥ < T.edgeMap edge (family (G.source edge)) := by
  rcases hedge with h | ⟨hsource, hpos⟩
  · exact h.trans_le (hmono edge bot_le)
  · exact hpos _ hsource

/-- **The sign of a transported value.**  When every edge map is above `⊥` at every point above
`⊥` or vanishes there, an edge transports a family above `⊥` exactly when it is positive from the
support of the family. -/
theorem bot_lt_edgeMap_iff (hmono : T.IsMonotone)
    (hunif : ∀ edge, (∀ point, ⊥ < point → ⊥ < T.edgeMap edge point) ∨
      ∀ point, ⊥ < point → T.edgeMap edge point = ⊥)
    (family : ∀ vertex, Fiber vertex) (edge : E) :
    ⊥ < T.edgeMap edge (family (G.source edge)) ↔
      T.IsPositiveFrom {vertex | ⊥ < family vertex} edge := by
  refine ⟨fun h => ?_, hmono.bot_lt_edgeMap_of_isPositiveFrom⟩
  by_cases hsource : ⊥ < family (G.source edge)
  · rcases hunif edge with hpos | hzero
    · exact Or.inr ⟨hsource, hpos⟩
    · exact absurd (hzero _ hsource) h.ne'
  · rw [not_bot_lt_iff.1 hsource] at h
    exact Or.inl h

end Sign

section SignLinear

variable [∀ vertex : V, CompleteLinearOrder (Fiber vertex)]

variable {isMax : V → Prop} {lower upper : ∀ vertex, Fiber vertex}

/-- With finitely many edges, the meet of the upper data with the incoming meet is above `⊥`
exactly when the upper data and every transported value are. -/
theorem bot_lt_inf_incomingInf_iff [Finite E] (family : ∀ vertex, Fiber vertex) (vertex : V) :
    ⊥ < upper vertex ⊓ T.incomingInf family vertex ↔
      ⊥ < upper vertex ∧
        ∀ edge, G.target edge = vertex → ⊥ < T.edgeMap edge (family (G.source edge)) := by
  rw [lt_inf_iff]
  refine and_congr_right fun hupper => ⟨fun h edge hedge => ?_, fun h => ?_⟩
  · subst hedge
    exact h.trans_le (incomingInf_le_edgeMap family edge)
  · cases isEmpty_or_nonempty (IncomingAt (G := G) vertex) with
    | inl hempty =>
        have htop : T.incomingInf family vertex = ⊤ := iInf_of_empty _
        rw [htop]
        exact hupper.trans_le le_top
    | inr hne =>
        obtain ⟨⟨edge, hedge⟩, hattain⟩ := exists_eq_ciInf_of_finite
          (f := fun edge : IncomingAt (G := G) vertex =>
            fiberCast Fiber edge.property (T.edgeMap edge.1 (family (G.source edge.1))))
        change ⊥ < ⨅ edge : IncomingAt (G := G) vertex,
          fiberCast Fiber edge.property (T.edgeMap edge.1 (family (G.source edge.1)))
        rw [← hattain]
        subst hedge
        exact h edge rfl

/-- The join of the lower data with the incoming join is above `⊥` exactly when the lower data
or some transported value is. -/
theorem bot_lt_bellman_iff (family : ∀ vertex, Fiber vertex) (vertex : V) :
    ⊥ < T.bellman lower family vertex ↔
      ⊥ < lower vertex ∨
        ∃ edge, G.target edge = vertex ∧ ⊥ < T.edgeMap edge (family (G.source edge)) := by
  change ⊥ < lower vertex ⊔ T.incomingSup family vertex ↔ _
  rw [lt_sup_iff]
  refine or_congr Iff.rfl ⟨fun h => ?_, ?_⟩
  · obtain ⟨⟨edge, hedge⟩, hlt⟩ := lt_iSup_iff.1 h
    subst hedge
    exact ⟨edge, rfl, hlt⟩
  · rintro ⟨edge, rfl, hlt⟩
    exact hlt.trans_le (edgeMap_le_incomingSup family edge)

/-- With monotone edge maps and finitely many edges, the sign operator applied to the support of
a family lies inside the support of its image under the min-max Bellman operator. -/
theorem minMaxSign_subset_setOf_bot_lt_minMaxBellman [Finite E] (hmono : T.IsMonotone)
    (family : ∀ vertex, Fiber vertex) :
    T.minMaxSign isMax lower upper {vertex | ⊥ < family vertex} ⊆
      {vertex | ⊥ < T.minMaxBellman isMax lower upper family vertex} := by
  intro vertex hvertex
  change ⊥ < T.minMaxBellman isMax lower upper family vertex
  by_cases hmax : isMax vertex
  · rw [minMaxBellman_of_isMax hmax, bot_lt_bellman_iff]
    exact ((mem_minMaxSign_of_isMax hmax).1 hvertex).imp_right fun ⟨edge, hedge, hpos⟩ =>
      ⟨edge, hedge, hmono.bot_lt_edgeMap_of_isPositiveFrom hpos⟩
  · rw [minMaxBellman_of_not_isMax hmax, bot_lt_inf_incomingInf_iff]
    obtain ⟨hupper, hedges⟩ := (mem_minMaxSign_of_not_isMax hmax).1 hvertex
    exact ⟨hupper, fun edge hedge => hmono.bot_lt_edgeMap_of_isPositiveFrom (hedges edge hedge)⟩

/-- **The sign of the min-max Bellman operator.**  When every edge map is above `⊥` at every
point above `⊥` or vanishes there, and there are finitely many edges, the support of the image
of a family under the min-max Bellman operator is the image of its support under the sign
operator. -/
theorem setOf_bot_lt_minMaxBellman [Finite E] (hmono : T.IsMonotone)
    (hunif : ∀ edge, (∀ point, ⊥ < point → ⊥ < T.edgeMap edge point) ∨
      ∀ point, ⊥ < point → T.edgeMap edge point = ⊥)
    (family : ∀ vertex, Fiber vertex) :
    {vertex | ⊥ < T.minMaxBellman isMax lower upper family vertex} =
      T.minMaxSign isMax lower upper {vertex | ⊥ < family vertex} := by
  refine Subset.antisymm (fun vertex hvertex => ?_)
    (minMaxSign_subset_setOf_bot_lt_minMaxBellman hmono family)
  change ⊥ < T.minMaxBellman isMax lower upper family vertex at hvertex
  by_cases hmax : isMax vertex
  · rw [minMaxBellman_of_isMax hmax, bot_lt_bellman_iff] at hvertex
    exact (mem_minMaxSign_of_isMax hmax).2 (hvertex.imp_right fun ⟨edge, hedge, hpos⟩ =>
      ⟨edge, hedge, (bot_lt_edgeMap_iff hmono hunif family edge).1 hpos⟩)
  · rw [minMaxBellman_of_not_isMax hmax, bot_lt_inf_incomingInf_iff] at hvertex
    exact (mem_minMaxSign_of_not_isMax hmax).2 ⟨hvertex.1, fun edge hedge =>
      (bot_lt_edgeMap_iff hmono hunif family edge).1 (hvertex.2 edge hedge)⟩

/-- With monotone edge maps and finitely many edges, the least fixed point of the sign operator
lies inside the support of the least fixed point of the min-max Bellman operator. -/
theorem lfp_minMaxSignOrderHom_subset [Finite E] (hmono : T.IsMonotone) :
    OrderHom.lfp (T.minMaxSignOrderHom isMax lower upper) ⊆
      {vertex | ⊥ < OrderHom.lfp (minMaxBellmanOrderHom hmono isMax lower upper) vertex} := by
  refine OrderHom.lfp_le _ ?_
  have h := minMaxSign_subset_setOf_bot_lt_minMaxBellman (isMax := isMax) (lower := lower)
    (upper := upper) hmono (OrderHom.lfp (minMaxBellmanOrderHom hmono isMax lower upper))
  rwa [show T.minMaxBellman isMax lower upper
      (OrderHom.lfp (minMaxBellmanOrderHom hmono isMax lower upper)) =
      OrderHom.lfp (minMaxBellmanOrderHom hmono isMax lower upper) from
    (minMaxBellmanOrderHom hmono isMax lower upper).map_lfp] at h

/-- **Two-player positivity.**  When every edge map is above `⊥` at every point above `⊥` or
vanishes there, and there are finitely many edges, the support of the least fixed point of the
min-max Bellman operator is the least fixed point of the sign operator: a maximizing vertex is
in the support when its lower data are positive or some incoming edge is positive from the
support, a minimizing vertex when its upper data are positive and every incoming edge is. -/
theorem setOf_bot_lt_lfp_minMaxBellmanOrderHom [Finite E] (hmono : T.IsMonotone)
    (hunif : ∀ edge, (∀ point, ⊥ < point → ⊥ < T.edgeMap edge point) ∨
      ∀ point, ⊥ < point → T.edgeMap edge point = ⊥) :
    {vertex | ⊥ < OrderHom.lfp (minMaxBellmanOrderHom hmono isMax lower upper) vertex} =
      OrderHom.lfp (T.minMaxSignOrderHom isMax lower upper) := by
  refine Subset.antisymm ?_ (lfp_minMaxSignOrderHom_subset hmono)
  refine OrderHom.lfp_induction (minMaxBellmanOrderHom hmono isMax lower upper)
    (p := fun family => {vertex | ⊥ < family vertex} ⊆
      OrderHom.lfp (T.minMaxSignOrderHom isMax lower upper))
    (fun family hfamily _ => ?_) (fun s hs => ?_)
  · change {vertex | ⊥ < T.minMaxBellman isMax lower upper family vertex} ⊆ _
    rw [setOf_bot_lt_minMaxBellman hmono hunif family]
    exact (monotone_minMaxSign hfamily).trans
      (OrderHom.map_lfp (T.minMaxSignOrderHom isMax lower upper)).le
  · intro vertex hvertex
    change ⊥ < sSup s vertex at hvertex
    rw [sSup_apply, lt_iSup_iff] at hvertex
    obtain ⟨⟨family, hfamily⟩, hlt⟩ := hvertex
    exact hs family hfamily hlt

end SignLinear

/-! ### Comparison on the set where a post-fixed point exceeds a pre-fixed point -/

section Comparison

variable [∀ vertex : V, CompleteLinearOrder (Fiber vertex)]

variable {isMax : V → Prop} {lower upper : ∀ vertex, Fiber vertex}

/-- **Comparison through holonomies inside the excess set.**  On chains, with monotone edge maps
and finitely many edges, let `family` be a post-fixed point and `other` a pre-fixed point of the
Bellman operator.  Suppose that for every nonempty closed walk inside the set where `other` lies
strictly below `family`, whose holonomy has the value of `family` at its base as a post-fixed
point and the value of `other` there as a pre-fixed point, the first value lies below the
second.  Then `family ≤ other`. -/
theorem le_of_le_bellman_of_bellman_le_of_holonomy_of_lt [Finite E] (hmono : T.IsMonotone)
    {lower family other : ∀ vertex, Fiber vertex} (hfamily : family ≤ T.bellman lower family)
    (hother : T.bellman lower other ≤ other)
    (hholonomy : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      other base < family base →
      (∀ edge ∈ cycle.edges, other (G.source edge) < family (G.source edge) ∧
        other (G.target edge) < family (G.target edge)) →
      family base ≤ T.holonomy cycle (family base) →
        T.holonomy cycle (other base) ≤ other base → family base ≤ other base) :
    family ≤ other := by
  obtain ⟨hlower, hlax⟩ := bellman_le_iff.1 hother
  have hstep : ∀ vertex, other vertex < family vertex →
      ∃ edge, G.target edge = vertex ∧
        (family (G.target edge) ≤ T.edgeMap edge (family (G.source edge)) ∧
          other (G.source edge) < family (G.source edge) ∧
          other (G.target edge) < family (G.target edge)) ∧
          other (G.source edge) < family (G.source edge) := by
    intro vertex hlt
    have hpost : family vertex ≤ lower vertex ⊔ T.incomingSup family vertex := hfamily vertex
    have hsup : family vertex ≤ T.incomingSup family vertex := by
      rcases le_total (lower vertex) (T.incomingSup family vertex) with hle | hle
      · exact hpost.trans (sup_eq_right.2 hle).le
      · exact absurd ((hpost.trans (sup_eq_left.2 hle).le).trans (hlower vertex)) hlt.not_ge
    cases isEmpty_or_nonempty (IncomingAt (G := G) vertex) with
    | inl hempty =>
        have hbot : T.incomingSup family vertex = ⊥ := iSup_of_empty _
        exact absurd (hbot ▸ hsup) (bot_le.trans_lt hlt).not_ge
    | inr hne =>
        obtain ⟨⟨edge, hedge⟩, hattain⟩ := exists_edgeMap_eq_incomingSup (T := T) family vertex
        subst hedge
        have hedge : family (G.target edge) ≤ T.edgeMap edge (family (G.source edge)) :=
          hsup.trans hattain.ge
        have hsource : other (G.source edge) < family (G.source edge) := not_le.1 fun hle =>
          hlt.not_ge (hedge.trans ((hmono edge hle).trans (hlax edge)))
        exact ⟨edge, rfl, ⟨hedge, hsource, hlt⟩, hsource⟩
  refine fun vertex => not_lt.1 fun hlt => ?_
  obtain ⟨base, hbase, cycle, hpos, hcycle⟩ :=
    EdgeGraph.exists_closedWalk_of_forall_exists_incoming hstep hlt
  have hup : family base ≤ T.holonomy cycle (family base) :=
    walkMap_rel_of_forall_mem_edges (R := fun _ point other => other ≤ point) (fun _ => le_rfl)
      (fun _ _ _ _ hxy hyz => hyz.trans hxy) cycle (fun edge _ _ _ hxy => hmono edge hxy)
      fun edge hedge => (hcycle edge hedge).1
  exact hbase.not_ge (hholonomy base cycle hpos hbase
    (fun edge hedge => (hcycle edge hedge).2) hup (hlax.holonomy_le hmono cycle))

/-- **Comparison for min-max operators inside the excess set.**  On chains, with monotone edge
maps and finitely many edges, let `family` be a post-fixed point and `other` a pre-fixed point
of the min-max Bellman operator.  Suppose that for every nonempty closed walk inside the set
where `other` lies strictly below `family`, whose holonomy has the value of `family` at its base
as a post-fixed point and the value of `other` there as a pre-fixed point, the first value lies
below the second.  Then `family ≤ other`. -/
theorem le_of_le_minMaxBellman_of_minMaxBellman_le_of_lt [Finite E] (hmono : T.IsMonotone)
    {family other : ∀ vertex, Fiber vertex}
    (hfamily : family ≤ T.minMaxBellman isMax lower upper family)
    (hother : T.minMaxBellman isMax lower upper other ≤ other)
    (hholonomy : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      other base < family base →
      (∀ edge ∈ cycle.edges, other (G.source edge) < family (G.source edge) ∧
        other (G.target edge) < family (G.target edge)) →
      family base ≤ T.holonomy cycle (family base) →
        T.holonomy cycle (other base) ≤ other base → family base ≤ other base) :
    family ≤ other := by
  obtain ⟨strategy, hstrategy⟩ := T.exists_isTightStrategy isMax upper other
  refine le_of_le_bellman_of_bellman_le_of_holonomy_of_lt
    (T := T.restrictEdges (strategyEdges isMax strategy))
    (lower := strategyLower isMax lower upper strategy) (fun edge => hmono edge.1)
    (hfamily.trans (minMaxBellman_le_strategyBellman strategy family))
    ((strategyBellman_eq_of_isTightStrategy hstrategy).trans_le hother)
    fun base cycle hpos hbase hedges hup hdown => ?_
  rw [holonomy, walkMap_restrictEdges] at hup hdown
  refine hholonomy base cycle.ofRestrictEdges (by rwa [EdgeGraph.Walk.length_ofRestrictEdges])
    hbase (fun edge hedge => ?_) hup hdown
  rw [EdgeGraph.Walk.edges_ofRestrictEdges, List.mem_map] at hedge
  obtain ⟨edge, hmem, rfl⟩ := hedge
  exact hedges edge hmem

end Comparison

/-! ### Quantitative comparison -/

section Quantitative

open Subhomogeneous

variable {T : Transport G fun _ : V => ℝ≥0∞}
variable {isMax : V → Prop} {lower upper : ∀ _ : V, ℝ≥0∞}

/-- On chains with finitely many edges, the Bellman operator at a vertex is the lower data there,
or the value transported along some incoming edge. -/
theorem bellman_eq_lower_or_exists [Finite E] (lower family : V → ℝ≥0∞) (vertex : V) :
    T.bellman lower family vertex = lower vertex ∨ ∃ edge, G.target edge = vertex ∧
      T.bellman lower family vertex = T.edgeMap edge (family (G.source edge)) := by
  change lower vertex ⊔ T.incomingSup family vertex = lower vertex ∨ ∃ edge,
    G.target edge = vertex ∧
      lower vertex ⊔ T.incomingSup family vertex = T.edgeMap edge (family (G.source edge))
  rcases le_total (T.incomingSup family vertex) (lower vertex) with h | h
  · exact Or.inl (sup_eq_left.2 h)
  · cases isEmpty_or_nonempty (IncomingAt (G := G) vertex) with
    | inl hempty =>
        have hbot : T.incomingSup family vertex = ⊥ := iSup_of_empty _
        exact Or.inl (by rw [hbot, sup_bot_eq])
    | inr hne =>
        obtain ⟨⟨edge, hedge⟩, hattain⟩ := exists_edgeMap_eq_incomingSup (T := T) family vertex
        subst hedge
        exact Or.inr ⟨edge, rfl, (sup_eq_right.2 h).trans hattain.symm⟩

/-- Along a walk each of whose edges carries a family to within a factor `lam` of its value at the
target, the value at the finish is at most `lam ^ length` times the walk map of the value at the
start, for nondecreasing subhomogeneous edge maps. -/
theorem le_pow_mul_walkMap (hmono : T.IsMonotone)
    (hsub : ∀ edge, IsSubhomogeneous (T.edgeMap edge)) {family : V → ℝ≥0∞} {lam : ℝ≥0∞}
    (hlam : 1 ≤ lam) (hlamtop : lam ≠ ∞) {start finish : V} (walk : G.Walk start finish)
    (hedges : ∀ edge ∈ walk.edges,
      family (G.target edge) ≤ lam * T.edgeMap edge (family (G.source edge))) :
    family finish ≤ lam ^ walk.length * T.walkMap walk (family start) := by
  induction walk with
  | nil => simp
  | concat edge walk ih =>
      have ih' := ih fun e he => hedges e (by simp [he])
      rw [walkMap_concat, EdgeGraph.Walk.length_concat, pow_succ]
      calc family (G.target edge) ≤ lam * T.edgeMap edge (family (G.source edge)) :=
            hedges edge (by simp)
        _ ≤ lam * T.edgeMap edge (lam ^ walk.length * T.walkMap walk (family start)) :=
            mul_le_mul_right (hmono edge ih') lam
        _ ≤ lam * (lam ^ walk.length * T.edgeMap edge (T.walkMap walk (family start))) :=
            mul_le_mul_right
              (hsub edge _ (one_le_pow₀ hlam) (ENNReal.pow_ne_top hlamtop) _) lam
        _ = lam ^ walk.length * lam * T.edgeMap edge (T.walkMap walk (family start)) := by ring

/-- Along a walk each of whose edges carries a family below `lam` times its value at the target,
the walk map of the value at the start is at most `lam ^ length` times the value at the finish,
for nondecreasing subhomogeneous edge maps. -/
theorem walkMap_le_pow_mul (hmono : T.IsMonotone)
    (hsub : ∀ edge, IsSubhomogeneous (T.edgeMap edge)) {family : V → ℝ≥0∞} {lam : ℝ≥0∞}
    (hlam : 1 ≤ lam) (hlamtop : lam ≠ ∞) {start finish : V} (walk : G.Walk start finish)
    (hedges : ∀ edge ∈ walk.edges,
      T.edgeMap edge (family (G.source edge)) ≤ lam * family (G.target edge)) :
    T.walkMap walk (family start) ≤ lam ^ walk.length * family finish := by
  induction walk with
  | nil => simp
  | concat edge walk ih =>
      have ih' := ih fun e he => hedges e (by simp [he])
      rw [walkMap_concat, EdgeGraph.Walk.length_concat, pow_succ]
      calc T.edgeMap edge (T.walkMap walk (family start))
          ≤ T.edgeMap edge (lam ^ walk.length * family (G.source edge)) := hmono edge ih'
        _ ≤ lam ^ walk.length * T.edgeMap edge (family (G.source edge)) :=
            hsub edge _ (one_le_pow₀ hlam) (ENNReal.pow_ne_top hlamtop) _
        _ ≤ lam ^ walk.length * (lam * family (G.target edge)) :=
            mul_le_mul_right (hedges edge (by simp)) _
        _ = lam ^ walk.length * lam * family (G.target edge) := by ring

/-- **Quantitative comparison.**  On finitely many vertices and edges, with nondecreasing
subhomogeneous edge maps on `[0, ∞]`, let `a` and `b` be families with `a ≤ lam * B a` and
`B b ≤ lam' * b` for the min-max Bellman operator `B`, where `lam` and `lam'` are finite and at
least `1`.  Let `rho ≥ 1` be finite, and suppose that at the base of every simple cycle of length
`k` inside the set where `a > rho * b`, whose holonomy `h` has `a ≤ lam ^ k * h a` and
`h b ≤ lam' ^ k * b` there, `a ≤ rho * b` holds.  Then `a ≤ (lam * lam') ^ n * rho * b` at every
vertex, where `n` is the number of vertices.  The constant is that of a single simple cycle, not a
product over simple cycles: tracing a vertex where the bound fails backwards along edges attaining
the operators closes a simple cycle at whose base the hypothesis fails. -/
theorem le_pow_mul_of_le_mul_minMaxBellman [Finite V] [Finite E] (hmono : T.IsMonotone)
    (hsub : ∀ edge, IsSubhomogeneous (T.edgeMap edge)) {a b : V → ℝ≥0∞} {lam lam' rho : ℝ≥0∞}
    (hlam : 1 ≤ lam) (hlamtop : lam ≠ ∞) (hlam' : 1 ≤ lam') (hlamtop' : lam' ≠ ∞)
    (hrho : 1 ≤ rho) (hrhotop : rho ≠ ∞)
    (ha : ∀ vertex, a vertex ≤ lam * T.minMaxBellman isMax lower upper a vertex)
    (hb : ∀ vertex, T.minMaxBellman isMax lower upper b vertex ≤ lam' * b vertex)
    (hcycle : ∀ (base : V) (cycle : G.Walk base base), cycle.IsSimpleCycle →
      rho * b base < a base →
      (∀ edge ∈ cycle.edges, rho * b (G.source edge) < a (G.source edge) ∧
        rho * b (G.target edge) < a (G.target edge)) →
      a base ≤ lam ^ cycle.length * T.holonomy cycle (a base) →
      T.holonomy cycle (b base) ≤ lam' ^ cycle.length * b base → a base ≤ rho * b base)
    (vertex : V) : a vertex ≤ (lam * lam') ^ Nat.card V * rho * b vertex := by
  classical
  have := Fintype.ofFinite V
  set μ := lam * lam' with hμ
  have hμ1 : 1 ≤ μ := one_le_mul_of_one_le_of_one_le hlam hlam'
  have hμtop : μ ≠ ∞ := ENNReal.mul_ne_top hlamtop hlamtop'
  have hA0 : ∀ j v, μ ^ j * rho * b v < a v → rho * b v < a v := fun j v h =>
    lt_of_le_of_lt (by
      calc rho * b v = 1 * rho * b v := by ring
        _ ≤ μ ^ j * rho * b v := by gcongr; exact one_le_pow₀ hμ1) h
  -- One backward step from a vertex where the bound fails at level `j + 1`.
  have hstep : ∀ j v, μ ^ (j + 1) * rho * b v < a v → ∃ edge, G.target edge = v ∧
      (a v ≤ lam * T.edgeMap edge (a (G.source edge)) ∧
        T.edgeMap edge (b (G.source edge)) ≤ lam' * b v) ∧
      μ ^ j * rho * b (G.source edge) < a (G.source edge) := by
    intro j v hv
    have hc1 : 1 ≤ μ ^ j * rho := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hμ1) hrho
    have hctop : μ ^ j * rho ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top hμtop) hrhotop
    have hdata : ∀ d, a v ≤ lam * d → d ≤ lam' * b v → False := fun d h1 h2 => by
      refine lt_irrefl (a v) (lt_of_le_of_lt ?_ hv)
      calc a v ≤ lam * d := h1
        _ ≤ lam * (lam' * b v) := mul_le_mul_right h2 lam
        _ = μ * 1 * b v := by ring
        _ ≤ μ ^ (j + 1) * rho * b v := by
            gcongr
            exact le_self_pow₀ hμ1 (Nat.succ_ne_zero j)
    have hedge : ∀ edge, G.target edge = v → a v ≤ lam * T.edgeMap edge (a (G.source edge)) →
        T.edgeMap edge (b (G.source edge)) ≤ lam' * b v →
        μ ^ j * rho * b (G.source edge) < a (G.source edge) := by
      intro edge _ h1 h2
      refine not_le.1 fun hle => lt_irrefl (a v) (lt_of_le_of_lt ?_ hv)
      calc a v ≤ lam * T.edgeMap edge (a (G.source edge)) := h1
        _ ≤ lam * T.edgeMap edge (μ ^ j * rho * b (G.source edge)) :=
            mul_le_mul_right (hmono edge hle) _
        _ ≤ lam * (μ ^ j * rho * T.edgeMap edge (b (G.source edge))) :=
            mul_le_mul_right (hsub edge _ hc1 hctop _) _
        _ ≤ lam * (μ ^ j * rho * (lam' * b v)) := by gcongr
        _ = μ ^ (j + 1) * rho * b v := by rw [hμ, pow_succ]; ring
    by_cases hmax : isMax v
    · have hav := ha v
      have hbv := hb v
      rw [minMaxBellman_of_isMax hmax] at hav hbv
      have hbsup : ∀ edge, G.target edge = v →
          T.edgeMap edge (b (G.source edge)) ≤ lam' * b v := by
        rintro edge rfl
        exact (edgeMap_le_incomingSup b edge).trans ((le_sup_right : _ ≤ lower _ ⊔ _).trans hbv)
      rcases bellman_eq_lower_or_exists (T := T) lower a v with heq | ⟨edge, hedge', heq⟩
      · exact (hdata (lower v) (heq ▸ hav) ((le_sup_left : _ ≤ _ ⊔ T.incomingSup b v).trans
          hbv)).elim
      · exact ⟨edge, hedge', ⟨heq ▸ hav, hbsup edge hedge'⟩,
          hedge edge hedge' (heq ▸ hav) (hbsup edge hedge')⟩
    · obtain ⟨option, hoption⟩ := T.exists_minOptionValue_eq upper b v
      have hav : a v ≤ lam * T.minOptionValue upper a v option :=
        (ha v).trans (mul_le_mul_right (minMaxBellman_le_minOptionValue hmax a option) lam)
      have hbv : T.minOptionValue upper b v option ≤ lam' * b v := by
        rw [hoption, ← minMaxBellman_of_not_isMax hmax]
        exact hb v
      rcases option with _ | ⟨edge, hedge'⟩
      · exact (hdata (upper v) hav hbv).elim
      · subst hedge'
        exact ⟨edge, rfl, ⟨hav, hbv⟩, hedge edge rfl hav hbv⟩
  refine not_lt.1 fun hN => ?_
  -- A backward walk of `n` edges, every edge satisfying the comparison.
  have hwalk : ∀ m ≤ Nat.card V, ∃ start, μ ^ (Nat.card V - m) * rho * b start < a start ∧
      ∃ walk : G.Walk start vertex, walk.length = m ∧ ∀ edge ∈ walk.edges,
        (a (G.target edge) ≤ lam * T.edgeMap edge (a (G.source edge)) ∧
          T.edgeMap edge (b (G.source edge)) ≤ lam' * b (G.target edge)) ∧
        rho * b (G.source edge) < a (G.source edge) ∧
          rho * b (G.target edge) < a (G.target edge) := by
    intro m
    induction m with
    | zero =>
        intro _
        exact ⟨vertex, by rw [Nat.sub_zero]; exact hN, .nil, rfl, by simp⟩
    | succ m ih =>
        intro hm
        obtain ⟨start, hstart, walk, hlength, hedges⟩ := ih (Nat.le_of_succ_le hm)
        have hidx : Nat.card V - m = Nat.card V - (m + 1) + 1 := by omega
        rw [hidx] at hstart
        obtain ⟨edge, rfl, hrel, hsource⟩ := hstep _ _ hstart
        refine ⟨G.source edge, hsource, (EdgeGraph.Walk.singleton edge).append walk, ?_, ?_⟩
        · rw [EdgeGraph.Walk.length_append, EdgeGraph.Walk.length_singleton, hlength,
            Nat.add_comm]
        · intro edge' hedge'
          rw [EdgeGraph.Walk.edges_append, EdgeGraph.Walk.edges_singleton, List.singleton_append,
            List.mem_cons] at hedge'
          rcases hedge' with rfl | hedge'
          · exact ⟨hrel, hA0 _ _ hsource, hA0 _ _ hstart⟩
          · exact hedges edge' hedge'
  obtain ⟨start, -, walk, hlength, hedges⟩ := hwalk (Nat.card V) le_rfl
  have hdup : ¬walk.visited.Nodup := fun hnodup => by
    have hle := hnodup.length_le_card
    rw [EdgeGraph.Walk.length_visited, hlength, ← Nat.card_eq_fintype_card] at hle
    omega
  obtain ⟨_, _, cycle, _, hpos, hsplit⟩ := walk.exists_closedSubwalk_of_not_nodup hdup
  obtain ⟨base, simple, -, hsimple, hsimpleSub, -⟩ := cycle.exists_isSimpleCycle_subset hpos
  have hQ := fun edge (hedge : edge ∈ simple.edges) => hedges edge (by
    rw [hsplit]
    exact List.mem_append_left _ (List.mem_append_right _ (hsimpleSub hedge)))
  obtain ⟨last, _, hlast, hlastEdges⟩ := simple.exists_last_edge hsimple.1
  have hbase : rho * b base < a base := by
    have h := (hQ last (by rw [hlastEdges]; simp)).2.2
    rwa [hlast] at h
  exact (hcycle base simple hsimple hbase (fun edge hedge => (hQ edge hedge).2)
    (le_pow_mul_walkMap hmono hsub hlam hlamtop simple fun edge hedge => (hQ edge hedge).1.1)
    (walkMap_le_pow_mul hmono hsub hlam' hlamtop' simple fun edge hedge => (hQ edge hedge).1.2)
    ).not_gt hbase

/-- **Small residual means close.**  On finitely many vertices and edges, with nondecreasing
subhomogeneous edge maps on `[0, ∞]`, let `x` be a fixed point of the min-max Bellman operator
`B` and `y` a family with residual factor `lam`: `y ≤ lam * B y` and `B y ≤ lam * y`, with
`1 ≤ lam < ∞`.  Suppose that at the base of every simple cycle of length `k` with holonomy `h`,
`y ≤ lam ^ k * h y` and `h x ≤ x` there give `y ≤ rho * x` when the simple cycle lies in the set
where `y > rho * x`, and `x ≤ h x` and `h y ≤ lam ^ k * y` there give `x ≤ rho' * y` when it lies in
the set where `x > rho' * y`, for finite `rho, rho' ≥ 1`.  Then
`y ≤ lam ^ n * rho * x` and `x ≤ lam ^ n * rho' * y` at every vertex, where `n` is the number of
vertices. -/
theorem le_pow_mul_of_minMaxBellman_eq_of_residual [Finite V] [Finite E] (hmono : T.IsMonotone)
    (hsub : ∀ edge, IsSubhomogeneous (T.edgeMap edge)) {x y : V → ℝ≥0∞} {lam rho rho' : ℝ≥0∞}
    (hlam : 1 ≤ lam) (hlamtop : lam ≠ ∞) (hrho : 1 ≤ rho) (hrhotop : rho ≠ ∞)
    (hrho' : 1 ≤ rho') (hrhotop' : rho' ≠ ∞) (hx : T.minMaxBellman isMax lower upper x = x)
    (hy : ∀ vertex, y vertex ≤ lam * T.minMaxBellman isMax lower upper y vertex)
    (hy' : ∀ vertex, T.minMaxBellman isMax lower upper y vertex ≤ lam * y vertex)
    (hupper : ∀ (base : V) (cycle : G.Walk base base), cycle.IsSimpleCycle →
      rho * x base < y base →
      (∀ edge ∈ cycle.edges, rho * x (G.source edge) < y (G.source edge) ∧
        rho * x (G.target edge) < y (G.target edge)) →
      y base ≤ lam ^ cycle.length * T.holonomy cycle (y base) →
      T.holonomy cycle (x base) ≤ x base → y base ≤ rho * x base)
    (hlower : ∀ (base : V) (cycle : G.Walk base base), cycle.IsSimpleCycle →
      rho' * y base < x base →
      (∀ edge ∈ cycle.edges, rho' * y (G.source edge) < x (G.source edge) ∧
        rho' * y (G.target edge) < x (G.target edge)) →
      x base ≤ T.holonomy cycle (x base) →
      T.holonomy cycle (y base) ≤ lam ^ cycle.length * y base → x base ≤ rho' * y base)
    (vertex : V) :
    y vertex ≤ lam ^ Nat.card V * rho * x vertex ∧
      x vertex ≤ lam ^ Nat.card V * rho' * y vertex := by
  constructor
  · simpa using le_pow_mul_of_le_mul_minMaxBellman hmono hsub hlam hlamtop le_rfl
      ENNReal.one_ne_top hrho hrhotop hy (fun vertex => by rw [hx, one_mul])
      (fun base cycle hsimple hbase hedges hup hdown =>
        hupper base cycle hsimple hbase hedges hup (by simpa using hdown))
      vertex
  · simpa using le_pow_mul_of_le_mul_minMaxBellman hmono hsub le_rfl ENNReal.one_ne_top hlam
      hlamtop hrho' hrhotop' (fun vertex => by rw [hx, one_mul]) hy'
      (fun base cycle hsimple hbase hedges hup hdown =>
        hlower base cycle hsimple hbase hedges (by simpa using hup) hdown)
      vertex

end Quantitative

/-! ### Concave min-max networks: the certificate -/

namespace IsConcaveOnFinite

open Subhomogeneous

variable {T : Transport G fun _ : V => ℝ≥0∞} {R : Transport G fun _ : V => ℝ}
variable {isMax : V → Prop} {lower upper : ∀ _ : V, ℝ≥0∞}

/-- The edge maps of a transport concave on finite values are subhomogeneous. -/
theorem isSubhomogeneous_edgeMap (hT : IsConcaveOnFinite T R) (edge : E) :
    IsSubhomogeneous (T.edgeMap edge) :=
  isSubhomogeneous_of_ofReal (hT.isConcaveMonotoneSelfMap edge) fun _ hx =>
    hT.edgeMap_ofReal edge hx

/-- **Comparison at the base of a closed walk.**  For a transport concave on finite values, let
the real holonomy of a closed walk be the identity on no interval `[0, p]` with `0 < p`.  Then a
finite post-fixed value of its holonomy lies below every positive pre-fixed value. -/
theorem le_of_le_holonomy_of_holonomy_le (hT : IsConcaveOnFinite T R) {base : V}
    (cycle : G.Walk base base) (hid : ∀ p : ℝ, 0 < p → ¬EqOn (R.holonomy cycle) id (Icc 0 p))
    {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ 0) (hup : a ≤ T.holonomy cycle a)
    (hdown : T.holonomy cycle b ≤ b) : a ≤ b := by
  rcases eq_or_ne b ∞ with rfl | hbtop
  · exact le_top
  have hconc := hT.isConcaveMonotoneSelfMap_walkMap cycle
  have hab := ENNReal.ofReal_toReal ha
  have hbb := ENNReal.ofReal_toReal hbtop
  have hp : 0 ≤ a.toReal := ENNReal.toReal_nonneg
  have hq : 0 < b.toReal := ENNReal.toReal_pos hb hbtop
  rw [← hab, holonomy, hT.walkMap_ofReal cycle hp] at hup
  rw [← hbb, holonomy, hT.walkMap_ofReal cycle hq.le] at hdown
  have hup' := (ENNReal.ofReal_le_ofReal_iff (hconc.mapsTo hp)).1 hup
  have hdown' := (ENNReal.ofReal_le_ofReal_iff hq.le).1 hdown
  rw [← hab, ← hbb]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases hp.eq_or_lt with h0 | hp'
  · rw [← h0]
    exact hq.le
  · exact le_of_le_apply_of_apply_le_of_not_eqOn hconc.concaveOn
      (hconc.mapsTo (mem_Ici.2 le_rfl)) hup' hq hdown' (hid _ hp')

/-- **Comparison on the support.**  Let `y` be a finite post-fixed point and `z` a pre-fixed
point of the min-max Bellman operator of a transport concave on finite values, with `y`
vanishing wherever `z` does.  If no nonempty closed walk inside the support of `y` has a real
holonomy equal to the identity on an interval `[0, p]` with `0 < p`, then `y ≤ z`. -/
theorem le_of_le_minMaxBellman_of_minMaxBellman_le_of_support [Finite E] (hmono : T.IsMonotone)
    (hT : IsConcaveOnFinite T R) {y z : ∀ _ : V, ℝ≥0∞}
    (hy : y ≤ T.minMaxBellman isMax lower upper y) (hyfin : ∀ vertex, y vertex ≠ ∞)
    (hz : T.minMaxBellman isMax lower upper z ≤ z)
    (hsupp : ∀ vertex, z vertex = 0 → y vertex = 0)
    (hcycle : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ edge ∈ cycle.edges, y (G.source edge) ≠ 0 ∧ y (G.target edge) ≠ 0) →
      ∀ p : ℝ, 0 < p → ¬EqOn (R.holonomy cycle) id (Icc 0 p)) :
    y ≤ z := by
  refine le_of_le_minMaxBellman_of_minMaxBellman_le_of_lt hmono hy hz
    fun base cycle hpos hbase hedges hup hdown => ?_
  have hne : ∀ vertex, z vertex < y vertex → y vertex ≠ 0 := fun vertex h =>
    (zero_le.trans_lt h).ne'
  exact hT.le_of_le_holonomy_of_holonomy_le cycle
    (hcycle base cycle hpos fun edge hedge =>
      ⟨hne _ (hedges edge hedge).1, hne _ (hedges edge hedge).2⟩)
    (hyfin base) (fun h => hne base hbase (hsupp base h)) hup hdown

/-- **Comparison on the support, through simple cycles.**  On finitely many vertices and edges,
let `y` be a finite post-fixed point and `z` a pre-fixed point of the min-max Bellman operator of
a transport concave on finite values, with `y` vanishing wherever `z` does.  If no simple cycle
inside the support of `y` has a real holonomy equal to the identity on an interval `[0, p]` with
`0 < p`, then `y ≤ z`.  This is the quantitative comparison with all factors `1`. -/
theorem le_of_le_minMaxBellman_of_minMaxBellman_le_of_isSimpleCycle [Finite V]
    [Finite E] (hmono : T.IsMonotone) (hT : IsConcaveOnFinite T R) {y z : ∀ _ : V, ℝ≥0∞}
    (hy : y ≤ T.minMaxBellman isMax lower upper y) (hyfin : ∀ vertex, y vertex ≠ ∞)
    (hz : T.minMaxBellman isMax lower upper z ≤ z)
    (hsupp : ∀ vertex, z vertex = 0 → y vertex = 0)
    (hcycle : ∀ (base : V) (cycle : G.Walk base base), cycle.IsSimpleCycle →
      (∀ edge ∈ cycle.edges, y (G.source edge) ≠ 0 ∧ y (G.target edge) ≠ 0) →
      ∀ p : ℝ, 0 < p → ¬EqOn (R.holonomy cycle) id (Icc 0 p)) :
    y ≤ z := by
  intro vertex
  have hne : ∀ vertex, z vertex < y vertex → y vertex ≠ 0 := fun vertex h =>
    (zero_le.trans_lt h).ne'
  have h := Transport.le_pow_mul_of_le_mul_minMaxBellman hmono hT.isSubhomogeneous_edgeMap
    le_rfl ENNReal.one_ne_top le_rfl ENNReal.one_ne_top le_rfl ENNReal.one_ne_top
    (a := y) (b := z) (fun vertex => by rw [one_mul]; exact hy vertex)
    (fun vertex => by rw [one_mul]; exact hz vertex)
    (fun base cycle hsimple hbase hedges hup hdown => by
      simp only [one_mul, one_pow] at hbase hedges hup hdown ⊢
      exact hT.le_of_le_holonomy_of_holonomy_le cycle
        (hcycle base cycle hsimple fun edge hedge =>
          ⟨hne _ (hedges edge hedge).1, hne _ (hedges edge hedge).2⟩)
        (hyfin base) (fun h => hne base hbase (hsupp base h)) hup hdown) vertex
  simpa using h

/-- **Uniqueness on a common support.**  On finitely many vertices and edges, two finite fixed
points of the min-max Bellman operator of a transport concave on finite values that vanish at the
same vertices coincide, if no simple cycle inside their common support has a real holonomy equal
to the identity on an interval `[0, p]` with `0 < p`. -/
theorem eq_of_minMaxBellman_eq_of_support [Finite V] [Finite E] (hmono : T.IsMonotone)
    (hT : IsConcaveOnFinite T R) {y w : ∀ _ : V, ℝ≥0∞}
    (hy : T.minMaxBellman isMax lower upper y = y) (hyfin : ∀ vertex, y vertex ≠ ∞)
    (hw : T.minMaxBellman isMax lower upper w = w) (hwfin : ∀ vertex, w vertex ≠ ∞)
    (hsupp : ∀ vertex, y vertex = 0 ↔ w vertex = 0)
    (hcycle : ∀ (base : V) (cycle : G.Walk base base), cycle.IsSimpleCycle →
      (∀ edge ∈ cycle.edges, y (G.source edge) ≠ 0 ∧ y (G.target edge) ≠ 0) →
      ∀ p : ℝ, 0 < p → ¬EqOn (R.holonomy cycle) id (Icc 0 p)) :
    y = w :=
  le_antisymm
    (hT.le_of_le_minMaxBellman_of_minMaxBellman_le_of_isSimpleCycle hmono hy.ge hyfin
      hw.le (fun vertex => (hsupp vertex).2) hcycle)
    (hT.le_of_le_minMaxBellman_of_minMaxBellman_le_of_isSimpleCycle hmono hw.ge hwfin
      hy.le (fun vertex => (hsupp vertex).1) fun base cycle hsimple hedges =>
        hcycle base cycle hsimple fun edge hedge =>
          ⟨fun h => (hedges edge hedge).1 ((hsupp _).1 h),
            fun h => (hedges edge hedge).2 ((hsupp _).1 h)⟩)

/-- **The certificate, support form.**  On finitely many vertices and edges, a finite fixed point
`y` of the min-max Bellman operator of a transport concave on finite values is its least fixed
point as soon as `y` vanishes wherever the least fixed point does and no simple cycle inside the
support of `y` has a real holonomy equal to the identity on an interval `[0, p]` with `0 < p`. -/
theorem eq_lfp_of_minMaxBellman_eq_of_support [Finite V] [Finite E] (hmono : T.IsMonotone)
    (hT : IsConcaveOnFinite T R) {y : ∀ _ : V, ℝ≥0∞}
    (hy : T.minMaxBellman isMax lower upper y = y) (hyfin : ∀ vertex, y vertex ≠ ∞)
    (hsupp : ∀ vertex,
      OrderHom.lfp (minMaxBellmanOrderHom hmono isMax lower upper) vertex = 0 → y vertex = 0)
    (hcycle : ∀ (base : V) (cycle : G.Walk base base), cycle.IsSimpleCycle →
      (∀ edge ∈ cycle.edges, y (G.source edge) ≠ 0 ∧ y (G.target edge) ≠ 0) →
      ∀ p : ℝ, 0 < p → ¬EqOn (R.holonomy cycle) id (Icc 0 p)) :
    y = OrderHom.lfp (minMaxBellmanOrderHom hmono isMax lower upper) :=
  le_antisymm
    (hT.le_of_le_minMaxBellman_of_minMaxBellman_le_of_isSimpleCycle hmono hy.ge hyfin
      (minMaxBellmanOrderHom hmono isMax lower upper).map_lfp.le hsupp hcycle)
    (OrderHom.lfp_le _ hy.le)

/-- **The certificate.**  On finitely many vertices and edges, let `y` be a finite fixed point of
the min-max Bellman operator of a transport concave on finite values, whose support lies inside
the least fixed point of the sign operator.  If no simple cycle inside the support of `y` has a
real holonomy equal to the identity on an interval `[0, p]` with `0 < p`, then `y` is the least
fixed point of the min-max operator.  Every hypothesis is checked on `y` alone: the fixed-point
equation by substitution, the support by a computation on sets of vertices, and the condition on
simple cycles inside the support. -/
theorem eq_lfp_of_minMaxBellman_eq_of_subset_lfp_minMaxSign [Finite V] [Finite E]
    (hmono : T.IsMonotone) (hT : IsConcaveOnFinite T R) {y : ∀ _ : V, ℝ≥0∞}
    (hy : T.minMaxBellman isMax lower upper y = y) (hyfin : ∀ vertex, y vertex ≠ ∞)
    (hsupp : {vertex | y vertex ≠ 0} ⊆ OrderHom.lfp (T.minMaxSignOrderHom isMax lower upper))
    (hcycle : ∀ (base : V) (cycle : G.Walk base base), cycle.IsSimpleCycle →
      (∀ edge ∈ cycle.edges, y (G.source edge) ≠ 0 ∧ y (G.target edge) ≠ 0) →
      ∀ p : ℝ, 0 < p → ¬EqOn (R.holonomy cycle) id (Icc 0 p)) :
    y = OrderHom.lfp (minMaxBellmanOrderHom hmono isMax lower upper) := by
  refine hT.eq_lfp_of_minMaxBellman_eq_of_support hmono hy hyfin (fun vertex hzero => ?_) hcycle
  by_contra hne
  have hpos := lfp_minMaxSignOrderHom_subset hmono (hsupp hne)
  change ⊥ < OrderHom.lfp (minMaxBellmanOrderHom hmono isMax lower upper) vertex at hpos
  rw [hzero] at hpos
  exact lt_irrefl _ hpos

/-- A nondecreasing edge map concave on finite values and continuous at `∞` is positive at every
positive input or vanishes there. -/
theorem pos_or_eq_bot (hmono : T.IsMonotone) (hT : IsConcaveOnFinite T R) {edge : E}
    (hcont : ContinuousAt (T.edgeMap edge) ∞) :
    (∀ point, ⊥ < point → ⊥ < T.edgeMap edge point) ∨
      ∀ point, ⊥ < point → T.edgeMap edge point = ⊥ := by
  rcases (hT.isSubhomogeneous_edgeMap edge).pos_or_eq_zero (hmono edge) hcont with hpos | hzero
  · exact Or.inl hpos
  · exact Or.inr fun point _ => hzero point

/-- **Two-player positivity for concave networks.**  For a transport concave on finite values,
with edge maps continuous at `∞` and finitely many edges, the support of the least fixed point of
the min-max Bellman operator is the least fixed point of the sign operator. -/
theorem setOf_pos_lfp_minMaxBellmanOrderHom [Finite E] (hmono : T.IsMonotone)
    (hT : IsConcaveOnFinite T R) (hcont : ∀ edge, ContinuousAt (T.edgeMap edge) ∞) :
    {vertex | 0 < OrderHom.lfp (minMaxBellmanOrderHom hmono isMax lower upper) vertex} =
      OrderHom.lfp (T.minMaxSignOrderHom isMax lower upper) :=
  setOf_bot_lt_lfp_minMaxBellmanOrderHom hmono fun _ => hT.pos_or_eq_bot hmono (hcont _)

/-! ### Concave min-max networks: small residual means close -/

/-- **Small residual means close, for concave networks with a crossing on every simple cycle.**
On finitely many vertices and edges, let the transport be concave on finite values, and suppose
that the real holonomy `h` of every simple cycle, read from each of its vertices, has points
`0 ≤ t` and `π ≥ 2 t` with `t < h t`, `h π = π` and `2 (π - t) ≤ κ (h t - t)`, for one constant
`κ ≥ 0`.  Let `x` be a fixed point of the min-max Bellman operator and `y` a family, both finite
and positive at every vertex, with `y ≤ lam * B y` and `B y ≤ lam * y`, where `1 ≤ lam` and
`κ (lam ^ n - 1) ≤ 1` for the number `n` of vertices.  Then `y` and `x` are within the factor
`lam ^ n * (1 + κ (lam ^ n - 1))` of each other at every vertex.

For `κ` large enough the hypothesis on simple cycles holds with `t = 0` when the holonomy is
positive at `0` and has a positive fixed point `π`, where `κ = 2 π / h 0` suffices, and with any
`0 < t ≤ π / 2` when the holonomy fixes `0` and has a positive fixed point `π` below which it is
not the identity.  Simple cycles whose holonomy has no positive fixed point are not covered. -/
theorem le_pow_mul_of_minMaxBellman_eq_of_residual [Finite V] [Finite E] (hmono : T.IsMonotone)
    (hT : IsConcaveOnFinite T R) {κ lam : ℝ} (hκ : 0 ≤ κ) (hlam : 1 ≤ lam)
    (hsmall : κ * (lam ^ Nat.card V - 1) ≤ 1)
    (hcycle : ∀ (base : V) (cycle : G.Walk base base), cycle.IsSimpleCycle →
      ∃ t π : ℝ, 0 ≤ t ∧ 2 * t ≤ π ∧ t < R.holonomy cycle t ∧ R.holonomy cycle π = π ∧
        2 * (π - t) ≤ κ * (R.holonomy cycle t - t))
    {x y : V → ℝ≥0∞} (hx : T.minMaxBellman isMax lower upper x = x)
    (hxpos : ∀ vertex, x vertex ≠ 0) (hxfin : ∀ vertex, x vertex ≠ ∞)
    (hypos : ∀ vertex, y vertex ≠ 0) (hyfin : ∀ vertex, y vertex ≠ ∞)
    (hy : ∀ vertex, y vertex ≤ ENNReal.ofReal lam * T.minMaxBellman isMax lower upper y vertex)
    (hy' : ∀ vertex, T.minMaxBellman isMax lower upper y vertex ≤ ENNReal.ofReal lam * y vertex)
    (vertex : V) :
    y vertex ≤ ENNReal.ofReal (lam ^ Nat.card V * (1 + κ * (lam ^ Nat.card V - 1))) * x vertex ∧
      x vertex ≤
        ENNReal.ofReal (lam ^ Nat.card V * (1 + κ * (lam ^ Nat.card V - 1))) * y vertex := by
  classical
  have := Fintype.ofFinite V
  have hlam0 : 0 ≤ lam := zero_le_one.trans hlam
  have hpow1 : 1 ≤ lam ^ Nat.card V := one_le_pow₀ hlam
  have hρ1 : 1 ≤ 1 + κ * (lam ^ Nat.card V - 1) := by
    have := mul_nonneg hκ (sub_nonneg.2 hpow1)
    linarith
  -- The data of a simple cycle, with the factor `lam ^ k` of its length.
  have hdata : ∀ (base : V) (cycle : G.Walk base base), cycle.IsSimpleCycle →
      ∃ t π : ℝ, 0 ≤ t ∧ t < π ∧ t < R.holonomy cycle t ∧ R.holonomy cycle π = π ∧
        2 * (lam ^ cycle.length - 1) * (π - t) ≤ R.holonomy cycle t - t ∧
        (lam ^ cycle.length - 1) * t < R.holonomy cycle t - t ∧
        2 * (π - t) / (R.holonomy cycle t - t) * (lam ^ cycle.length - 1) ≤
          κ * (lam ^ Nat.card V - 1) ∧
        (π - t) / (R.holonomy cycle t - t) * (lam ^ cycle.length - 1) ≤
          κ * (lam ^ Nat.card V - 1) ∧ 1 ≤ lam ^ cycle.length := by
    intro base cycle hsimple
    obtain ⟨t, π, ht, h2t, hft, hfπ, hκt⟩ := hcycle base cycle hsimple
    have htπ : t < π := by
      by_contra hle
      have hπt : π = t := by linarith
      rw [hπt] at hfπ
      linarith
    have he : 0 < R.holonomy cycle t - t := sub_pos.2 hft
    have hk : cycle.length ≤ Nat.card V :=
      hsimple.length_le_card.trans_eq Nat.card_eq_fintype_card.symm
    have hk1 : 1 ≤ lam ^ cycle.length := one_le_pow₀ hlam
    have hkn : lam ^ cycle.length ≤ lam ^ Nat.card V := pow_le_pow_right₀ hlam hk
    have e1 : (lam ^ cycle.length - 1) * (2 * (π - t)) ≤
        (lam ^ cycle.length - 1) * (κ * (R.holonomy cycle t - t)) :=
      mul_le_mul_of_nonneg_left hκt (by linarith)
    have e2 : (lam ^ cycle.length - 1) * κ * (R.holonomy cycle t - t) ≤
        (lam ^ Nat.card V - 1) * κ * (R.holonomy cycle t - t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hκ) he.le
    have e3 : (lam ^ Nat.card V - 1) * κ * (R.holonomy cycle t - t) ≤
        1 * (R.holonomy cycle t - t) :=
      mul_le_mul_of_nonneg_right (by linarith) he.le
    have e0 : (lam ^ cycle.length - 1) * (2 * t) ≤ (lam ^ cycle.length - 1) * (2 * (π - t)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hc2 : 2 * (π - t) / (R.holonomy cycle t - t) ≤ κ := (div_le_iff₀ he).2 hκt
    have hc1 : (π - t) / (R.holonomy cycle t - t) ≤ κ := (div_le_iff₀ he).2 (by linarith)
    refine ⟨t, π, ht, htπ, hft, hfπ, by linarith, by linarith,
      mul_le_mul hc2 (by linarith) (by linarith) hκ,
      mul_le_mul hc1 (by linarith) (by linarith) hκ, hk1⟩
  obtain ⟨hupper, hlower⟩ := Transport.le_pow_mul_of_minMaxBellman_eq_of_residual hmono
    hT.isSubhomogeneous_edgeMap
    (ENNReal.one_le_ofReal.2 hlam) ENNReal.ofReal_ne_top (ENNReal.one_le_ofReal.2 hρ1)
    ENNReal.ofReal_ne_top (ENNReal.one_le_ofReal.2 hρ1) ENNReal.ofReal_ne_top hx hy hy'
    (fun base cycle hsimple _ _ hup hdown => by
      obtain ⟨t, π, ht, htπ, hft, hfπ, hsm, -, hcoef, -, hk1⟩ := hdata base cycle hsimple
      have hconc := hT.isConcaveMonotoneSelfMap_walkMap cycle
      have hp := ENNReal.toReal_pos (hypos base) (hyfin base)
      have hq := ENNReal.toReal_pos (hxpos base) (hxfin base)
      have hyb := ENNReal.ofReal_toReal (hyfin base)
      have hxb := ENNReal.ofReal_toReal (hxfin base)
      rw [← hyb, holonomy, hT.walkMap_ofReal cycle hp.le, ← ENNReal.ofReal_pow hlam0,
        ← ENNReal.ofReal_mul (pow_nonneg hlam0 _)] at hup
      rw [← hxb, holonomy, hT.walkMap_ofReal cycle hq.le] at hdown
      have hup' := (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (pow_nonneg hlam0 _) (hconc.mapsTo hp.le))).1 hup
      have hdown' := (ENNReal.ofReal_le_ofReal_iff hq.le).1 hdown
      have hπq := le_of_le_apply_of_apply_le_of_lt_apply hconc ht hft hfπ.ge hq hdown'
      have hbound := le_mul_of_le_mul_apply hconc ht htπ hft hfπ.le hπq hk1 hsm hp.le hup'
      rw [← hyb, ← hxb, ← ENNReal.ofReal_mul (by linarith)]
      refine ENNReal.ofReal_le_ofReal (hbound.trans (mul_le_mul_of_nonneg_right ?_ hq.le))
      rw [holonomy] at hcoef
      linarith)
    (fun base cycle hsimple _ _ hup hdown => by
      obtain ⟨t, π, ht, htπ, hft, hfπ, -, hsm, -, hcoef, hk1⟩ := hdata base cycle hsimple
      have hconc := hT.isConcaveMonotoneSelfMap_walkMap cycle
      have hp := ENNReal.toReal_pos (hxpos base) (hxfin base)
      have hq := ENNReal.toReal_pos (hypos base) (hyfin base)
      have hxb := ENNReal.ofReal_toReal (hxfin base)
      have hyb := ENNReal.ofReal_toReal (hyfin base)
      rw [← hxb, holonomy, hT.walkMap_ofReal cycle hp.le] at hup
      rw [← hyb, holonomy, hT.walkMap_ofReal cycle hq.le, ← ENNReal.ofReal_pow hlam0,
        ← ENNReal.ofReal_mul (pow_nonneg hlam0 _)] at hdown
      have hup' := (ENNReal.ofReal_le_ofReal_iff (hconc.mapsTo hp.le)).1 hup
      have hdown' := (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (pow_nonneg hlam0 _) hq.le)).1 hdown
      have hpπ := le_of_le_apply_of_apply_le_of_lt_apply hconc ht hft hup'
        (ht.trans_lt htπ) hfπ.le
      have hbound := le_mul_of_apply_le_mul hconc ht htπ hft hfπ.ge hpπ hk1 hsm hq hdown'
      rw [← hxb, ← hyb, ← ENNReal.ofReal_mul (by linarith)]
      refine ENNReal.ofReal_le_ofReal (hbound.trans (mul_le_mul_of_nonneg_right ?_ hq.le))
      rw [holonomy] at hcoef
      linarith) vertex
  rw [ENNReal.ofReal_mul (pow_nonneg hlam0 _), ENNReal.ofReal_pow hlam0]
  exact ⟨hupper, hlower⟩

end IsConcaveOnFinite

end Transport

end Maths
