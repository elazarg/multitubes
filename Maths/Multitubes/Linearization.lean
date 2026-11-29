/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.ConcaveDynamics
public import Maths.Graph.WalkLabel
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Maths.Multitubes.MaxAffine.ContractiveGauge
import Maths.Multitubes.Additive.Potentials
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Exponential stability and linearization of the Bellman operator

A family `y ∈ [0, ∞]^ι` is **exponentially stable** for a self-map `f` when it is Lyapunov stable
and the iterates of the points of a neighbourhood of `y` approach `y` at a geometric rate: their
coordinates lie in the order intervals of radius `C * ρ ^ n` around those of `y`, with `C` finite
and `ρ < 1`.  The bound is not required to have the Lipschitz form `C * ρ ^ n * dist x y`, which
maps with infinite slope at `0`, such as `√x`, rule out.

Let `B = T.bellman lower` be the Bellman operator of a transport with fibers `[0, ∞]` on finitely
many vertices and edges, and `y` a finite fixed point.  Near `y`, deviations from `y` propagate
along the edges tight at `y`.  Suppose every tight edge `u → v` carries the order interval of
radius `s` around `y u` into the one of radius `κ * s` around `y v` for every `κ` above a slope
(a linear edge), or into the one of radius `C * s ^ α` (a Hölder edge), that the other edges stay
below their target values near `y`, and that every closed walk of such edges consists of linear
edges with slope product below `1`.  Then `y` is exponentially stable.  A contractive gauge of
the slopes gives weights in which the linear edges contract.  The Hölder edges lie on no such
closed walk, and levels rising along them lower the exponent of the geometric bound by a factor
`α` per level.

**Linearization.**  For a monotone transport real on finite values, suppose the real edge maps
of the tight edges are differentiable within `[0, ∞)` at the source values, with a right
derivative at a vanishing value, and the other real edge maps are continuous there.  Then `y` is
exponentially stable when every tight closed walk has multiplier, the product of the derivatives
along it, below `1`, and the Bellman operator contracts a weighted max deviation from `y`.  When
one tight closed walk has multiplier above `1`, `y` is not Lyapunov stable.  No concavity is used.

## Main definitions

* `Maths.IsExponentiallyStable`: exponential stability of a point of `[0, ∞]^ι` under a self-map.
* `Maths.Transport.IsRealOnFinite`: a transport with fibers `[0, ∞]` agreeing on finite values
  with a transport with real fibers that preserves `[0, ∞)`.

## Main results

* `Maths.isExponentiallyStable_of_forall_exists`: exponential stability from shrinking order
  intervals.
* `Maths.exists_abs_sub_le_of_hasDerivWithinAt`: a derivative bounds the local Lipschitz
  constant.
* `Maths.Transport.bellman_mem_Icc`: one Bellman step near a fixed point.
* `Maths.Transport.exists_rate_bellman_iterate_mem_Icc` and
  `Maths.Transport.isExponentiallyStable_bellman_of_mem_Icc`: **geometric decay from edgewise
  deviation bounds**, for linear and Hölder edges.
* `Maths.Transport.exists_gauge_bellman_iterate_mem_Icc`: weighted contraction when every edge
  is linear.
* `Maths.Transport.IsRealOnFinite.edgeMap_mem_Icc`,
  `Maths.Transport.IsRealOnFinite.eventually_edgeMap_mem_Icc`, and
  `Maths.Transport.IsRealOnFinite.eventually_edgeMap_mem_Icc_of_hasDerivWithinAt`: real
  deviation bounds and derivatives give order-interval bounds.
* `Maths.Transport.IsRealOnFinite.hasDerivWithinAt_walkMap`: the chain rule along a tight walk.
* `Maths.Transport.isExponentiallyStable_bellman_of_walkProd_lt_one` and
  `Maths.Transport.exists_gauge_bellman_iterate_mem_Icc_of_walkProd_lt_one`: **linearization**,
  stability when every tight closed walk has multiplier below `1`.
* `Maths.Transport.not_isLyapunovStable_bellman_of_one_lt_walkProd`: **instability** when a tight
  closed walk has multiplier above `1`.

## Implementation notes

Points of `[0, ∞]^ι` are compared coordinatewise through the order intervals
`Icc (y i - s) (y i + s)`, with truncated subtraction.  At a finite coordinate of `y` this is the
interval of radius `s` in `[0, ∞)`, so near a finite family it measures the max distance, and no
metric on `[0, ∞]` is needed; at an infinite coordinate it forces the coordinate to be infinite.
Neighbourhoods are those of the product topology, as for `Maths.IsLyapunovStable`.  The
multiplier of a tight closed walk through a vanishing value uses the right derivative at `0`,
since deviations there are nonnegative.

## Tags

exponential stability, linearization, linear stability, multiplier, contractive gauge, weighted
max norm, Hölder continuity, Bellman operator, max-coupled network
-/

@[expose] public section

noncomputable section

namespace Maths

open Set Filter Topology
open scoped ENNReal

/-! ### Exponential stability -/

section Stability

variable {ι : Type*}

/-- A family `y` of extended nonnegative reals is **exponentially stable** for a self-map `f` of
`[0, ∞]^ι` when it is Lyapunov stable and there are a neighbourhood of `y`, a finite constant `C`
and a rate `ρ < 1` such that, coordinatewise, the `n`-th iterate of every point of the
neighbourhood lies in the order interval of radius `C * ρ ^ n` around `y`. -/
def IsExponentiallyStable (f : (ι → ℝ≥0∞) → ι → ℝ≥0∞) (y : ι → ℝ≥0∞) : Prop :=
  IsLyapunovStable f y ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ ρ : ℝ≥0∞, ρ < 1 ∧
    ∀ᶠ x in 𝓝 y, ∀ (n : ℕ) (i : ι), f^[n] x i ∈ Icc (y i - C * ρ ^ n) (y i + C * ρ ^ n)

/-- An exponentially stable point is Lyapunov stable. -/
theorem IsExponentiallyStable.isLyapunovStable {f : (ι → ℝ≥0∞) → ι → ℝ≥0∞} {y : ι → ℝ≥0∞}
    (h : IsExponentiallyStable f y) : IsLyapunovStable f y :=
  h.1

/-- For a family `y` with finite coordinates, the order intervals of a positive radius around the
coordinates of `y` form a neighbourhood of `y`. -/
theorem setOf_forall_mem_Icc_mem_nhds [Finite ι] {y : ι → ℝ≥0∞} (hy : ∀ i, y i ≠ ⊤)
    {c : ℝ≥0∞} (hc : c ≠ 0) : {x : ι → ℝ≥0∞ | ∀ i, x i ∈ Icc (y i - c) (y i + c)} ∈ 𝓝 y :=
  eventually_all.2 fun i => (continuous_apply i).continuousAt.eventually
    (ENNReal.Icc_mem_nhds (hy i) hc)

/-- Every neighbourhood of a family `y` contains the order intervals of some positive radius
around the coordinates of `y`. -/
theorem exists_forall_mem_Icc_subset [Finite ι] {y : ι → ℝ≥0∞} (hy : ∀ i, y i ≠ ⊤)
    {U : Set (ι → ℝ≥0∞)} (hU : U ∈ 𝓝 y) :
    ∃ η : ℝ≥0∞, η ≠ 0 ∧ ∀ x : ι → ℝ≥0∞, (∀ i, x i ∈ Icc (y i - η) (y i + η)) → x ∈ U := by
  have hL : Tendsto (fun s : ℝ≥0∞ => fun i => y i - s) (𝓝 0) (𝓝 y) :=
    tendsto_pi_nhds.2 fun i => by
      simpa using (ENNReal.continuous_sub_left (hy i)).tendsto 0
  have hH : Tendsto (fun s : ℝ≥0∞ => fun i => y i + s) (𝓝 0) (𝓝 y) :=
    tendsto_pi_nhds.2 fun i => by
      simpa using (tendsto_const_nhds (x := y i)).add (tendsto_id (x := 𝓝 (0 : ℝ≥0∞)))
  have hIcc : ∀ᶠ s in 𝓝 0, Icc (fun i => y i - s) (fun i => y i + s) ⊆ U :=
    (hL.Icc hH).eventually (eventually_smallSets_subset.2 hU)
  obtain ⟨n, hn, -⟩ :=
    ((ENNReal.tendsto_inv_nat_nhds_zero.eventually hIcc).and (eventually_ge_atTop 1)).exists
  exact ⟨(n : ℝ≥0∞)⁻¹, ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n),
    fun x hx => hn ⟨fun i => (hx i).1, fun i => (hx i).2⟩⟩

/-- **Exponential stability from shrinking order intervals.**  Let `y` have finite coordinates,
and let `θ < 1` be such that for every `η > 0` some positive radius `c` has the property that the
`n`-th iterate of every point within `c` of `y` lies within `η * θ ^ n` of `y`, coordinatewise.
Then `y` is exponentially stable. -/
theorem isExponentiallyStable_of_forall_exists [Finite ι] {f : (ι → ℝ≥0∞) → ι → ℝ≥0∞}
    {y : ι → ℝ≥0∞} (hy : ∀ i, y i ≠ ⊤) {θ : ℝ≥0∞} (hθ : θ < 1)
    (h : ∀ η : ℝ≥0∞, η ≠ 0 → ∃ c : ℝ≥0∞, c ≠ 0 ∧ ∀ x : ι → ℝ≥0∞,
      (∀ i, x i ∈ Icc (y i - c) (y i + c)) →
        ∀ (n : ℕ) (i : ι), f^[n] x i ∈ Icc (y i - η * θ ^ n) (y i + η * θ ^ n)) :
    IsExponentiallyStable f y := by
  refine ⟨fun U hU => ?_, ?_⟩
  · obtain ⟨η, hη, hηU⟩ := exists_forall_mem_Icc_subset hy hU
    obtain ⟨c, hc, hcη⟩ := h η hη
    filter_upwards [setOf_forall_mem_Icc_mem_nhds hy hc] with x hx n
    refine hηU _ fun i => ?_
    have hle : η * θ ^ n ≤ η := mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hθ.le)
    exact ⟨(tsub_le_tsub_left hle _).trans (hcη x hx n i).1,
      (hcη x hx n i).2.trans (by gcongr)⟩
  · obtain ⟨c, hc, hcη⟩ := h 1 one_ne_zero
    exact ⟨1, ENNReal.one_ne_top, θ, hθ, by
      filter_upwards [setOf_forall_mem_Icc_mem_nhds hy hc] with x hx using hcη x hx⟩

end Stability

/-! ### Order intervals and local Lipschitz bounds -/

/-- The order interval of radius `a` around `b` in `[0, ∞]` grows with `a`. -/
theorem Icc_tsub_add_subset {b a a' : ℝ≥0∞} (h : a ≤ a') :
    Icc (b - a) (b + a) ⊆ Icc (b - a') (b + a') :=
  Icc_subset_Icc (tsub_le_tsub_left h b) (by gcongr)

/-- A derivative within a set bounds the local Lipschitz constant: for `k > |f'|`, the map moves by
at most `k * |z - p|` at the points `z` of the set near `p`. -/
theorem exists_abs_sub_le_of_hasDerivWithinAt {f : ℝ → ℝ} {f' p k : ℝ} {s : Set ℝ}
    (hd : HasDerivWithinAt f f' s p) (hk : |f'| < k) :
    ∃ δ > 0, ∀ z ∈ s, |z - p| < δ → |f z - f p| ≤ k * |z - p| := by
  have hev : ∀ᶠ z in 𝓝[s \ {p}] p, |slope f p z| < k :=
    (hasDerivWithinAt_iff_tendsto_slope.1 hd).eventually
      ((isOpen_lt continuous_abs continuous_const).mem_nhds hk)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  refine ⟨δ, hδ, fun z hz hzp => ?_⟩
  rcases eq_or_ne z p with rfl | hne
  · simp
  have h := hball (by rwa [Real.dist_eq]) ⟨hz, hne⟩
  have hpos : 0 < |z - p| := abs_pos.2 (sub_ne_zero.2 hne)
  rw [slope_def_field, abs_div, div_lt_iff₀ hpos] at h
  exact h.le


/-! ### One step of the Bellman operator near a fixed point -/

namespace Transport

universe uV uE

variable {V : Type uV} {E : Type uE} {G : EdgeGraph V E}
variable {T : Transport G fun _ : V => ℝ≥0∞}

/-- **One Bellman step in an order interval.**  Let `y` be a Bellman fixed point and `S` a set of
edges containing every edge tight at `y` whose target value is positive.  If every edge of `S` into
`v` carries `x` into the order interval of radius `ε` around `y v`, and every other edge into `v`
carries it below `y v`, then the Bellman operator carries `x` into that interval at `v`. -/
theorem bellman_mem_Icc [Finite E] {lower y x : V → ℝ≥0∞} (hy : T.bellman lower y = y)
    (S : E → Prop) {v : V} {ε : ℝ≥0∞}
    (hS : ∀ edge, S edge → G.target edge = v →
      T.edgeMap edge (x (G.source edge)) ∈ Icc (y v - ε) (y v + ε))
    (hout : ∀ edge, ¬S edge → G.target edge = v → T.edgeMap edge (x (G.source edge)) ≤ y v)
    (hin : ∀ edge, T.IsTightAt y edge → G.target edge = v → y v ≠ 0 → S edge) :
    T.bellman lower x v ∈ Icc (y v - ε) (y v + ε) := by
  have hlower : lower v ≤ y v := by
    have h : lower ≤ T.bellman lower y := le_sup_left
    rw [hy] at h
    exact h v
  have hBx : T.bellman lower x v = lower v ⊔ T.incomingSup x v := rfl
  refine ⟨?_, ?_⟩
  · rcases eq_or_ne (y v) 0 with hv | hv
    · rw [hv, zero_tsub]
      exact zero_le
    have hyv : y v = lower v ⊔ T.incomingSup y v := by
      conv_lhs => rw [← hy]
      rfl
    rcases max_choice (lower v) (T.incomingSup y v) with hmax | hmax
    · calc y v - ε ≤ y v := tsub_le_self
        _ = lower v := hyv.trans hmax
        _ ≤ T.bellman lower x v := by rw [hBx]; exact le_sup_left
    · have hne : Nonempty (IncomingAt (G := G) v) := by
        by_contra hempty
        rw [not_nonempty_iff] at hempty
        refine hv ?_
        rw [hyv, hmax]
        simp [incomingSup]
      obtain ⟨edge, hedge⟩ := exists_eq_ciSup_of_finite (f := fun edge : IncomingAt (G := G) v =>
        fiberCast (fun _ : V => ℝ≥0∞) edge.property (T.edgeMap edge.1 (y (G.source edge.1))))
      have htight : T.IsTightAt y edge.1 := by
        change T.edgeMap edge.1 (y (G.source edge.1)) = y (G.target edge.1)
        rw [edge.2]
        have : T.edgeMap edge.1 (y (G.source edge.1)) = T.incomingSup y v := hedge
        rw [this, ← hmax, ← hyv]
      have hmem := hS edge.1 (hin edge.1 htight edge.2 hv) edge.2
      refine hmem.1.trans ?_
      calc T.edgeMap edge.1 (x (G.source edge.1)) ≤ T.incomingSup x v :=
            le_iSup (fun edge : IncomingAt (G := G) v =>
              fiberCast (fun _ : V => ℝ≥0∞) edge.property
                (T.edgeMap edge.1 (x (G.source edge.1)))) edge
        _ ≤ T.bellman lower x v := by rw [hBx]; exact le_sup_right
  · rw [hBx]
    refine sup_le (hlower.trans le_self_add) (iSup_le fun edge => ?_)
    simp only [fiberCast_const]
    by_cases hedge : S edge.1
    · exact (hS edge.1 hedge edge.2).2
    · exact (hout edge.1 hedge edge.2).trans le_self_add

/-! ### Geometric decay from edgewise deviation bounds -/

/-- Iterated powers and real powers of an extended nonnegative real commute. -/
private theorem pow_rpow_comm (x : ℝ≥0∞) (n : ℕ) (z : ℝ) : (x ^ n) ^ z = (x ^ z) ^ n := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    mul_comm]

/-- **The decay estimate.**  Let `y` be a Bellman fixed point, `S` a set of edges containing every
edge tight at `y` with positive target value, and `L ⊆ S` the edges with linear deviation bounds,
the others in `S` having Hölder bounds of exponent `α`.  Given finite weights `W ≥ 1`, a rate
`γ ≤ 1` and levels rising weakly along `L` and strictly along `S \ L`, with the weighted gauge
inequalities, the deviation at `v` after `n` steps from the weighted order interval of radius
`W v * c ^ (α ^ level v)` is at most `W v * (c * γ ^ n) ^ (α ^ level v)`. -/
private theorem bellman_iterate_mem_Icc_of_gauge [Finite E] {lower y : V → ℝ≥0∞}
    (hy : T.bellman lower y = y) (S L : E → Prop) (κ : E → ℝ≥0∞) {C : ℝ≥0∞} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (W : V → ℝ≥0∞) (hW : ∀ v, 1 ≤ W v) {γ : ℝ≥0∞} (hγ : γ ≤ 1)
    (level : V → ℕ)
    (hlinGauge : ∀ e, S e → L e → κ e * W (G.source e) ≤ γ * W (G.target e))
    (hholGauge : ∀ e, S e → ¬L e → C * W (G.source e) ≤ γ * W (G.target e))
    (hlinLevel : ∀ e, S e → L e → level (G.source e) ≤ level (G.target e))
    (hholLevel : ∀ e, S e → ¬L e → level (G.source e) < level (G.target e)) {r : ℝ≥0∞}
    (hlin : ∀ e, S e → L e → ∀ s < r, ∀ a ∈ Icc (y (G.source e) - s) (y (G.source e) + s),
      T.edgeMap e a ∈ Icc (y (G.target e) - κ e * s) (y (G.target e) + κ e * s))
    (hhol : ∀ e, S e → ¬L e → ∀ s < r, ∀ a ∈ Icc (y (G.source e) - s) (y (G.source e) + s),
      T.edgeMap e a ∈ Icc (y (G.target e) - C * s ^ α) (y (G.target e) + C * s ^ α))
    (hout : ∀ e, ¬S e → ∀ s < r, ∀ a ∈ Icc (y (G.source e) - s) (y (G.source e) + s),
      T.edgeMap e a ≤ y (G.target e))
    (hin : ∀ e, T.IsTightAt y e → y (G.target e) ≠ 0 → S e)
    {c : ℝ≥0∞} (hc : c ≤ 1) (hcr : ∀ v, W v * c ^ (α ^ level v) < r) {x : V → ℝ≥0∞}
    (hx : ∀ v, x v ∈ Icc (y v - W v * c ^ (α ^ level v)) (y v + W v * c ^ (α ^ level v)))
    (n : ℕ) (v : V) :
    (T.bellman lower)^[n] x v ∈
      Icc (y v - W v * (c * γ ^ n) ^ (α ^ level v)) (y v + W v * (c * γ ^ n) ^ (α ^ level v)) := by
  have hβpos : ∀ v, 0 < α ^ level v := fun v => pow_pos hα0 _
  have hβle : ∀ v, α ^ level v ≤ 1 := fun v => pow_le_one₀ hα0.le hα1
  have hbase : ∀ n : ℕ, c * γ ^ n ≤ c := fun n =>
    mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hγ)
  have hbase1 : ∀ n : ℕ, c * γ ^ n ≤ 1 := fun n => (hbase n).trans hc
  -- The last factor of the bound absorbs one factor `γ`.
  have hstep : ∀ (n : ℕ) (v : V),
      γ * W v * (c * γ ^ n) ^ (α ^ level v) ≤ W v * (c * γ ^ (n + 1)) ^ (α ^ level v) := by
    intro n v
    have hγβ : γ ≤ γ ^ (α ^ level v) := by
      calc γ = γ ^ (1 : ℝ) := (ENNReal.rpow_one γ).symm
        _ ≤ γ ^ (α ^ level v) := ENNReal.rpow_le_rpow_of_exponent_ge hγ (hβle v)
    calc γ * W v * (c * γ ^ n) ^ (α ^ level v) =
          W v * (γ * (c * γ ^ n) ^ (α ^ level v)) := by ring
      _ ≤ W v * (γ ^ (α ^ level v) * (c * γ ^ n) ^ (α ^ level v)) := by gcongr
      _ = W v * (c * γ ^ (n + 1)) ^ (α ^ level v) := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ (hβpos v).le, pow_succ]
        ring_nf
  induction n generalizing v with
  | zero => simpa using hx v
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hbr : ∀ u, W u * (c * γ ^ n) ^ (α ^ level u) < r := fun u =>
        (mul_le_mul_right (ENNReal.rpow_le_rpow (hbase n) (hβpos u).le) _).trans_lt (hcr u)
      refine bellman_mem_Icc hy S (fun e he hev => ?_) (fun e he hev => ?_)
        (fun e ht hev hv => hin e ht (hev ▸ hv))
      · subst hev
        set B := c * γ ^ n
        by_cases hL : L e
        · refine Icc_tsub_add_subset ?_ (hlin e he hL _ (hbr _) _ (ih _))
          have hexp : B ^ (α ^ level (G.source e)) ≤ B ^ (α ^ level (G.target e)) :=
            ENNReal.rpow_le_rpow_of_exponent_ge (hbase1 n)
              (pow_le_pow_of_le_one hα0.le hα1 (hlinLevel e he hL))
          calc κ e * (W (G.source e) * B ^ (α ^ level (G.source e))) =
                κ e * W (G.source e) * B ^ (α ^ level (G.source e)) := by ring
            _ ≤ γ * W (G.target e) * B ^ (α ^ level (G.target e)) :=
              mul_le_mul' (hlinGauge e he hL) hexp
            _ ≤ _ := hstep n _
        · refine Icc_tsub_add_subset ?_ (hhol e he hL _ (hbr _) _ (ih _))
          have hexp : (B ^ (α ^ level (G.source e))) ^ α ≤ B ^ (α ^ level (G.target e)) := by
            rw [← ENNReal.rpow_mul]
            refine ENNReal.rpow_le_rpow_of_exponent_ge (hbase1 n) ?_
            rw [← pow_succ]
            exact pow_le_pow_of_le_one hα0.le hα1 (hholLevel e he hL)
          have hWα : W (G.source e) ^ α ≤ W (G.source e) := by
            calc W (G.source e) ^ α ≤ W (G.source e) ^ (1 : ℝ) :=
                  ENNReal.rpow_le_rpow_of_exponent_le (hW _) hα1
              _ = W (G.source e) := ENNReal.rpow_one _
          calc C * (W (G.source e) * B ^ (α ^ level (G.source e))) ^ α =
                C * (W (G.source e) ^ α * (B ^ (α ^ level (G.source e))) ^ α) := by
                rw [ENNReal.mul_rpow_of_nonneg _ _ hα0.le]
            _ ≤ C * W (G.source e) * B ^ (α ^ level (G.target e)) := by
              rw [mul_assoc]
              gcongr
            _ ≤ γ * W (G.target e) * B ^ (α ^ level (G.target e)) :=
              mul_le_mul' (hholGauge e he hL) le_rfl
            _ ≤ _ := hstep n _
      · subst hev
        exact hout e he _ (hbr _) _ (Icc_tsub_add_subset le_rfl (ih _))

/-- Small order intervals around a finite value lie in any neighbourhood of it. -/
private theorem eventually_Icc_subset {x : ℝ≥0∞} (hx : x ≠ ⊤) {U : Set ℝ≥0∞} (hU : U ∈ 𝓝 x) :
    ∀ᶠ s in 𝓝 (0 : ℝ≥0∞), Icc (x - s) (x + s) ⊆ U := by
  have hL : Tendsto (fun s : ℝ≥0∞ => x - s) (𝓝 0) (𝓝 x) := by
    simpa using (ENNReal.continuous_sub_left hx).tendsto 0
  have hH : Tendsto (fun s : ℝ≥0∞ => x + s) (𝓝 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (tendsto_id (x := 𝓝 (0 : ℝ≥0∞)))
  exact (hL.Icc hH).eventually (eventually_smallSets_subset.2 hU)

/-- **Gauge data.**  On a finite graph, let `slope` be nonnegative on the edges of `S` in `L`, and
let every nonempty closed walk with edges in `S` have all its edges in `L` and slope product below
`1`.  For every finite `C` there are finite weights `W ≥ 1`, a rate `γ < 1` and constants `κ e`
above the slopes with `κ e * W u ≤ γ * W v` on the edges `u → v` of `S` in `L`, and
`C * W u ≤ γ * W v` on the other edges of `S`. -/
private theorem exists_gauge [Finite V] [Finite E] (S L : E → Prop) (slope : E → ℝ)
    (hslope : ∀ e, S e → L e → 0 ≤ slope e)
    (hcycle : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ e ∈ cycle.edges, S e) → (∀ e ∈ cycle.edges, L e) ∧ walkProd slope cycle < 1)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    ∃ W : V → ℝ≥0∞, (∀ v, 1 ≤ W v) ∧ (∀ v, W v ≠ ⊤) ∧ ∃ γ : ℝ≥0∞, γ < 1 ∧ ∃ κ : E → ℝ≥0∞,
      (∀ e, S e → L e → ENNReal.ofReal (slope e) < κ e ∧
        κ e * W (G.source e) ≤ γ * W (G.target e)) ∧
      ∀ e, S e → ¬L e → C * W (G.source e) ≤ γ * W (G.target e) := by
  classical
  have := Fintype.ofFinite V
  set σ : E → ℝ := fun e => if S e then (if L e then slope e else C.toReal) else 0 with hσ
  have hσ0 : ∀ e, 0 ≤ σ e := by
    intro e
    simp only [hσ]
    split_ifs with h1 h2
    · exact hslope e h1 h2
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  have hcyc : ∀ (vertex : V) (cycle : G.Walk vertex vertex), 0 < cycle.length →
      walkProd σ cycle < 1 := by
    intro vertex cycle hpos
    by_cases hall : ∀ e ∈ cycle.edges, S e
    · obtain ⟨hL, hlt⟩ := hcycle vertex cycle hpos hall
      have heq : walkProd σ cycle = walkProd slope cycle := by
        simp only [walkProd]
        congr 1
        exact List.map_congr_left fun e he => by simp [hσ, hall e he, hL e he]
      rwa [heq]
    · push Not at hall
      obtain ⟨e, he, hSe⟩ := hall
      have hzero : walkProd σ cycle = 0 :=
        List.prod_eq_zero (List.mem_map.2 ⟨e, he, by simp [hσ, hSe]⟩)
      rw [hzero]
      exact zero_lt_one
  obtain ⟨γ₀, w, hγ₀, hγ₀1, hwpos, hw⟩ :=
    (MaxAffineTransport.exists_contractiveGauge_iff_cycleProduct_lt_one (G := G) σ hσ0).2 hcyc
  have hsum : 0 ≤ ∑ v, (w v)⁻¹ := Finset.sum_nonneg fun v _ => (inv_pos.2 (hwpos v)).le
  set m : ℝ := 1 + ∑ v, (w v)⁻¹ with hm
  have hmpos : 0 < m := by linarith
  set w' : V → ℝ := fun v => m * w v with hw'def
  have hw'pos : ∀ v, 0 < w' v := fun v => mul_pos hmpos (hwpos v)
  have hw'1 : ∀ v, 1 ≤ w' v := by
    intro v
    have hle : (w v)⁻¹ ≤ ∑ u, (w u)⁻¹ :=
      Finset.single_le_sum (f := fun u => (w u)⁻¹) (fun u _ => (inv_pos.2 (hwpos u)).le)
        (Finset.mem_univ v)
    calc (1 : ℝ) = (w v)⁻¹ * w v := (inv_mul_cancel₀ (hwpos v).ne').symm
      _ ≤ m * w v := mul_le_mul_of_nonneg_right (by linarith) (hwpos v).le
  have hw' : ∀ e, σ e * w' (G.source e) ≤ γ₀ * w' (G.target e) := fun e => by
    have h := mul_le_mul_of_nonneg_left (hw e) hmpos.le
    simp only [hw'def]
    linarith
  set γ : ℝ := (1 + γ₀) / 2 with hγ
  have hγ₀γ : γ₀ < γ := by rw [hγ]; linarith
  have hγ1 : γ < 1 := by rw [hγ]; linarith
  have hγpos : 0 < γ := hγ₀.trans hγ₀γ
  refine ⟨fun v => ENNReal.ofReal (w' v), fun v => ?_, fun v => ENNReal.ofReal_ne_top,
    ENNReal.ofReal γ, ENNReal.ofReal_lt_one.2 hγ1,
    fun e => ENNReal.ofReal (γ * w' (G.target e) / w' (G.source e)), fun e hS hL => ⟨?_, ?_⟩,
    fun e hS hL => ?_⟩
  · rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (hw'1 v)
  · have h := hw' e
    rw [show σ e = slope e by simp [hσ, hS, hL]] at h
    have hpos : 0 < γ * w' (G.target e) / w' (G.source e) :=
      div_pos (mul_pos hγpos (hw'pos _)) (hw'pos _)
    refine (ENNReal.ofReal_lt_ofReal_iff hpos).2 ?_
    rw [lt_div_iff₀ (hw'pos _)]
    exact h.trans_lt (mul_lt_mul_of_pos_right hγ₀γ (hw'pos _))
  · rw [← ENNReal.ofReal_mul (div_pos (mul_pos hγpos (hw'pos _)) (hw'pos _)).le,
      div_mul_cancel₀ _ (hw'pos _).ne', ENNReal.ofReal_mul hγpos.le]
  · have h := hw' e
    rw [show σ e = C.toReal by simp [hσ, hS, hL]] at h
    rw [← ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul hγpos.le]
    exact ENNReal.ofReal_le_ofReal
      (h.trans (mul_le_mul_of_nonneg_right hγ₀γ.le (hw'pos _).le))

/-- **Levels.**  On a finite graph, if every nonempty closed walk with edges in `S` has all its
edges in `L`, there are levels in `ℕ` rising weakly along the edges of `S` in `L` and strictly
along the other edges of `S`. -/
private theorem exists_level [Finite E] (S L : E → Prop)
    (hcycle : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ e ∈ cycle.edges, S e) → ∀ e ∈ cycle.edges, L e) :
    ∃ level : V → ℕ, (∀ e, S e → L e → level (G.source e) ≤ level (G.target e)) ∧
      ∀ e, S e → ¬L e → level (G.source e) < level (G.target e) := by
  classical
  set ω : {e // e ∈ {e | S e}} → ℕ := fun e => if L e.1 then 0 else 1 with hω
  have hcyc : ∀ (vertex : V) (cycle : (G.restrictEdges {e | S e}).Walk vertex vertex),
      walkSum ω cycle ≤ 0 := by
    intro vertex cycle
    rcases Nat.eq_zero_or_pos cycle.length with h | h
    · rw [EdgeGraph.Walk.eq_nil_of_length_eq_zero h]
      simp
    · have hlen : 0 < cycle.ofRestrictEdges.length := by
        rwa [EdgeGraph.Walk.length_ofRestrictEdges]
      have hS : ∀ e ∈ cycle.ofRestrictEdges.edges, S e := by
        intro e he
        rw [EdgeGraph.Walk.edges_ofRestrictEdges, List.mem_map] at he
        obtain ⟨e', -, rfl⟩ := he
        exact e'.2
      have hL := hcycle vertex cycle.ofRestrictEdges hlen hS
      have hzero : ∀ e ∈ cycle.edges, ω e = 0 := by
        intro e he
        have hLe : L e.1 := hL e.1 (by
          rw [EdgeGraph.Walk.edges_ofRestrictEdges]
          exact List.mem_map_of_mem he)
        simp [hω, hLe]
      simp only [walkSum]
      refine (List.sum_eq_zero fun n hn => ?_).le
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hn
      exact hzero e he
  obtain ⟨φ, hφ⟩ := (AdditiveTransport.exists_isPotential_iff_forall_closedWalk_nonpos
    (G := G.restrictEdges {e | S e}) ω).2 hcyc
  refine ⟨φ, fun e hS hL => ?_, fun e hS hL => ?_⟩
  · have h := AdditiveTransport.isPotential_iff.1 hφ ⟨e, hS⟩
    simpa [hω, hL] using h
  · have h := AdditiveTransport.isPotential_iff.1 hφ ⟨e, hS⟩
    simp only [hω, hL, ite_false] at h
    omega

/-- Hölder bounds at finitely many edges hold with one constant and one exponent at most `1`. -/
private theorem exists_uniform_holder [Finite E] {y : V → ℝ≥0∞} (H : E → Prop)
    (hhol : ∀ e, H e → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ α : ℝ, 0 < α ∧ ∀ᶠ s in 𝓝 0,
      ∀ a ∈ Icc (y (G.source e) - s) (y (G.source e) + s),
        T.edgeMap e a ∈ Icc (y (G.target e) - C * s ^ α) (y (G.target e) + C * s ^ α)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ e, H e → ∀ᶠ s in 𝓝 0,
      ∀ a ∈ Icc (y (G.source e) - s) (y (G.source e) + s),
        T.edgeMap e a ∈ Icc (y (G.target e) - C * s ^ α) (y (G.target e) + C * s ^ α) := by
  classical
  have := Fintype.ofFinite E
  choose! Cf hCf αf hαf hev using hhol
  set F := Finset.univ.filter H with hF
  have hmem : ∀ {e}, e ∈ F → H e := fun he => (Finset.mem_filter.1 he).2
  have hmin0 : ∀ e ∈ F, 0 < min (αf e) 1 := fun e he => lt_min (hαf e (hmem he)) one_pos
  refine ⟨∑ e ∈ F, Cf e, ENNReal.sum_ne_top.2 fun e he => hCf e (hmem he),
    ∏ e ∈ F, min (αf e) 1, Finset.prod_pos hmin0,
    Finset.prod_le_one₀ (fun e he => (hmin0 e he).le) fun _ _ => min_le_right _ _,
    fun e he => ?_⟩
  have heF : e ∈ F := Finset.mem_filter.2 ⟨Finset.mem_univ e, he⟩
  have hCle : Cf e ≤ ∑ e ∈ F, Cf e := Finset.single_le_sum (fun _ _ => zero_le) heF
  have hαle : ∏ e ∈ F, min (αf e) 1 ≤ αf e := by
    rw [← Finset.mul_prod_erase F _ heF]
    calc min (αf e) 1 * ∏ e' ∈ F.erase e, min (αf e') 1 ≤ min (αf e) 1 * 1 :=
          mul_le_mul_of_nonneg_left
            (Finset.prod_le_one₀ (fun e' he' => (hmin0 e' (Finset.mem_of_mem_erase he')).le)
              fun _ _ => min_le_right _ _) (hmin0 e heF).le
      _ ≤ αf e := by rw [mul_one]; exact min_le_left _ _
  filter_upwards [hev e he, eventually_le_nhds (zero_lt_one' ℝ≥0∞)] with s hs hs1 a ha
  exact Icc_tsub_add_subset
    (mul_le_mul' hCle (ENNReal.rpow_le_rpow_of_exponent_ge hs1 hαle)) (hs a ha)

/-- **Geometric decay from edgewise deviation bounds.**  Let `y` be a finite Bellman fixed point
on finitely many vertices and edges, and let `S` be a set of edges containing every edge tight at
`y` with positive target value.  Suppose that

* every edge `u → v` of `S` in `L` carries the order interval of radius `s` around `y u` into the
  one of radius `κ * s` around `y v`, for every `κ` above `slope e ≥ 0` and all small `s`;
* every other edge of `S` does so with radius `C * s ^ α`, for some finite `C` and `α > 0`;
* every edge outside `S` carries a neighbourhood of `y u` below `y v`;
* every nonempty closed walk with edges in `S` has all its edges in `L` and slope product
  below `1`.

Then there is a rate `θ < 1` such that for every `η > 0` some positive radius `c` has the
property that the `n`-th iterate of the Bellman operator at every family within `c` of `y` is
within `η * θ ^ n` of `y`, coordinatewise.  The Hölder edges lie on no such closed walk; levels
rising along them lower the exponent of the geometric bound by a factor `α` per level. -/
theorem exists_rate_bellman_iterate_mem_Icc [Finite V] [Finite E] {lower y : V → ℝ≥0∞}
    (hy : T.bellman lower y = y) (hyfin : ∀ v, y v ≠ ⊤) (S L : E → Prop) (slope : E → ℝ)
    (hslope : ∀ e, S e → L e → 0 ≤ slope e)
    (hcycle : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ e ∈ cycle.edges, S e) → (∀ e ∈ cycle.edges, L e) ∧ walkProd slope cycle < 1)
    (hlin : ∀ e, S e → L e → ∀ κ : ℝ≥0∞, ENNReal.ofReal (slope e) < κ → ∀ᶠ s in 𝓝 0,
      ∀ a ∈ Icc (y (G.source e) - s) (y (G.source e) + s),
        T.edgeMap e a ∈ Icc (y (G.target e) - κ * s) (y (G.target e) + κ * s))
    (hhol : ∀ e, S e → ¬L e → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ α : ℝ, 0 < α ∧ ∀ᶠ s in 𝓝 0,
      ∀ a ∈ Icc (y (G.source e) - s) (y (G.source e) + s),
        T.edgeMap e a ∈ Icc (y (G.target e) - C * s ^ α) (y (G.target e) + C * s ^ α))
    (hout : ∀ e, ¬S e → ∀ᶠ a in 𝓝 (y (G.source e)), T.edgeMap e a ≤ y (G.target e))
    (hin : ∀ e, T.IsTightAt y e → y (G.target e) ≠ 0 → S e) :
    ∃ θ : ℝ≥0∞, θ < 1 ∧ ∀ η : ℝ≥0∞, η ≠ 0 → ∃ c : ℝ≥0∞, c ≠ 0 ∧ ∀ x : V → ℝ≥0∞,
      (∀ v, x v ∈ Icc (y v - c) (y v + c)) →
        ∀ (n : ℕ) (v : V),
          (T.bellman lower)^[n] x v ∈ Icc (y v - η * θ ^ n) (y v + η * θ ^ n) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨C, hC, α, hα0, hα1, hholU⟩ :=
    exists_uniform_holder (fun e => S e ∧ ¬L e) fun e he => hhol e he.1 he.2
  obtain ⟨W, hW1, hWtop, γ, hγ1, κ, hκ, hholG⟩ := exists_gauge S L slope hslope hcycle hC
  obtain ⟨level, hlinL, hholL⟩ :=
    exists_level S L fun base cycle hpos hS => (hcycle base cycle hpos hS).1
  -- A radius below which every edgewise bound holds.
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ≥0∞), ∀ e,
      (S e → L e → ∀ a ∈ Icc (y (G.source e) - s) (y (G.source e) + s),
        T.edgeMap e a ∈ Icc (y (G.target e) - κ e * s) (y (G.target e) + κ e * s)) ∧
      (S e → ¬L e → ∀ a ∈ Icc (y (G.source e) - s) (y (G.source e) + s),
        T.edgeMap e a ∈ Icc (y (G.target e) - C * s ^ α) (y (G.target e) + C * s ^ α)) ∧
      (¬S e → ∀ a ∈ Icc (y (G.source e) - s) (y (G.source e) + s),
        T.edgeMap e a ≤ y (G.target e)) := by
    refine eventually_all.2 fun e => ?_
    by_cases hS : S e
    · by_cases hL : L e
      · filter_upwards [hlin e hS hL (κ e) (hκ e hS hL).1] with s hs
        exact ⟨fun _ _ => hs, fun _ h => absurd hL h, fun h => absurd hS h⟩
      · filter_upwards [hholU e ⟨hS, hL⟩] with s hs
        exact ⟨fun _ h => absurd h hL, fun _ _ => hs, fun h => absurd hS h⟩
    · filter_upwards [eventually_Icc_subset (hyfin _) (hout e hS)] with s hs
      exact ⟨fun h => absurd h hS, fun h => absurd h hS, fun _ a ha => hs ha⟩
  obtain ⟨r, hr, hrsub⟩ := (nhds_bot_basis (α := ℝ≥0∞)).mem_iff.1 hev
  refine ⟨γ ^ (α ^ ∑ v, level v), ENNReal.rpow_lt_one hγ1 (pow_pos hα0 _), fun η hη => ?_⟩
  have hlim : ∀ v, Tendsto (fun c : ℝ≥0∞ => W v * c ^ (α ^ level v)) (𝓝 0) (𝓝 0) := by
    intro v
    have h1 : Tendsto (fun c : ℝ≥0∞ => c ^ (α ^ level v)) (𝓝 0) (𝓝 0) := by
      have h := (ENNReal.continuous_rpow_const (y := α ^ level v)).tendsto 0
      rwa [ENNReal.zero_rpow_of_pos (pow_pos hα0 _)] at h
    simpa using ENNReal.Tendsto.const_mul h1 (Or.inr (hWtop v))
  have hc : ∀ᶠ c in 𝓝 (0 : ℝ≥0∞), c ≤ 1 ∧ ∀ v, W v * c ^ (α ^ level v) < min r η :=
    (eventually_le_nhds zero_lt_one).and (eventually_all.2 fun v =>
      (hlim v).eventually (gt_mem_nhds (lt_min hr (pos_iff_ne_zero.2 hη))))
  obtain ⟨k, ⟨hk1, hkr⟩, -⟩ :=
    ((ENNReal.tendsto_inv_nat_nhds_zero.eventually hc).and (eventually_ge_atTop 1)).exists
  refine ⟨(k : ℝ≥0∞)⁻¹, ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top k), fun x hx n v => ?_⟩
  set c : ℝ≥0∞ := (k : ℝ≥0∞)⁻¹
  have hxW : ∀ v, x v ∈ Icc (y v - W v * c ^ (α ^ level v)) (y v + W v * c ^ (α ^ level v)) :=
    fun v => Icc_tsub_add_subset (by
      calc c = c ^ (1 : ℝ) := (ENNReal.rpow_one c).symm
        _ ≤ c ^ (α ^ level v) :=
          ENNReal.rpow_le_rpow_of_exponent_ge hk1 (pow_le_one₀ hα0.le hα1)
        _ = 1 * c ^ (α ^ level v) := (one_mul _).symm
        _ ≤ W v * c ^ (α ^ level v) := mul_le_mul' (hW1 v) le_rfl) (hx v)
  have hcore := bellman_iterate_mem_Icc_of_gauge hy S L κ hα0 hα1 W hW1 hγ1.le level
    (fun e hS hL => (hκ e hS hL).2) hholG hlinL hholL
    (fun e hS hL s hs => (hrsub hs e).1 hS hL) (fun e hS hL s hs => (hrsub hs e).2.1 hS hL)
    (fun e hS s hs => (hrsub hs e).2.2 hS) hin hk1
    (fun v => (hkr v).trans_le (min_le_left _ _)) hxW n v
  refine Icc_tsub_add_subset ?_ hcore
  have hexp : γ ^ (α ^ level v) ≤ γ ^ (α ^ ∑ v, level v) :=
    ENNReal.rpow_le_rpow_of_exponent_ge hγ1.le (pow_le_pow_of_le_one hα0.le hα1
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)))
  calc W v * (c * γ ^ n) ^ (α ^ level v) = W v * c ^ (α ^ level v) * (γ ^ (α ^ level v)) ^ n := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (pow_pos hα0 _).le, pow_rpow_comm, mul_assoc]
    _ ≤ η * (γ ^ (α ^ ∑ v, level v)) ^ n :=
        mul_le_mul' ((hkr v).trans_le (min_le_right _ _)).le (pow_le_pow_left₀ zero_le hexp n)

/-- **Exponential stability from edgewise deviation bounds.**  Under the hypotheses of
`Maths.Transport.exists_rate_bellman_iterate_mem_Icc`, the finite Bellman fixed point `y` is
exponentially stable. -/
theorem isExponentiallyStable_bellman_of_mem_Icc [Finite V] [Finite E] {lower y : V → ℝ≥0∞}
    (hy : T.bellman lower y = y) (hyfin : ∀ v, y v ≠ ⊤) (S L : E → Prop) (slope : E → ℝ)
    (hslope : ∀ e, S e → L e → 0 ≤ slope e)
    (hcycle : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ e ∈ cycle.edges, S e) → (∀ e ∈ cycle.edges, L e) ∧ walkProd slope cycle < 1)
    (hlin : ∀ e, S e → L e → ∀ κ : ℝ≥0∞, ENNReal.ofReal (slope e) < κ → ∀ᶠ s in 𝓝 0,
      ∀ a ∈ Icc (y (G.source e) - s) (y (G.source e) + s),
        T.edgeMap e a ∈ Icc (y (G.target e) - κ * s) (y (G.target e) + κ * s))
    (hhol : ∀ e, S e → ¬L e → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ α : ℝ, 0 < α ∧ ∀ᶠ s in 𝓝 0,
      ∀ a ∈ Icc (y (G.source e) - s) (y (G.source e) + s),
        T.edgeMap e a ∈ Icc (y (G.target e) - C * s ^ α) (y (G.target e) + C * s ^ α))
    (hout : ∀ e, ¬S e → ∀ᶠ a in 𝓝 (y (G.source e)), T.edgeMap e a ≤ y (G.target e))
    (hin : ∀ e, T.IsTightAt y e → y (G.target e) ≠ 0 → S e) :
    IsExponentiallyStable (T.bellman lower) y :=
  let ⟨_, hθ, h⟩ :=
    exists_rate_bellman_iterate_mem_Icc hy hyfin S L slope hslope hcycle hlin hhol hout hin
  isExponentiallyStable_of_forall_exists hyfin hθ h

/-- **Weighted contraction without Hölder edges.**  Under the hypotheses of
`Maths.Transport.exists_rate_bellman_iterate_mem_Icc` with every edge of `S` linear, there are
finite positive weights `W`, a rate `ρ < 1` and a radius `r > 0` such that the Bellman operator
contracts the weighted max deviation from `y` by `ρ`: from deviation at most `c * W v` at every
vertex `v`, with `c ≤ r`, the `n`-th iterate has deviation at most `c * ρ ^ n * W v`. -/
theorem exists_gauge_bellman_iterate_mem_Icc [Finite V] [Finite E] {lower y : V → ℝ≥0∞}
    (hy : T.bellman lower y = y) (hyfin : ∀ v, y v ≠ ⊤) (S : E → Prop) (slope : E → ℝ)
    (hslope : ∀ e, S e → 0 ≤ slope e)
    (hcycle : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ e ∈ cycle.edges, S e) → walkProd slope cycle < 1)
    (hlin : ∀ e, S e → ∀ κ : ℝ≥0∞, ENNReal.ofReal (slope e) < κ → ∀ᶠ s in 𝓝 0,
      ∀ a ∈ Icc (y (G.source e) - s) (y (G.source e) + s),
        T.edgeMap e a ∈ Icc (y (G.target e) - κ * s) (y (G.target e) + κ * s))
    (hout : ∀ e, ¬S e → ∀ᶠ a in 𝓝 (y (G.source e)), T.edgeMap e a ≤ y (G.target e))
    (hin : ∀ e, T.IsTightAt y e → y (G.target e) ≠ 0 → S e) :
    ∃ (W : V → ℝ≥0∞) (ρ r : ℝ≥0∞), (∀ v, W v ≠ 0 ∧ W v ≠ ⊤) ∧ ρ < 1 ∧ r ≠ 0 ∧
      ∀ c ≤ r, ∀ x : V → ℝ≥0∞, (∀ v, x v ∈ Icc (y v - c * W v) (y v + c * W v)) →
        ∀ (n : ℕ) (v : V), (T.bellman lower)^[n] x v ∈
          Icc (y v - c * ρ ^ n * W v) (y v + c * ρ ^ n * W v) := by
  classical
  obtain ⟨W, hW1, hWtop, γ, hγ1, κ, hκ, -⟩ := exists_gauge (C := 0) S S slope
    (fun e hS _ => hslope e hS) (fun base cycle hpos hS =>
      ⟨hS, hcycle base cycle hpos hS⟩) ENNReal.zero_ne_top
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ≥0∞), ∀ e,
      (S e → ∀ a ∈ Icc (y (G.source e) - s) (y (G.source e) + s),
        T.edgeMap e a ∈ Icc (y (G.target e) - κ e * s) (y (G.target e) + κ e * s)) ∧
      (¬S e → ∀ a ∈ Icc (y (G.source e) - s) (y (G.source e) + s),
        T.edgeMap e a ≤ y (G.target e)) := by
    refine eventually_all.2 fun e => ?_
    by_cases hS : S e
    · filter_upwards [hlin e hS (κ e) (hκ e hS hS).1] with s hs
      exact ⟨fun _ => hs, fun h => absurd hS h⟩
    · filter_upwards [eventually_Icc_subset (hyfin _) (hout e hS)] with s hs
      exact ⟨fun h => absurd h hS, fun _ a ha => hs ha⟩
  obtain ⟨r₀, hr₀, hrsub⟩ := (nhds_bot_basis (α := ℝ≥0∞)).mem_iff.1 hev
  have hc : ∀ᶠ c in 𝓝 (0 : ℝ≥0∞), c ≤ 1 ∧ ∀ v, W v * c < r₀ :=
    (eventually_le_nhds zero_lt_one).and (eventually_all.2 fun v => by
      have h := ENNReal.Tendsto.const_mul (tendsto_id (x := 𝓝 (0 : ℝ≥0∞)))
        (Or.inr (hWtop v))
      rw [mul_zero] at h
      exact h.eventually (gt_mem_nhds hr₀))
  obtain ⟨k, ⟨hk1, hkr⟩, -⟩ :=
    ((ENNReal.tendsto_inv_nat_nhds_zero.eventually hc).and (eventually_ge_atTop 1)).exists
  refine ⟨W, γ, (k : ℝ≥0∞)⁻¹, fun v => ⟨(zero_lt_one.trans_le (hW1 v)).ne', hWtop v⟩, hγ1,
    ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top k), fun c hc x hx n v => ?_⟩
  have hcore := bellman_iterate_mem_Icc_of_gauge (C := 0) hy S S κ one_pos le_rfl W hW1 hγ1.le
    (fun _ => 0) (fun e hS _ => (hκ e hS hS).2) (fun e _ h => absurd ‹S e› h)
    (fun _ _ _ => le_rfl) (fun e hS h => absurd hS h)
    (fun e hS _ s hs => (hrsub hs e).1 hS) (fun e hS h => absurd hS h)
    (fun e hS s hs => (hrsub hs e).2 hS) hin (hc.trans hk1)
    (fun v => by
      rw [pow_zero, ENNReal.rpow_one]
      exact (mul_le_mul_right hc _).trans_lt (hkr v))
    (fun v => by
      rw [pow_zero, ENNReal.rpow_one, mul_comm]
      exact hx v) n v
  rw [pow_zero, ENNReal.rpow_one] at hcore
  rwa [mul_comm (c * γ ^ n)]

/-! ### Transports real on finite values -/

variable {R : Transport G fun _ : V => ℝ}

/-- A transport with fibers `[0, ∞]` is **real on finite values**, relative to a transport `R` with
real fibers, when every edge map of `R` sends `[0, ∞)` to itself and every edge map of `T` agrees
with it on finite values. -/
structure IsRealOnFinite (T : Transport G fun _ : V => ℝ≥0∞)
    (R : Transport G fun _ : V => ℝ) : Prop where
  /-- Every real edge map sends `[0, ∞)` to itself. -/
  mapsTo : ∀ edge, MapsTo (R.edgeMap edge) (Ici 0) (Ici 0)
  /-- On finite values the edge maps agree with the real edge maps. -/
  edgeMap_ofReal : ∀ edge {x : ℝ}, 0 ≤ x →
    T.edgeMap edge (ENNReal.ofReal x) = ENNReal.ofReal (R.edgeMap edge x)

/-- A transport concave on finite values is real on finite values. -/
theorem IsConcaveOnFinite.isRealOnFinite (hT : IsConcaveOnFinite T R) : IsRealOnFinite T R :=
  ⟨fun edge => (hT.isConcaveMonotoneSelfMap edge).mapsTo, hT.edgeMap_ofReal⟩

namespace IsRealOnFinite

/-- Real walk maps send `[0, ∞)` to itself. -/
theorem mapsTo_walkMap (hT : IsRealOnFinite T R) {start finish : V}
    (walk : G.Walk start finish) : MapsTo (R.walkMap walk) (Ici 0) (Ici 0) := by
  induction walk with
  | nil => exact mapsTo_id _
  | concat edge walk ih => exact (hT.mapsTo edge).comp ih

/-- On finite values the walk maps agree with the real walk maps. -/
theorem walkMap_ofReal (hT : IsRealOnFinite T R) {start finish : V}
    (walk : G.Walk start finish) {x : ℝ} (hx : 0 ≤ x) :
    T.walkMap walk (ENNReal.ofReal x) = ENNReal.ofReal (R.walkMap walk x) := by
  induction walk with
  | nil => rfl
  | concat edge walk ih =>
      rw [walkMap_concat, walkMap_concat, ih, hT.edgeMap_ofReal edge (hT.mapsTo_walkMap walk hx)]

/-- With monotone edge maps, the real edge maps are monotone on `[0, ∞)`. -/
theorem monotoneOn (hmono : T.IsMonotone) (hT : IsRealOnFinite T R) (edge : E) :
    MonotoneOn (R.edgeMap edge) (Ici 0) := fun a ha b hb hab => by
  have h := hmono edge (ENNReal.ofReal_le_ofReal hab)
  rw [hT.edgeMap_ofReal edge ha, hT.edgeMap_ofReal edge hb] at h
  exact (ENNReal.ofReal_le_ofReal_iff (hT.mapsTo edge hb)).1 h

/-- **Real deviation bounds give order-interval bounds.**  If the real edge map moves by at most
`b` on the points of `[0, ∞)` within `s` of a finite value `p`, then the edge map carries the
order interval of radius `s` around `p` into the one of radius `b` around its value at `p`. -/
theorem edgeMap_mem_Icc (hT : IsRealOnFinite T R) (edge : E) {p s : ℝ≥0∞} (hp : p ≠ ⊤)
    (hs : s ≠ ⊤) {b : ℝ} (hb : ∀ z, 0 ≤ z → |z - p.toReal| ≤ s.toReal →
      |R.edgeMap edge z - R.edgeMap edge p.toReal| ≤ b) {a : ℝ≥0∞} (ha : a ∈ Icc (p - s) (p + s)) :
    T.edgeMap edge a ∈
      Icc (T.edgeMap edge p - ENNReal.ofReal b) (T.edgeMap edge p + ENNReal.ofReal b) := by
  have hps : p + s ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hp, hs⟩
  have hatop : a ≠ ⊤ := ne_top_of_le_ne_top hps ha.2
  have hz : |a.toReal - p.toReal| ≤ s.toReal := by
    rw [abs_sub_le_iff]
    constructor
    · have h := ENNReal.toReal_mono hps ha.2
      rw [ENNReal.toReal_add hp hs] at h
      linarith
    · have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hatop, hs⟩) (tsub_le_iff_right.1 ha.1)
      rw [ENNReal.toReal_add hatop hs] at h
      linarith
  have hbz := hb a.toReal ENNReal.toReal_nonneg hz
  have hb0 : 0 ≤ b := (abs_nonneg _).trans hbz
  have hfp : 0 ≤ R.edgeMap edge p.toReal := hT.mapsTo edge (mem_Ici.2 ENNReal.toReal_nonneg)
  rw [abs_sub_le_iff] at hbz
  rw [← ENNReal.ofReal_toReal hatop, ← ENNReal.ofReal_toReal hp,
    hT.edgeMap_ofReal edge ENNReal.toReal_nonneg, hT.edgeMap_ofReal edge ENNReal.toReal_nonneg]
  constructor
  · rw [← ENNReal.ofReal_sub _ hb0]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [← ENNReal.ofReal_add hfp hb0]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Local Lipschitz bounds give linear order-interval bounds.**  Let the edge `u → v` be tight at
`y`, with `y u` finite, and let the real edge map move by at most `k * |z - y u|` at the points `z`
of `[0, ∞)` near `y u`.  Then for all small `s` the edge map carries the order interval of
radius `s` around `y u` into the one of radius `k * s` around `y v`. -/
theorem eventually_edgeMap_mem_Icc (hT : IsRealOnFinite T R) {y : V → ℝ≥0∞} {edge : E}
    (htight : T.IsTightAt y edge) (hfin : y (G.source edge) ≠ ⊤) {k δ : ℝ} (hk : 0 ≤ k)
    (hδ : 0 < δ) (hbound : ∀ z, 0 ≤ z → |z - (y (G.source edge)).toReal| < δ →
      |R.edgeMap edge z - R.edgeMap edge (y (G.source edge)).toReal| ≤
        k * |z - (y (G.source edge)).toReal|) :
    ∀ᶠ s in 𝓝 0, ∀ a ∈ Icc (y (G.source edge) - s) (y (G.source edge) + s),
      T.edgeMap edge a ∈ Icc (y (G.target edge) - ENNReal.ofReal k * s)
        (y (G.target edge) + ENNReal.ofReal k * s) := by
  filter_upwards [gt_mem_nhds (ENNReal.ofReal_pos.2 hδ)] with s hs a ha
  have hstop : s ≠ ⊤ := ne_top_of_lt (hs.trans ENNReal.ofReal_lt_top)
  have hsδ : s.toReal < δ := ENNReal.toReal_lt_of_lt_ofReal hs
  have h := hT.edgeMap_mem_Icc edge hfin hstop (b := k * s.toReal) (fun z hz hzp =>
    (hbound z hz (hzp.trans_lt hsδ)).trans (mul_le_mul_of_nonneg_left hzp hk)) ha
  rwa [htight, ENNReal.ofReal_mul hk, ENNReal.ofReal_toReal hstop] at h

end IsRealOnFinite

/-- The derivative within `[0, ∞)` of a map monotone on `[0, ∞)` is nonnegative. -/
private theorem nonneg_of_hasDerivWithinAt_Ici {f : ℝ → ℝ} {f' p : ℝ} (hp : 0 ≤ p)
    (hd : HasDerivWithinAt f f' (Ici 0) p) (hf : MonotoneOn f (Ici 0)) : 0 ≤ f' := by
  have ht := (hasDerivWithinAt_iff_tendsto_slope.1 hd).mono_left
    (nhdsWithin_mono p (show Ioi p ⊆ Ici 0 \ {p} from fun z hz =>
      ⟨mem_Ici.2 (hp.trans (le_of_lt hz)), ne_of_gt hz⟩))
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : p < z)
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.2 (hf (mem_Ici.2 hp) (mem_Ici.2 (hp.trans hz.le)) hz.le))
    (sub_nonneg.2 hz.le)

/-- A derivative within `[0, ∞)` at a tight edge gives the linear order-interval bounds of
`Maths.Transport.exists_rate_bellman_iterate_mem_Icc` for every `κ` above it. -/
theorem IsRealOnFinite.eventually_edgeMap_mem_Icc_of_hasDerivWithinAt (hT : IsRealOnFinite T R)
    {y : V → ℝ≥0∞} {edge : E} (htight : T.IsTightAt y edge) (hfin : y (G.source edge) ≠ ⊤)
    {f' : ℝ} (hf' : 0 ≤ f')
    (hd : HasDerivWithinAt (R.edgeMap edge) f' (Ici 0) (y (G.source edge)).toReal)
    {κ : ℝ≥0∞} (hκ : ENNReal.ofReal f' < κ) :
    ∀ᶠ s in 𝓝 0, ∀ a ∈ Icc (y (G.source edge) - s) (y (G.source edge) + s),
      T.edgeMap edge a ∈ Icc (y (G.target edge) - κ * s) (y (G.target edge) + κ * s) := by
  obtain ⟨k, hk, hf'k, hkκ⟩ := ENNReal.lt_iff_exists_real_btwn.1 hκ
  rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg hf'] at hf'k
  obtain ⟨δ, hδ, hbound⟩ :=
    exists_abs_sub_le_of_hasDerivWithinAt hd (by rwa [abs_of_nonneg hf'])
  filter_upwards [hT.eventually_edgeMap_mem_Icc htight hfin hk hδ
    fun z hz => hbound z (mem_Ici.2 hz)] with s hs a ha
  exact Icc_tsub_add_subset (mul_le_mul' hkκ.le le_rfl) (hs a ha)

/-- An edge map whose real part is continuous within `[0, ∞)` at a finite value `p`, with value
below `q` there, stays below `q` near `p`. -/
theorem IsRealOnFinite.eventually_edgeMap_le (hT : IsRealOnFinite T R) {edge : E}
    {p q : ℝ≥0∞} (hp : p ≠ ⊤) (hcont : ContinuousWithinAt (R.edgeMap edge) (Ici 0) p.toReal)
    (hlt : T.edgeMap edge p < q) : ∀ᶠ a in 𝓝 p, T.edgeMap edge a ≤ q := by
  have heq : (fun z => ENNReal.ofReal (R.edgeMap edge z.toReal)) =ᶠ[𝓝 p] T.edgeMap edge := by
    filter_upwards [ENNReal.isOpen_ne_top.mem_nhds hp] with z hz
    rw [← hT.edgeMap_ofReal edge ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hz]
  have htoReal : Tendsto ENNReal.toReal (𝓝 p) (𝓝[Ici 0] p.toReal) :=
    tendsto_nhdsWithin_iff.2 ⟨ENNReal.tendsto_toReal hp,
      Eventually.of_forall fun _ => ENNReal.toReal_nonneg⟩
  have hcontT : ContinuousAt (T.edgeMap edge) p :=
    ((ENNReal.continuous_ofReal.tendsto _).comp (hcont.tendsto.comp htoReal)).congr' heq
      |>.trans (by rw [← heq.eq_of_nhds])
  exact (hcontT.eventually (gt_mem_nhds hlt)).mono fun _ h => h.le

/-- **Linearization: exponential stability.**  Let `T` be a monotone transport with fibers
`[0, ∞]`, real on finite values, on finitely many vertices and edges, and let `y` be a finite
Bellman fixed point.  Suppose every edge `u → v` tight at `y` has a real edge map with derivative
`slope e` within `[0, ∞)` at `y u` (a right derivative when `y u = 0`), every other real edge map
is continuous within `[0, ∞)` at `y u`, and every nonempty tight closed walk has multiplier, the
product of the slopes along it, below `1`.  Then `y` is exponentially stable.  No concavity is
used. -/
theorem isExponentiallyStable_bellman_of_walkProd_lt_one [Finite V] [Finite E]
    (hmono : T.IsMonotone) (hT : IsRealOnFinite T R) {lower y : V → ℝ≥0∞}
    (hy : T.bellman lower y = y) (hyfin : ∀ v, y v ≠ ⊤) (slope : E → ℝ)
    (hderiv : ∀ e, T.IsTightAt y e →
      HasDerivWithinAt (R.edgeMap e) (slope e) (Ici 0) (y (G.source e)).toReal)
    (hcont : ∀ e, ¬T.IsTightAt y e →
      ContinuousWithinAt (R.edgeMap e) (Ici 0) (y (G.source e)).toReal)
    (hmult : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ e ∈ cycle.edges, T.IsTightAt y e) → walkProd slope cycle < 1) :
    IsExponentiallyStable (T.bellman lower) y := by
  have hslope : ∀ e, T.IsTightAt y e → 0 ≤ slope e := fun e he =>
    nonneg_of_hasDerivWithinAt_Ici ENNReal.toReal_nonneg (hderiv e he) (hT.monotoneOn hmono e)
  obtain ⟨-, hlax⟩ := bellman_le_iff.1 hy.le
  exact isExponentiallyStable_bellman_of_mem_Icc hy hyfin (T.IsTightAt y) (T.IsTightAt y) slope
    (fun e he _ => hslope e he) (fun base cycle hpos hS => ⟨hS, hmult base cycle hpos hS⟩)
    (fun e he _ κ hκ => hT.eventually_edgeMap_mem_Icc_of_hasDerivWithinAt he (hyfin _)
      (hslope e he) (hderiv e he) hκ)
    (fun e he h => absurd he h)
    (fun e he => hT.eventually_edgeMap_le (hyfin _) (hcont e he)
      (lt_of_le_of_ne (hlax e) he))
    fun e he _ => he

/-- **Linearization: weighted contraction.**  Under the hypotheses of
`Maths.Transport.isExponentiallyStable_bellman_of_walkProd_lt_one`, the Bellman operator
contracts, near `y`, the max deviation from `y` weighted by a contractive gauge of the slopes on
the tight edges: there are finite positive weights `W`, a rate `ρ < 1` and a radius `r > 0` such
that from deviation at most `c * W v` at every vertex `v`, with `c ≤ r`, the `n`-th iterate has
deviation at most `c * ρ ^ n * W v`. -/
theorem exists_gauge_bellman_iterate_mem_Icc_of_walkProd_lt_one [Finite V] [Finite E]
    (hmono : T.IsMonotone) (hT : IsRealOnFinite T R) {lower y : V → ℝ≥0∞}
    (hy : T.bellman lower y = y) (hyfin : ∀ v, y v ≠ ⊤) (slope : E → ℝ)
    (hderiv : ∀ e, T.IsTightAt y e →
      HasDerivWithinAt (R.edgeMap e) (slope e) (Ici 0) (y (G.source e)).toReal)
    (hcont : ∀ e, ¬T.IsTightAt y e →
      ContinuousWithinAt (R.edgeMap e) (Ici 0) (y (G.source e)).toReal)
    (hmult : ∀ (base : V) (cycle : G.Walk base base), 0 < cycle.length →
      (∀ e ∈ cycle.edges, T.IsTightAt y e) → walkProd slope cycle < 1) :
    ∃ (W : V → ℝ≥0∞) (ρ r : ℝ≥0∞), (∀ v, W v ≠ 0 ∧ W v ≠ ⊤) ∧ ρ < 1 ∧ r ≠ 0 ∧
      ∀ c ≤ r, ∀ x : V → ℝ≥0∞, (∀ v, x v ∈ Icc (y v - c * W v) (y v + c * W v)) →
        ∀ (n : ℕ) (v : V), (T.bellman lower)^[n] x v ∈
          Icc (y v - c * ρ ^ n * W v) (y v + c * ρ ^ n * W v) := by
  have hslope : ∀ e, T.IsTightAt y e → 0 ≤ slope e := fun e he =>
    nonneg_of_hasDerivWithinAt_Ici ENNReal.toReal_nonneg (hderiv e he) (hT.monotoneOn hmono e)
  obtain ⟨-, hlax⟩ := bellman_le_iff.1 hy.le
  exact exists_gauge_bellman_iterate_mem_Icc hy hyfin (T.IsTightAt y) slope hslope hmult
    (fun e he κ hκ => hT.eventually_edgeMap_mem_Icc_of_hasDerivWithinAt he (hyfin _)
      (hslope e he) (hderiv e he) hκ)
    (fun e he => hT.eventually_edgeMap_le (hyfin _) (hcont e he)
      (lt_of_le_of_ne (hlax e) he))
    fun e he _ => he

/-- **The chain rule along a tight walk.**  Along a walk all of whose edges are tight at `y`,
starting at a finite value and with derivatives `slope e` within `[0, ∞)` of the real edge maps
at the source values, the values stay finite, the real walk map carries the start value to the
finish value, and its derivative within `[0, ∞)` at the start value is the product of the
slopes. -/
theorem IsRealOnFinite.hasDerivWithinAt_walkMap (hT : IsRealOnFinite T R) {y : V → ℝ≥0∞}
    (slope : E → ℝ) {start finish : V} (walk : G.Walk start finish) (hstart : y start ≠ ⊤)
    (htight : ∀ e ∈ walk.edges, T.IsTightAt y e)
    (hderiv : ∀ e ∈ walk.edges,
      HasDerivWithinAt (R.edgeMap e) (slope e) (Ici 0) (y (G.source e)).toReal) :
    y finish ≠ ⊤ ∧ R.walkMap walk (y start).toReal = (y finish).toReal ∧
      HasDerivWithinAt (R.walkMap walk) (walkProd slope walk) (Ici 0) (y start).toReal := by
  induction walk with
  | nil => exact ⟨hstart, rfl, by rw [walkProd_nil]; exact hasDerivWithinAt_id _ _⟩
  | concat edge walk ih =>
      have hmem : ∀ e ∈ walk.edges, e ∈ (walk.concat edge).edges := fun e he => by
        rw [EdgeGraph.Walk.edges_concat]
        exact List.mem_append_left _ he
      have hlast : edge ∈ (walk.concat edge).edges := by
        rw [EdgeGraph.Walk.edges_concat]
        exact List.mem_append_right _ (List.mem_singleton_self _)
      obtain ⟨hfin, hval, hd⟩ := ih (fun e he => htight e (hmem e he))
        (fun e he => hderiv e (hmem e he))
      have htarget : T.edgeMap edge (ENNReal.ofReal (y (G.source edge)).toReal) =
          y (G.target edge) := by
        rw [ENNReal.ofReal_toReal hfin]
        exact htight edge hlast
      rw [hT.edgeMap_ofReal edge ENNReal.toReal_nonneg] at htarget
      have hnn : 0 ≤ R.edgeMap edge (y (G.source edge)).toReal :=
        hT.mapsTo edge (mem_Ici.2 ENNReal.toReal_nonneg)
      refine ⟨htarget ▸ ENNReal.ofReal_ne_top, ?_, ?_⟩
      · change R.edgeMap edge (R.walkMap walk (y start).toReal) = _
        rw [hval, ← htarget, ENNReal.toReal_ofReal hnn]
      · have hd' := hderiv edge hlast
        rw [← hval] at hd'
        have := hd'.comp (y start).toReal hd (hT.mapsTo_walkMap walk)
        rw [walkProd_concat, mul_comm]
        exact this

/-- **Linearization: instability.**  Let `T` be a monotone transport with fibers `[0, ∞]`, real on
finite values, and let `y` have a finite value at the base of a closed walk all of whose edges are
tight at `y`, with derivatives `slope e` within `[0, ∞)` of the real edge maps at the source
values and multiplier, the product of the slopes, above `1`.  Then `y` is not Lyapunov stable
for the Bellman operator: raising `y` at the base by any `δ > 0`, the value there after `k` turns
of the closed walk is at least `y base + min (μ' ^ k * δ) s₀` for some `μ' > 1` and `s₀ > 0`. -/
theorem not_isLyapunovStable_bellman_of_one_lt_walkProd (hmono : T.IsMonotone)
    (hT : IsRealOnFinite T R) {lower y : V → ℝ≥0∞} {base : V} (hbase : y base ≠ ⊤)
    (cycle : G.Walk base base) (htight : ∀ e ∈ cycle.edges, T.IsTightAt y e) (slope : E → ℝ)
    (hderiv : ∀ e ∈ cycle.edges,
      HasDerivWithinAt (R.edgeMap e) (slope e) (Ici 0) (y (G.source e)).toReal)
    (hmult : 1 < walkProd slope cycle) : ¬IsLyapunovStable (T.bellman lower) y := by
  classical
  intro hstable
  obtain ⟨-, hval, hd⟩ := hT.hasDerivWithinAt_walkMap slope cycle hbase htight hderiv
  set p := (y base).toReal with hpdef
  set h := R.walkMap cycle with hhdef
  set μ := walkProd slope cycle
  set μ' := (1 + μ) / 2 with hμ'
  have hμ'1 : 1 < μ' := by rw [hμ']; linarith
  have hμ'μ : μ' < μ := by rw [hμ']; linarith
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  -- Growth of the real holonomy to the right of its fixed point `p`.
  have hev : ∀ᶠ z in 𝓝[>] p, μ' < _root_.slope h p z :=
    ((hasDerivWithinAt_iff_tendsto_slope.1 hd).mono_left
      (nhdsWithin_mono p (show Ioi p ⊆ Ici 0 \ {p} from fun z hz =>
        ⟨mem_Ici.2 (hp0.trans (le_of_lt hz)), ne_of_gt hz⟩))).eventually
      (lt_mem_nhds hμ'μ)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  set s₀ := (u - p) / 2 with hs₀
  have hs₀pos : 0 < s₀ := by rw [hs₀]; linarith [mem_Ioi.1 hu]
  have hgrow : ∀ t, 0 < t → t ≤ s₀ → p + μ' * t ≤ h (p + t) := by
    intro t ht hts
    have hmem : p + t ∈ Ioo p u := ⟨by linarith, by rw [hs₀] at hts; linarith⟩
    have hslope : μ' < _root_.slope h p (p + t) := hsub hmem
    rw [slope_def_field, hval, lt_div_iff₀ (by linarith)] at hslope
    linarith
  -- Iterates of the holonomy of `T` from a raised value.
  have hmonoH : Monotone (T.holonomy cycle) := hmono.walkMap cycle
  have hiter : ∀ δ, 0 < δ → δ ≤ s₀ → ∀ k : ℕ,
      ENNReal.ofReal (p + min (μ' ^ k * δ) s₀) ≤
        (T.holonomy cycle)^[k] (ENNReal.ofReal (p + δ)) := by
    intro δ hδ hδs k
    induction k with
    | zero => simp [min_eq_left hδs]
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        have hmk : 0 < min (μ' ^ k * δ) s₀ :=
          lt_min (mul_pos (pow_pos (one_pos.trans hμ'1) _) hδ) hs₀pos
        refine le_trans ?_ (hmonoH ih)
        rw [holonomy, hT.walkMap_ofReal cycle (by linarith)]
        refine ENNReal.ofReal_le_ofReal (le_trans ?_ (hgrow _ hmk (min_le_right _ _)))
        have : min (μ' ^ (k + 1) * δ) s₀ ≤ μ' * min (μ' ^ k * δ) s₀ := by
          rcases le_total (μ' ^ k * δ) s₀ with hk | hk
          · rw [min_eq_left hk, pow_succ, mul_comm (μ' ^ k), mul_assoc]
            exact min_le_left _ _
          · rw [min_eq_right hk]
            exact (min_le_right _ _).trans (le_mul_of_one_le_left hs₀pos.le hμ'1.le)
        linarith
  -- The neighbourhood that perturbations leave.
  have hU : (fun x : V → ℝ≥0∞ => x base) ⁻¹' Iio (ENNReal.ofReal (p + s₀)) ∈ 𝓝 y :=
    (continuous_apply base).continuousAt (Iio_mem_nhds (by
      rw [← ENNReal.ofReal_toReal hbase]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)))
  have hpert : Tendsto (fun δ : ℝ => Function.update y base (ENNReal.ofReal (p + δ))) (𝓝[>] 0)
      (𝓝 y) := by
    refine tendsto_pi_nhds.2 fun v => ?_
    by_cases hv : v = base
    · subst hv
      simp only [Function.update_self]
      have h := (ENNReal.continuous_ofReal.tendsto (p + 0)).comp
        ((tendsto_const_nhds (x := p)).add (tendsto_id (x := 𝓝 (0 : ℝ))))
      rw [add_zero, hpdef, ENNReal.ofReal_toReal hbase] at h
      exact h.mono_left nhdsWithin_le_nhds
    · simp only [Function.update_of_ne hv]
      exact tendsto_const_nhds
  obtain ⟨δ, ⟨hδU, hδs⟩, hδpos⟩ := (((hpert.eventually (hstable _ hU)).and
    (Ioc_mem_nhdsGT hs₀pos)).and self_mem_nhdsWithin).exists
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hμ'1).eventually_ge_atTop
    (s₀ / δ)).exists
  have h2 := holonomy_iterate_le_bellman_iterate hmono lower
    (Function.update y base (ENNReal.ofReal (p + δ))) cycle k
  rw [Function.update_self] at h2
  have hbound := (hiter δ hδpos hδs.2 k).trans h2
  rw [min_eq_right ((div_le_iff₀ hδpos).1 hk)] at hbound
  exact lt_irrefl _ (hbound.trans_lt (hδU (k * cycle.length)))

end Transport

end Maths
