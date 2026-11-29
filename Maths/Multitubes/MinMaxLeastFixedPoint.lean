/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.MinMaxGerm
public import Maths.Multitubes.MinMaxGermHigher

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Lattice

/-!
# Least fixed points of parametric min-max Bellman operators

Let `T θ` be transports with monotone edge maps, depending on a parameter `θ`, whose fibers are a
complete linear order with the order topology, such as `[0, ∞]`.  This file studies how the
least fixed points of their min-max Bellman operators (`Maths.Transport.minMaxBellman`) depend on
`θ`.

**Kleene iteration.**  If the edge maps are continuous at every value below the least fixed
point, the least fixed point is the join of the iterates from `⊥`
(`Maths.lfp_minMaxBellmanOrderHom_eq_iSup_iterate`); at minimizing vertices this uses that a
finite meet of increasing sequences is the join of the meets of their terms.  If moreover the lower
and upper data are continuous in the parameter, and the edge maps are jointly continuous at the
values below the least fixed point at `θ₀`, every iterate is continuous in the parameter at `θ₀`
(`Maths.continuousAt_iterate_minMaxBellman`).  The least fixed points lie above the iterates, so
in the limit they do not drop below the least fixed point at `θ₀`; bounded above by a family
tending to it, they converge to it (`Maths.tendsto_lfp_minMaxBellman`).

**The least fixed point is the local branch.**  On `[0, ∞]`, for edge maps agreeing on finite
values with real maps `F e (·, θ)`, the min-max Bellman operator with lower data `⊥` and upper
data `⊤` acts on finite families as the real min-max operator
(`Maths.Transport.minMaxBellman_ofReal`).  Suppose the least fixed point at `θ₀` is the finite
family `x₀`, and the tight edge maps and the tight closed walks satisfy the hypotheses of the
implicit function theorem for min-max fixed points
(`Maths.exists_realMinMax_branch_of_walkProd_lt_one`).  Above the local branch `x θ`, the families
`x θ + η θ * w`, for a contractive gauge `w` and `η θ` of the size of `x θ - x₀`, are pre-fixed
points (`Maths.eventually_realMinMax_add_mul_le`), so they bound the least fixed points from
above.  Hence the least fixed points converge to `x₀`, and by local uniqueness they coincide
with the branch for `θ` near `θ₀`; in particular their one-sided first-order germs exist and are
the solutions of the first-order systems (`Maths.exists_lfp_minMaxBellman_eq_branch`,
`Maths.exists_lfp_bellman_eq_branch`).  No uniqueness of finite fixed points is assumed.  For
`C^k` tight edge maps the germs of every order follow from those of the branch
(`Maths.exists_lfp_minMaxBellman_higherOrderGerm`).

## Main results

* `Maths.minMaxBellmanOrderHom_true`: with every vertex maximizing, the min-max Bellman operator
  is the Bellman operator.
* `Maths.lfp_minMaxBellmanOrderHom_eq_iSup_iterate`: Kleene's theorem for min-max Bellman
  operators.
* `Maths.continuousAt_iterate_minMaxBellman`: continuity of the iterates in the parameter.
* `Maths.tendsto_lfp_minMaxBellman`: convergence of least fixed points under an upper bound.
* `Maths.Transport.realMinMax_nonneg`, `Maths.Transport.minMaxBellman_ofReal`: the min-max
  Bellman operator on `[0, ∞]` at finite families.
* `Maths.eventually_realMinMax_add_mul_le`: pre-fixed points above the local branch.
* `Maths.exists_lfp_minMaxBellman_eq_branch`, `Maths.exists_lfp_bellman_eq_branch`: the least
  fixed point is the local branch, with its first-order germs.
* `Maths.exists_lfp_minMaxBellman_higherOrderGerm`: for `C^k` tight edge maps, the least fixed point
  has right and left germs of every order `k`, computed by the order-by-order recursion.

## Tags

least fixed point, Kleene iteration, continuity of fixed points, min-max function, Bellman
operator, implicit function theorem, sensitivity, deterministic game
-/

@[expose] public section

noncomputable section

open Filter Topology Set ENNReal

namespace Maths

variable {V E : Type*} {G : EdgeGraph V E}

open Transport

/-! ### Kleene iteration -/

section Kleene

variable {α : Type*} [CompleteLinearOrder α]

/-- A finite meet of increasing sequences, met with a constant, is at most the join over `k` of
the meets of their terms at `k`. -/
private theorem inf_iInf_iSup_le {ι : Type*} [Finite ι] (b : α) {g : ι → ℕ → α}
    (hg : ∀ i, Monotone (g i)) : b ⊓ ⨅ i, ⨆ k, g i k ≤ ⨆ k, b ⊓ ⨅ i, g i k := by
  refine le_of_forall_lt fun c hc => ?_
  have hcb : c < b := lt_of_lt_of_le hc inf_le_left
  have hci : ∀ i, ∃ k, c < g i k := fun i =>
    lt_iSup_iff.1 (lt_of_lt_of_le hc (inf_le_right.trans (iInf_le _ i)))
  choose K hK using hci
  obtain ⟨N, hN⟩ := Finite.exists_le K
  refine lt_of_lt_of_le ?_ (le_iSup (fun k => b ⊓ ⨅ i, g i k) N)
  refine lt_inf_iff.2 ⟨hcb, ?_⟩
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [iInf_of_empty]
    exact lt_of_lt_of_le hcb le_top
  · obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun i => g i N)
    rw [← hi]
    exact lt_of_lt_of_le (hK i) (hg i (hN i))

/-- With every vertex maximizing, the min-max Bellman operator is the Bellman operator. -/
theorem minMaxBellmanOrderHom_true {T : Transport G fun _ => α} (hmono : T.IsMonotone)
    (lower upper : V → α) :
    minMaxBellmanOrderHom hmono (fun _ => True) lower upper = bellmanOrderHom hmono lower :=
  OrderHom.ext _ _ (funext fun family => funext fun v =>
    minMaxBellman_of_isMax (T := T) (isMax := fun _ => True) (lower := lower) (upper := upper)
      (vertex := v) trivial family)

variable [TopologicalSpace α] [OrderTopology α]

/-- **Kleene's theorem for min-max Bellman operators.**  If the edge maps are monotone and
continuous at every value below the least fixed point, the least fixed point of the min-max
Bellman operator is the join of its iterates from `⊥`. -/
theorem lfp_minMaxBellmanOrderHom_eq_iSup_iterate [Finite E] {T : Transport G fun _ => α}
    (hmono : T.IsMonotone) (isMax : V → Prop) (lower upper : V → α)
    (hcont : ∀ edge, ∀ a ≤ OrderHom.lfp (minMaxBellmanOrderHom hmono isMax lower upper)
      (G.source edge), ContinuousAt (T.edgeMap edge) a) :
    OrderHom.lfp (minMaxBellmanOrderHom hmono isMax lower upper) =
      ⨆ k, (T.minMaxBellman isMax lower upper)^[k] ⊥ := by
  set f := minMaxBellmanOrderHom hmono isMax lower upper with hf
  set y : ℕ → V → α := fun k => (T.minMaxBellman isMax lower upper)^[k] ⊥ with hy
  have hle : ∀ k, y k ≤ OrderHom.lfp f := by
    intro k
    induction k with
    | zero => exact bot_le
    | succ k ih =>
      change (T.minMaxBellman isMax lower upper)^[k + 1] ⊥ ≤ _
      rw [Function.iterate_succ_apply']
      calc T.minMaxBellman isMax lower upper (y k) = f (y k) := rfl
        _ ≤ f (OrderHom.lfp f) := f.monotone ih
        _ = OrderHom.lfp f := f.map_lfp
  have hymono : Monotone y := f.monotone.monotone_iterate_of_le_map bot_le
  have hsucc : ∀ k, T.minMaxBellman isMax lower upper (y k) = y (k + 1) := fun k => by
    simp only [hy]
    rw [Function.iterate_succ_apply']
  refine le_antisymm (OrderHom.lfp_le f fun vertex => ?_) (iSup_le hle)
  have hval : ∀ edge : IncomingAt (G := G) vertex,
      T.edgeMap edge.1 ((⨆ k, y k) (G.source edge.1)) =
        ⨆ k, T.edgeMap edge.1 (y k (G.source edge.1)) := fun edge => by
    rw [iSup_apply]
    refine Monotone.map_ciSup_of_continuousAt (hcont edge.1 _ ?_) (hmono edge.1)
    exact iSup_le fun k => hle k _
  change T.minMaxBellman isMax lower upper (⨆ k, y k) vertex ≤ (⨆ k, y k) vertex
  rw [iSup_apply]
  by_cases hv : isMax vertex
  · rw [minMaxBellman_of_isMax hv]
    simp only [bellman, Pi.sup_apply, incomingSup, fiberCast_const, hval]
    rw [iSup_comm, sup_iSup]
    refine iSup_le fun k => le_trans ?_ (le_iSup _ (k + 1))
    rw [← hsucc k, minMaxBellman_of_isMax hv]
    simp only [bellman, Pi.sup_apply, incomingSup, fiberCast_const, le_rfl]
  · rw [minMaxBellman_of_not_isMax hv]
    simp only [incomingInf, fiberCast_const, hval]
    refine (inf_iInf_iSup_le _ fun edge _ _ h => hmono edge.1 (hymono h _)).trans
      (iSup_le fun k => le_trans ?_ (le_iSup _ (k + 1)))
    rw [← hsucc k, minMaxBellman_of_not_isMax hv]
    simp only [incomingInf, fiberCast_const, le_rfl]

/-- An iterate of a monotone map from `⊥` lies below its least fixed point. -/
private theorem iterate_bot_le_lfp {β : Type*} [CompleteLattice β] (f : β →o β) (k : ℕ) :
    f^[k] ⊥ ≤ OrderHom.lfp f := by
  induction k with
  | zero => exact bot_le
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (f.monotone ih).trans f.map_lfp.le

end Kleene

/-! ### Continuity of least fixed points in the parameter -/

section Parametric

variable {α : Type*} [CompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α]
  {Θ : Type*} [TopologicalSpace Θ]

/-- **Continuity of Kleene iterates in the parameter.**  Let the lower and upper data be
continuous in the parameter at `θ₀`, and every edge map jointly continuous at `(a, θ₀)` for all
values `a` below a family `B` at its source that bounds every iterate from `⊥` at `θ₀`.  Then
every iterate from `⊥` of the min-max Bellman operator is continuous in the parameter at `θ₀`. -/
theorem continuousAt_iterate_minMaxBellman [Finite E] {T : Θ → Transport G fun _ => α}
    (isMax : V → Prop) {lower upper : Θ → V → α} {θ₀ : Θ}
    (hlower : ∀ v, ContinuousAt (fun θ => lower θ v) θ₀)
    (hupper : ∀ v, ContinuousAt (fun θ => upper θ v) θ₀) {B : V → α}
    (hcont : ∀ edge, ∀ a ≤ B (G.source edge),
      ContinuousAt (fun p : α × Θ => (T p.2).edgeMap edge p.1) (a, θ₀))
    (hB : ∀ k, ((T θ₀).minMaxBellman isMax (lower θ₀) (upper θ₀))^[k] ⊥ ≤ B) (k : ℕ) (v : V) :
    ContinuousAt (fun θ => ((T θ).minMaxBellman isMax (lower θ) (upper θ))^[k] ⊥ v) θ₀ := by
  classical
  induction k generalizing v with
  | zero => exact continuousAt_const
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    set y : Θ → V → α := fun θ => ((T θ).minMaxBellman isMax (lower θ) (upper θ))^[k] ⊥
      with hy
    have hedge : ∀ edge : E,
        ContinuousAt (fun θ => (T θ).edgeMap edge (y θ (G.source edge))) θ₀ := fun edge =>
      ContinuousAt.comp (g := fun p : α × Θ => (T p.2).edgeMap edge p.1)
        (f := fun θ => (y θ (G.source edge), θ)) (hcont edge _ (hB k _))
        ((ih _).prodMk continuousAt_id)
    have : Fintype (IncomingAt (G := G) v) := Fintype.ofFinite _
    by_cases hv : isMax v
    · simp only [minMaxBellman_of_isMax hv, bellman, Pi.sup_apply, incomingSup, fiberCast_const,
        ← Finset.sup_univ_eq_iSup]
      exact (hlower v).sup (ContinuousAt.finset_sup_apply fun edge _ => hedge edge.1)
    · simp only [minMaxBellman_of_not_isMax hv, incomingInf, fiberCast_const,
        ← Finset.inf_univ_eq_iInf]
      exact (hupper v).inf (ContinuousAt.finset_inf_apply fun edge _ => hedge edge.1)

/-- **Least fixed points converge.**  Let the edge maps be monotone, the lower and upper data
continuous in the parameter at `θ₀`, and every edge map jointly continuous at `(a, θ₀)` for all
values `a` below the least fixed point at `θ₀` at its source.  If the least fixed points lie, for
`θ` near `θ₀`, below a family `Y θ` tending to the least fixed point at `θ₀`, then the least
fixed points tend to it.

The lower bound is Kleene's: the iterates from `⊥` lie below every least fixed point, at `θ₀`
they increase to the least fixed point
(`Maths.lfp_minMaxBellmanOrderHom_eq_iSup_iterate`), and each is continuous in the parameter
(`Maths.continuousAt_iterate_minMaxBellman`).  Any family of fixed points, or of pre-fixed
points, serves as `Y`. -/
theorem tendsto_lfp_minMaxBellman [Finite E] {T : Θ → Transport G fun _ => α}
    (hmono : ∀ θ, (T θ).IsMonotone) (isMax : V → Prop) {lower upper : Θ → V → α} {θ₀ : Θ}
    (hlower : ∀ v, ContinuousAt (fun θ => lower θ v) θ₀)
    (hupper : ∀ v, ContinuousAt (fun θ => upper θ v) θ₀)
    (hcont : ∀ edge, ∀ a ≤ OrderHom.lfp (minMaxBellmanOrderHom (hmono θ₀) isMax (lower θ₀)
      (upper θ₀)) (G.source edge),
        ContinuousAt (fun p : α × Θ => (T p.2).edgeMap edge p.1) (a, θ₀))
    {Y : Θ → V → α}
    (hY : ∀ᶠ θ in 𝓝 θ₀,
      OrderHom.lfp (minMaxBellmanOrderHom (hmono θ) isMax (lower θ) (upper θ)) ≤ Y θ)
    (hYlim : Tendsto Y (𝓝 θ₀)
      (𝓝 (OrderHom.lfp (minMaxBellmanOrderHom (hmono θ₀) isMax (lower θ₀) (upper θ₀))))) :
    Tendsto (fun θ => OrderHom.lfp (minMaxBellmanOrderHom (hmono θ) isMax (lower θ) (upper θ)))
      (𝓝 θ₀)
      (𝓝 (OrderHom.lfp (minMaxBellmanOrderHom (hmono θ₀) isMax (lower θ₀) (upper θ₀)))) := by
  have hiter : ∀ θ k, ((T θ).minMaxBellman isMax (lower θ) (upper θ))^[k] ⊥ ≤
      OrderHom.lfp (minMaxBellmanOrderHom (hmono θ) isMax (lower θ) (upper θ)) := fun θ k =>
    iterate_bot_le_lfp (minMaxBellmanOrderHom (hmono θ) isMax (lower θ) (upper θ)) k
  have hkleene := lfp_minMaxBellmanOrderHom_eq_iSup_iterate (hmono θ₀) isMax (lower θ₀)
    (upper θ₀) fun edge a ha => ContinuousAt.comp (g := fun p : α × Θ => (T p.2).edgeMap edge p.1)
      (f := fun b => (b, θ₀)) (hcont edge a ha) (continuous_id.prodMk continuous_const).continuousAt
  have hcontk := continuousAt_iterate_minMaxBellman isMax hlower hupper hcont (hiter θ₀)
  refine tendsto_pi_nhds.2 fun v => tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · rw [hkleene, iSup_apply] at hb
    obtain ⟨k, hk⟩ := lt_iSup_iff.1 hb
    filter_upwards [(tendsto_order.1 (hcontk k v).tendsto).1 b hk] with θ hθ
    exact lt_of_lt_of_le hθ (hiter θ k v)
  · filter_upwards [hY, (tendsto_order.1 (tendsto_pi_nhds.1 hYlim v)).2 b hb] with θ h1 h2
    exact lt_of_le_of_lt (h1 v) h2

end Parametric

/-! ### Real values and the local branch -/

section Real

/-- The real min-max operator is nonnegative where every transported value is nonnegative. -/
theorem Transport.realMinMax_nonneg [Finite E] {isMax : V → Prop} {T : Transport G fun _ => ℝ}
    {family : V → ℝ} (h : ∀ edge, 0 ≤ T.edgeMap edge (family (G.source edge))) (vertex : V) :
    0 ≤ T.realMinMax isMax family vertex := by
  rcases isEmpty_or_nonempty (IncomingAt (G := G) vertex) with hv | hv
  · rw [realMinMax_of_isEmpty]
  · obtain ⟨edge, he⟩ := T.exists_edgeMap_eq_realMinMax (isMax := isMax) (vertex := vertex) family
    rw [← he]
    exact h edge.1

/-- **Bridge to the min-max Bellman operator on `[0, ∞]`.**  Let a transport with fibers `ℝ≥0∞`
agree with a transport with real fibers at the values of a real family, and let every minimizing
vertex have an incoming edge.  Then the min-max Bellman operator with lower data `⊥` and upper
data `⊤` sends `ENNReal.ofReal ∘ family` to `ENNReal.ofReal` of the real min-max operator. -/
theorem Transport.minMaxBellman_ofReal [Finite E] {T : Transport G fun _ => ℝ≥0∞}
    {R : Transport G fun _ => ℝ} {isMax : V → Prop} {family : V → ℝ}
    (hTR : ∀ edge, T.edgeMap edge (ENNReal.ofReal (family (G.source edge))) =
      ENNReal.ofReal (R.edgeMap edge (family (G.source edge))))
    (hne : ∀ vertex, ¬isMax vertex → Nonempty (IncomingAt (G := G) vertex)) :
    T.minMaxBellman isMax ⊥ ⊤ (fun vertex => ENNReal.ofReal (family vertex)) =
      fun vertex => ENNReal.ofReal (R.realMinMax isMax family vertex) := by
  funext vertex
  by_cases hv : isMax vertex
  · rw [minMaxBellman_of_isMax hv, realMinMax_of_isMax hv,
      ← realMinMax_of_isMax (isMax := fun _ => True) trivial]
    have hbot : (⊥ : V → ℝ≥0∞) = fun _ => ENNReal.ofReal 0 := by
      funext
      simp
    rw [hbot, congrFun (bellman_ofReal (T := T) (R := R) hTR fun _ => 0) vertex,
      ENNReal.ofReal_max, ENNReal.ofReal_zero]
    simp
  · rw [minMaxBellman_of_not_isMax hv, realMinMax_of_not_isMax hv]
    have := hne vertex hv
    simp only [Pi.top_apply, top_inf_eq, incomingInf, fiberCast_const, hTR]
    exact (Monotone.map_ciInf_of_continuousAt ENNReal.continuous_ofReal.continuousAt
      ENNReal.ofReal_mono (Finite.bddBelow_range _)).symm

/-- A continuous linear functional on `ℝ × ℝ` at a point of the first axis. -/
private theorem clm_apply_fst' (L : ℝ × ℝ →L[ℝ] ℝ) (a : ℝ) : L (a, 0) = a * L (1, 0) := by
  have : ((a, 0) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
  rw [this, map_smul, smul_eq_mul]

/-- The strict-derivative estimate along a filter on which two points approach the base point
with the same parameter. -/
private theorem eventually_abs_sub_sub_le' {f : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {p : ℝ × ℝ}
    (hf : HasStrictFDerivAt f L p) {ι : Type*} {l : Filter ι} {a b θ : ι → ℝ}
    (ha : Tendsto a l (𝓝 p.1)) (hb : Tendsto b l (𝓝 p.1)) (hθ : Tendsto θ l (𝓝 p.2))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, |f (a i, θ i) - f (b i, θ i) - (a i - b i) * L (1, 0)| ≤ ε * |a i - b i| := by
  have hQ : Tendsto (fun i => ((a i, θ i), (b i, θ i))) l (𝓝 (p, p)) :=
    (ha.prodMk_nhds hθ).prodMk_nhds (hb.prodMk_nhds hθ)
  filter_upwards [(hf.isLittleO.comp_tendsto hQ).def hε] with i hi
  simp only [Function.comp_apply, Prod.mk_sub_mk, sub_self, Prod.norm_mk, Real.norm_eq_abs,
    norm_zero] at hi
  rwa [max_eq_left (abs_nonneg _), clm_apply_fst'] at hi

/-- **Pre-fixed points above the local branch.**  Let `x₀` be a fixed point at `θ₀` of the real
min-max operator, with every edge map continuous at `(x₀ (source e), θ₀)`, every tight edge map
strictly differentiable there with derivative `F' e`, and absolute slopes `|F' e (1, 0)|` of the
tight edges admitting a contractive gauge `w` with rate `μ < 1`.  Let `x θ` be fixed points for
`θ` near `θ₀` tending to `x₀`, and `η θ ≥ 0` tend to `0`.  Then, for `θ` near `θ₀`, the family
`x θ + η θ * w` is a pre-fixed point of the real min-max operator at `θ`. -/
theorem eventually_realMinMax_add_mul_le [Finite V] [Finite E] {isMax : V → Prop}
    {F : E → ℝ × ℝ → ℝ} {θ₀ : ℝ} {x₀ : V → ℝ}
    (hfix : (parametricTransport G F θ₀).realMinMax isMax x₀ = x₀)
    (hcont : ∀ edge, ContinuousAt (F edge) (x₀ (G.source edge), θ₀))
    {F' : E → ℝ × ℝ →L[ℝ] ℝ} (hstrict : ∀ edge ∈ tightEdges G F θ₀ x₀,
      HasStrictFDerivAt (F edge) (F' edge) (x₀ (G.source edge), θ₀))
    {μ : ℝ} (hμ : μ < 1) {w : V → ℝ}
    (hgauge : MaxAffineTransport.IsContractiveGauge (G := G.restrictEdges (tightEdges G F θ₀ x₀))
      (fun edge => |F' edge.1 (1, 0)|) μ w)
    {x : ℝ → V → ℝ}
    (hx : ∀ᶠ θ in 𝓝 θ₀, (parametricTransport G F θ).realMinMax isMax (x θ) = x θ)
    (hlim : Tendsto x (𝓝 θ₀) (𝓝 x₀)) {η : ℝ → ℝ} (hη : ∀ᶠ θ in 𝓝 θ₀, 0 ≤ η θ)
    (hηlim : Tendsto η (𝓝 θ₀) (𝓝 0)) :
    ∀ᶠ θ in 𝓝 θ₀, ∀ v, (parametricTransport G F θ).realMinMax isMax
      (fun u => x θ u + η θ * w u) v ≤ x θ v + η θ * w v := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact Eventually.of_forall fun _ v => isEmptyElim v
  set S₀ := tightEdges G F θ₀ x₀ with hS₀
  have hw := hgauge.1
  set ρ := max μ 0 with hρ
  have hgaugeρ : ∀ edge : S₀, |F' edge.1 (1, 0)| * w (G.source edge.1) ≤
      ρ * w (G.target edge.1) := fun edge =>
    (hgauge.2 edge).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw _).le)
  obtain ⟨vmin, hvmin⟩ := Finite.exists_min w
  obtain ⟨vmax, hvmax⟩ := Finite.exists_max w
  set m := w vmin
  set W := w vmax
  have hm : 0 < m := hw vmin
  have hW : 0 < W := hw vmax
  have hρ0 : 0 ≤ ρ := le_max_right _ _
  have h1ρ : 0 < 1 - ρ := sub_pos.2 (max_lt hμ zero_lt_one)
  set ε := (1 - ρ) * m / W with hε_def
  have hε : 0 < ε := by positivity
  have hεW : ε * W = (1 - ρ) * m := by
    rw [hε_def]
    field_simp
  set y : ℝ → V → ℝ := fun θ u => x θ u + η θ * w u with hy
  have hylim : Tendsto y (𝓝 θ₀) (𝓝 x₀) := by
    refine tendsto_pi_nhds.2 fun u => ?_
    have := (((continuous_apply u).tendsto _).comp hlim).add (hηlim.mul_const (w u))
    simpa using this
  have hid : Tendsto (fun θ : ℝ => θ) (𝓝 θ₀) (𝓝 θ₀) := tendsto_id
  have hAy := eventually_realMinMax_eq_restrictEdges hfix hcont hid hylim
  have hAx := eventually_realMinMax_eq_restrictEdges hfix hcont hid hlim
  have hL : ∀ᶠ θ in 𝓝 θ₀, ∀ edge : S₀,
      |F edge.1 (y θ (G.source edge.1), θ) - F edge.1 (x θ (G.source edge.1), θ) -
        (y θ (G.source edge.1) - x θ (G.source edge.1)) * F' edge.1 (1, 0)| ≤
        ε * |y θ (G.source edge.1) - x θ (G.source edge.1)| :=
    eventually_all.2 fun edge => eventually_abs_sub_sub_le' (hstrict edge.1 edge.2)
      (((continuous_apply _).tendsto _).comp hylim) (((continuous_apply _).tendsto _).comp hlim)
      hid hε
  filter_upwards [hAy, hAx, hL, hx, hη] with θ hAyθ hAxθ hLθ hxθ hηθ v
  have hxv : x θ v = ((parametricTransport G F θ).restrictEdges S₀).realMinMax isMax (x θ) v := by
    rw [← hAxθ v]
    exact (congrFun hxθ v).symm
  change (parametricTransport G F θ).realMinMax isMax (y θ) v ≤ _
  rw [hAyθ v]
  have hbound := Transport.abs_realMinMax_sub_le
    (T := (parametricTransport G F θ).restrictEdges S₀)
    (T' := (parametricTransport G F θ).restrictEdges S₀) (isMax := isMax) (family := y θ)
    (other := x θ) (vertex := v) (C := η θ * w v) (by have := hw v; positivity) fun edge => by
      set e := edge.1.1
      set u := G.source e
      have he : G.target e = v := edge.2
      change |F e (y θ u, θ) - F e (x θ u, θ)| ≤ η θ * w v
      have hyx : y θ u - x θ u = η θ * w u := by
        simp only [hy]
        ring
      have h1 := hLθ edge.1
      change |F e (y θ u, θ) - F e (x θ u, θ) - (y θ u - x θ u) * F' e (1, 0)| ≤
        ε * |y θ u - x θ u| at h1
      rw [hyx, abs_of_nonneg (mul_nonneg hηθ (hw u).le)] at h1
      have h2 : |F' e (1, 0)| * w u ≤ ρ * w v := he ▸ hgaugeρ edge.1
      have h3 : |η θ * w u * F' e (1, 0)| = η θ * (|F' e (1, 0)| * w u) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hηθ, abs_of_pos (hw u)]
        ring
      calc |F e (y θ u, θ) - F e (x θ u, θ)|
          ≤ |F e (y θ u, θ) - F e (x θ u, θ) - η θ * w u * F' e (1, 0)| +
              |η θ * w u * F' e (1, 0)| := by
            have := abs_add_le (F e (y θ u, θ) - F e (x θ u, θ) - η θ * w u * F' e (1, 0))
              (η θ * w u * F' e (1, 0))
            rwa [sub_add_cancel] at this
        _ ≤ ε * (η θ * W) + η θ * (ρ * w v) := by
            rw [h3]
            gcongr
            · exact h1.trans (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hvmax u) hηθ) hε.le)
        _ = η θ * ((1 - ρ) * m + ρ * w v) := by
            rw [← hεW]
            ring
        _ ≤ η θ * w v := by
            refine mul_le_mul_of_nonneg_left ?_ hηθ
            nlinarith [hvmin v]
  rw [← hxv] at hbound
  linarith [(abs_sub_le_iff.1 hbound).1]

/-- **The least fixed point is the local branch.**  Let `T θ` be monotone transports with fibers
`ℝ≥0∞` agreeing, for `θ` near `θ₀`, on finite values with real edge maps `F e (·, θ)` that are
nonnegative on `[0, ∞)`, and let every minimizing vertex have an incoming edge.  Let `xs θ` be the
least fixed point of the min-max Bellman operator of `T θ` with lower data `⊥` and upper data `⊤`
(constant options are edges), finite at `θ₀` with value `ENNReal.ofReal ∘ x₀`.  Assume every
edge map continuous at `(a, θ₀)` for `0 ≤ a ≤ x₀ (source e)`, every map of an edge tight at
`x₀` strictly differentiable at `(x₀ (source e), θ₀)` with derivative `F' e`, and the cycle
condition on the tight edges.  Then:

* the first-order system on the tight edges has exactly one solution `δr`, and with the players
  exchanged exactly one solution `δl`;
* there is a neighborhood `U` of `x₀` such that, for `θ` near `θ₀`, `xs θ` is finite and its
  real values form a fixed point of the real min-max operator at `θ`, the only one in `U`;
* the real values of `xs θ` tend to `x₀`, with right germ `(x₀ v, δr v)` and left germ
  `(x₀ v, δl v)` at every vertex `v`.

No uniqueness of finite fixed points is assumed: the least fixed points are squeezed between the
Kleene iterates from `⊥`, which are continuous in `θ` and increase at `θ₀` to `xs θ₀`, and the
pre-fixed points `x θ + η θ * w` above the local branch `x θ`
(`Maths.eventually_realMinMax_add_mul_le`), so they converge to `x₀`
(`Maths.tendsto_lfp_minMaxBellman`), and local uniqueness identifies them with the branch. -/
theorem exists_lfp_minMaxBellman_eq_branch [Fintype V] [Finite E] {isMax : V → Prop}
    {T : ℝ → Transport G fun _ => ℝ≥0∞} (hmono : ∀ θ, (T θ).IsMonotone) {F : E → ℝ × ℝ → ℝ}
    {θ₀ : ℝ} {xs : ℝ → V → ℝ≥0∞}
    (hxs : ∀ θ, xs θ = OrderHom.lfp (minMaxBellmanOrderHom (hmono θ) isMax ⊥ ⊤))
    (hTR : ∀ᶠ θ in 𝓝 θ₀, ∀ edge (a : ℝ), 0 ≤ a →
      (T θ).edgeMap edge (ENNReal.ofReal a) = ENNReal.ofReal (F edge (a, θ)))
    (hFnn : ∀ᶠ θ in 𝓝 θ₀, ∀ edge (a : ℝ), 0 ≤ a → 0 ≤ F edge (a, θ))
    (hne : ∀ vertex, ¬isMax vertex → Nonempty (IncomingAt (G := G) vertex))
    {x₀ : V → ℝ} (hx₀ : ∀ v, 0 ≤ x₀ v) (hxs₀ : xs θ₀ = fun v => ENNReal.ofReal (x₀ v))
    (hcont : ∀ edge, ∀ a ∈ Icc 0 (x₀ (G.source edge)), ContinuousAt (F edge) (a, θ₀))
    {F' : E → ℝ × ℝ →L[ℝ] ℝ} (hstrict : ∀ edge ∈ tightEdges G F θ₀ x₀,
      HasStrictFDerivAt (F edge) (F' edge) (x₀ (G.source edge), θ₀))
    (hcycle : ∀ (vertex : V)
      (cycle : (G.restrictEdges (tightEdges G F θ₀ x₀)).Walk vertex vertex),
      0 < cycle.length → walkProd (fun edge => |F' edge.1 (1, 0)|) cycle < 1) :
    ∃ δr δl : V → ℝ,
      (∀ δ, ((firstOrderTransport G F').restrictEdges
        (tightEdges G F θ₀ x₀)).realMinMax isMax δ = δ ↔ δ = δr) ∧
      (∀ δ, ((firstOrderTransport G F').restrictEdges
        (tightEdges G F θ₀ x₀)).realMinMax (fun vertex => ¬isMax vertex) δ = δ ↔ δ = δl) ∧
      ∃ U ∈ 𝓝 x₀,
        (∀ᶠ θ in 𝓝 θ₀, (∀ v, xs θ v ≠ ⊤) ∧
          (parametricTransport G F θ).realMinMax isMax (fun v => (xs θ v).toReal) =
            (fun v => (xs θ v).toReal) ∧ (fun v => (xs θ v).toReal) ∈ U ∧
          ∀ y ∈ U, (parametricTransport G F θ).realMinMax isMax y = y →
            y = fun v => (xs θ v).toReal) ∧
        Tendsto (fun θ v => (xs θ v).toReal) (𝓝 θ₀) (𝓝 x₀) ∧
        ∀ v, HasRightGerm (fun θ => (xs θ v).toReal) θ₀ ![x₀ v, δr v] ∧
          HasLeftGerm (fun θ => (xs θ v).toReal) θ₀ ![x₀ v, δl v] := by
  have hcont0 : ∀ e, ContinuousAt (F e) (x₀ (G.source e), θ₀) := fun e =>
    hcont e _ ⟨hx₀ _, le_rfl⟩
  have hbridge : ∀ θ, (∀ e (a : ℝ), 0 ≤ a →
      (T θ).edgeMap e (ENNReal.ofReal a) = ENNReal.ofReal (F e (a, θ))) →
      ∀ y : V → ℝ, (∀ u, 0 ≤ y u) →
        (T θ).minMaxBellman isMax ⊥ ⊤ (fun v => ENNReal.ofReal (y v)) =
          fun v => ENNReal.ofReal ((parametricTransport G F θ).realMinMax isMax y v) :=
    fun θ hθ y hy => minMaxBellman_ofReal (fun e => hθ e _ (hy _)) hne
  have hreal : ∀ θ, (∀ e (a : ℝ), 0 ≤ a →
      (T θ).edgeMap e (ENNReal.ofReal a) = ENNReal.ofReal (F e (a, θ))) →
      (∀ e (a : ℝ), 0 ≤ a → 0 ≤ F e (a, θ)) → ∀ y : V → ℝ, (∀ u, 0 ≤ y u) →
        (T θ).minMaxBellman isMax ⊥ ⊤ (fun v => ENNReal.ofReal (y v)) =
          (fun v => ENNReal.ofReal (y v)) →
        (parametricTransport G F θ).realMinMax isMax y = y := fun θ hθ hθnn y hy hfixy => by
    funext v
    have h1 := congrFun ((hbridge θ hθ y hy).symm.trans hfixy) v
    exact (ENNReal.ofReal_eq_ofReal_iff
      (Transport.realMinMax_nonneg (fun e => hθnn e _ (hy _)) v) (hy v)).1 h1
  have hfixxs : ∀ θ, (T θ).minMaxBellman isMax ⊥ ⊤ (xs θ) = xs θ := fun θ => by
    rw [hxs θ]
    exact (minMaxBellmanOrderHom (hmono θ) isMax ⊥ ⊤).map_lfp
  have hfix : (parametricTransport G F θ₀).realMinMax isMax x₀ = x₀ :=
    hreal θ₀ hTR.self_of_nhds hFnn.self_of_nhds x₀ hx₀ (hxs₀ ▸ hfixxs θ₀)
  -- the local branch
  obtain ⟨δr, δl, hδr, hδl, U, hU, x, hx, hlim, hgerm⟩ :=
    exists_realMinMax_branch_of_walkProd_lt_one hfix hcont0 hstrict hcycle
  obtain ⟨μ, w, -, hμ, hgauge⟩ :=
    (MaxAffineTransport.exists_contractiveGauge_iff_cycleProduct_lt_one
      (G := G.restrictEdges (tightEdges G F θ₀ x₀)) _ fun _ => abs_nonneg _).2 hcycle
  have hw := hgauge.1
  -- pre-fixed points above the branch
  set η : ℝ → ℝ := fun θ => ∑ u, |x θ u - x₀ u| / w u with hη
  have hη0 : ∀ θ, 0 ≤ η θ := fun θ =>
    Finset.sum_nonneg fun u _ => div_nonneg (abs_nonneg _) (hw u).le
  have hηlim : Tendsto η (𝓝 θ₀) (𝓝 0) := by
    have : Tendsto η (𝓝 θ₀) (𝓝 (∑ u : V, |x₀ u - x₀ u| / w u)) :=
      tendsto_finsetSum _ fun u _ =>
        ((((continuous_apply u).tendsto _).comp hlim).sub_const (x₀ u)).abs.div_const (w u)
    simpa using this
  have hηge : ∀ θ u, |x θ u - x₀ u| ≤ η θ * w u := fun θ u => by
    have := Finset.single_le_sum (f := fun u => |x θ u - x₀ u| / w u)
      (fun u _ => div_nonneg (abs_nonneg _) (hw u).le) (Finset.mem_univ u)
    rwa [div_le_iff₀ (hw u)] at this
  set y : ℝ → V → ℝ := fun θ u => x θ u + η θ * w u with hy
  have hy0 : ∀ θ u, 0 ≤ y θ u := fun θ u => by
    have h1 := (abs_le.1 (hηge θ u)).1
    have h2 := hx₀ u
    simp only [hy]
    linarith
  have hsuper := eventually_realMinMax_add_mul_le hfix hcont0 hstrict hμ hgauge
    (hx.mono fun _ h => h.1) hlim (Eventually.of_forall hη0) hηlim
  have hYle : ∀ᶠ θ in 𝓝 θ₀, OrderHom.lfp (minMaxBellmanOrderHom (hmono θ) isMax ⊥ ⊤) ≤
      fun v => ENNReal.ofReal (y θ v) := by
    filter_upwards [hsuper, hTR] with θ hsθ hTRθ
    refine OrderHom.lfp_le _ ?_
    change (T θ).minMaxBellman isMax ⊥ ⊤ (fun v => ENNReal.ofReal (y θ v)) ≤ _
    rw [hbridge θ hTRθ (y θ) (hy0 θ)]
    exact fun v => ENNReal.ofReal_le_ofReal (hsθ v)
  have hYlim : Tendsto (fun θ v => ENNReal.ofReal (y θ v)) (𝓝 θ₀)
      (𝓝 (OrderHom.lfp (minMaxBellmanOrderHom (hmono θ₀) isMax ⊥ ⊤))) := by
    rw [← hxs θ₀, hxs₀]
    refine tendsto_pi_nhds.2 fun v => ?_
    have : Tendsto (fun θ => y θ v) (𝓝 θ₀) (𝓝 (x₀ v)) := by
      have := (((continuous_apply v).tendsto _).comp hlim).add (hηlim.mul_const (w v))
      simpa [hy] using this
    exact (ENNReal.continuous_ofReal.tendsto _).comp this
  -- joint continuity of the edge maps below the least fixed point at `θ₀`
  have hcontT : ∀ e, ∀ a ≤ OrderHom.lfp (minMaxBellmanOrderHom (hmono θ₀) isMax ⊥ ⊤)
      (G.source e), ContinuousAt (fun p : ℝ≥0∞ × ℝ => (T p.2).edgeMap e p.1) (a, θ₀) := by
    intro e a ha
    rw [← hxs θ₀, hxs₀] at ha
    have ha' : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ha
    have hr : a.toReal ∈ Icc 0 (x₀ (G.source e)) :=
      ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal (hx₀ _) ha⟩
    have hg : ContinuousAt (fun p : ℝ≥0∞ × ℝ => ENNReal.ofReal (F e (p.1.toReal, p.2)))
        (a, θ₀) :=
      ENNReal.continuous_ofReal.continuousAt.comp (ContinuousAt.comp
        (g := F e) (f := fun p : ℝ≥0∞ × ℝ => (p.1.toReal, p.2)) (hcont e _ hr)
        (ContinuousAt.prodMk (f := fun p : ℝ≥0∞ × ℝ => p.1.toReal) (g := fun p => p.2)
          (ContinuousAt.comp (g := ENNReal.toReal) (f := Prod.fst)
            (ENNReal.continuousAt_toReal ha') continuousAt_fst) continuousAt_snd))
    refine hg.congr ?_
    filter_upwards [(continuous_fst.tendsto (a, θ₀)).eventually (eventually_ne_nhds ha'),
      (continuous_snd.tendsto (a, θ₀)).eventually hTR] with p hp1 hp2
    rw [← hp2 e _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hp1]
  have htend := tendsto_lfp_minMaxBellman hmono isMax (lower := fun _ => ⊥) (upper := fun _ => ⊤)
    (fun _ => continuousAt_const) (fun _ => continuousAt_const) hcontT hYle hYlim
  simp only [← hxs] at htend
  rw [hxs₀] at htend
  -- finiteness, and the identification with the branch
  set Z : ℝ → V → ℝ := fun θ v => (xs θ v).toReal with hZ
  have hZlim : Tendsto Z (𝓝 θ₀) (𝓝 x₀) := by
    refine tendsto_pi_nhds.2 fun v => ?_
    have h2 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp (tendsto_pi_nhds.1 htend v)
    rwa [ENNReal.toReal_ofReal (hx₀ v)] at h2
  have hfin : ∀ᶠ θ in 𝓝 θ₀, ∀ v, xs θ v ≠ ⊤ := hYle.mono fun θ h v => by
    rw [hxs θ]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h v)
  have hZfix : ∀ᶠ θ in 𝓝 θ₀, (parametricTransport G F θ).realMinMax isMax (Z θ) = Z θ := by
    filter_upwards [hfin, hTR, hFnn] with θ hfinθ hTRθ hFnnθ
    have hLZ : xs θ = fun v => ENNReal.ofReal (Z θ v) :=
      funext fun v => (ENNReal.ofReal_toReal (hfinθ v)).symm
    exact hreal θ hTRθ hFnnθ (Z θ) (fun v => ENNReal.toReal_nonneg) (hLZ ▸ hfixxs θ)
  have hZx : ∀ᶠ θ in 𝓝 θ₀, Z θ = x θ := by
    filter_upwards [hx, hZfix, hZlim.eventually hU] with θ hxθ hZθ hZU
    exact hxθ.2.2 (Z θ) hZU hZθ
  refine ⟨δr, δl, hδr, hδl, U, hU, ?_, hZlim, fun v => ⟨?_, ?_⟩⟩
  · filter_upwards [hfin, hZfix, hZx, hx] with θ hfinθ hZθ hZxθ hxθ
    exact ⟨hfinθ, hZθ, show Z θ ∈ U from hZxθ ▸ hxθ.2.1,
      fun y hyU hyfix => (hxθ.2.2 y hyU hyfix).trans hZxθ.symm⟩
  · exact (hgerm v).1.congr ((hZx.filter_mono nhdsWithin_le_nhds).mono fun θ h =>
      congrFun h.symm v)
  · unfold HasLeftGerm
    exact (hgerm v).2.congr' ((hZx.filter_mono nhdsWithin_le_nhds).mono fun θ h => by
      change x θ v - _ = Z θ v - _
      rw [h]) EventuallyEq.rfl

/-- **The least fixed point is the local branch, max-only case.**  Under the hypotheses of
`Maths.exists_lfp_minMaxBellman_eq_branch` with every vertex maximizing, for the least fixed
points `xs θ` of the Bellman operators with lower data `⊥`: the first-order system has exactly
one solution `δr`, and with every vertex minimizing exactly one solution `δl`; for `θ` near `θ₀`
the real values of `xs θ` form the only fixed point of the real max operator in a neighborhood of
`x₀`; and they tend to `x₀` with right germ `(x₀ v, δr v)` and left germ `(x₀ v, δl v)`. -/
theorem exists_lfp_bellman_eq_branch [Fintype V] [Finite E]
    {T : ℝ → Transport G fun _ => ℝ≥0∞} (hmono : ∀ θ, (T θ).IsMonotone) {F : E → ℝ × ℝ → ℝ}
    {θ₀ : ℝ} {xs : ℝ → V → ℝ≥0∞} (hxs : ∀ θ, xs θ = OrderHom.lfp (bellmanOrderHom (hmono θ) ⊥))
    (hTR : ∀ᶠ θ in 𝓝 θ₀, ∀ edge (a : ℝ), 0 ≤ a →
      (T θ).edgeMap edge (ENNReal.ofReal a) = ENNReal.ofReal (F edge (a, θ)))
    (hFnn : ∀ᶠ θ in 𝓝 θ₀, ∀ edge (a : ℝ), 0 ≤ a → 0 ≤ F edge (a, θ))
    {x₀ : V → ℝ} (hx₀ : ∀ v, 0 ≤ x₀ v) (hxs₀ : xs θ₀ = fun v => ENNReal.ofReal (x₀ v))
    (hcont : ∀ edge, ∀ a ∈ Icc 0 (x₀ (G.source edge)), ContinuousAt (F edge) (a, θ₀))
    {F' : E → ℝ × ℝ →L[ℝ] ℝ} (hstrict : ∀ edge ∈ tightEdges G F θ₀ x₀,
      HasStrictFDerivAt (F edge) (F' edge) (x₀ (G.source edge), θ₀))
    (hcycle : ∀ (vertex : V)
      (cycle : (G.restrictEdges (tightEdges G F θ₀ x₀)).Walk vertex vertex),
      0 < cycle.length → walkProd (fun edge => |F' edge.1 (1, 0)|) cycle < 1) :
    ∃ δr δl : V → ℝ,
      (∀ δ, ((firstOrderTransport G F').restrictEdges
        (tightEdges G F θ₀ x₀)).realMinMax (fun _ => True) δ = δ ↔ δ = δr) ∧
      (∀ δ, ((firstOrderTransport G F').restrictEdges
        (tightEdges G F θ₀ x₀)).realMinMax (fun _ => False) δ = δ ↔ δ = δl) ∧
      ∃ U ∈ 𝓝 x₀,
        (∀ᶠ θ in 𝓝 θ₀, (∀ v, xs θ v ≠ ⊤) ∧
          (parametricTransport G F θ).realMinMax (fun _ => True) (fun v => (xs θ v).toReal) =
            (fun v => (xs θ v).toReal) ∧ (fun v => (xs θ v).toReal) ∈ U ∧
          ∀ y ∈ U, (parametricTransport G F θ).realMinMax (fun _ => True) y = y →
            y = fun v => (xs θ v).toReal) ∧
        Tendsto (fun θ v => (xs θ v).toReal) (𝓝 θ₀) (𝓝 x₀) ∧
        ∀ v, HasRightGerm (fun θ => (xs θ v).toReal) θ₀ ![x₀ v, δr v] ∧
          HasLeftGerm (fun θ => (xs θ v).toReal) θ₀ ![x₀ v, δl v] := by
  have hxs' : ∀ θ, xs θ =
      OrderHom.lfp (minMaxBellmanOrderHom (hmono θ) (fun _ => True) ⊥ ⊤) := fun θ => by
    rw [hxs θ, minMaxBellmanOrderHom_true]
  obtain ⟨δr, δl, h1, h2, rest⟩ := exists_lfp_minMaxBellman_eq_branch hmono hxs' hTR hFnn
    (fun _ hv => absurd trivial hv) hx₀ hxs₀ hcont hstrict hcycle
  refine ⟨δr, δl, h1, ?_, rest⟩
  simpa only [not_true_eq_false] using h2

/-- **The least fixed point has germs of every order.**  Under the hypotheses of
`Maths.exists_lfp_minMaxBellman_eq_branch`, with every map of an edge tight at `x₀` of class
`C^k` at `(x₀ (source e), θ₀)` for some `k ≥ 1` and the cycle condition stated with the partial
derivatives `∂ₓ F e (x₀ (source e), θ₀)`, the real values of the least fixed points `xs θ` have
right and left `k`-germs at every vertex.  Their coefficients are computed order by order: the
order-`m + 1` coefficient is the unique solution of the min-max system on the edges tight through
order `m`, with the players as given on the right, and on the left as given at even orders and
exchanged at odd ones. -/
theorem exists_lfp_minMaxBellman_higherOrderGerm [Fintype V] [Finite E] {isMax : V → Prop}
    {T : ℝ → Transport G fun _ => ℝ≥0∞} (hmono : ∀ θ, (T θ).IsMonotone) {F : E → ℝ × ℝ → ℝ}
    {θ₀ : ℝ} {xs : ℝ → V → ℝ≥0∞}
    (hxs : ∀ θ, xs θ = OrderHom.lfp (minMaxBellmanOrderHom (hmono θ) isMax ⊥ ⊤))
    (hTR : ∀ᶠ θ in 𝓝 θ₀, ∀ edge (a : ℝ), 0 ≤ a →
      (T θ).edgeMap edge (ENNReal.ofReal a) = ENNReal.ofReal (F edge (a, θ)))
    (hFnn : ∀ᶠ θ in 𝓝 θ₀, ∀ edge (a : ℝ), 0 ≤ a → 0 ≤ F edge (a, θ))
    (hne : ∀ vertex, ¬isMax vertex → Nonempty (IncomingAt (G := G) vertex))
    {x₀ : V → ℝ} (hx₀ : ∀ v, 0 ≤ x₀ v) (hxs₀ : xs θ₀ = fun v => ENNReal.ofReal (x₀ v))
    (hcont : ∀ edge, ∀ a ∈ Icc 0 (x₀ (G.source edge)), ContinuousAt (F edge) (a, θ₀))
    {k : ℕ} (hk : 1 ≤ k) (hreg : ∀ edge ∈ tightEdges G F θ₀ x₀,
      ContDiffAt ℝ k (F edge) (x₀ (G.source edge), θ₀))
    (hcycle : ∀ (vertex : V)
      (cycle : (G.restrictEdges (tightEdges G F θ₀ x₀)).Walk vertex vertex), 0 < cycle.length →
        walkProd (fun edge => |fderiv ℝ (F edge.1) (x₀ (G.source edge.1), θ₀) (1, 0)|) cycle < 1) :
    (∃ a : ℕ → V → ℝ, a 0 = x₀ ∧
      (∀ m < k, ∀ z : V → ℝ,
        ((higherOrderTransport G F θ₀ fun v (j : Fin (m + 1)) => a j v).restrictEdges
          (jetTightEdges G F θ₀ fun v (j : Fin (m + 1)) => a j v)).realMinMax isMax z = z ↔
          z = a (m + 1)) ∧
      ∀ v, HasRightGerm (fun θ => (xs θ v).toReal) θ₀ fun j : Fin (k + 1) => a j v) ∧
    ∃ a : ℕ → V → ℝ, a 0 = x₀ ∧
      (∀ m < k, ∀ z : V → ℝ,
        ((higherOrderTransport G F θ₀ fun v (j : Fin (m + 1)) => a j v).restrictEdges
          (jetTightEdges G F θ₀ fun v (j : Fin (m + 1)) => a j v)).realMinMax
            (if Even (m + 1) then isMax else fun vertex => ¬isMax vertex) z = z ↔
          z = a (m + 1)) ∧
      ∀ v, HasLeftGerm (fun θ => (xs θ v).toReal) θ₀ fun j : Fin (k + 1) => a j v := by
  have hstrict : ∀ edge ∈ tightEdges G F θ₀ x₀, HasStrictFDerivAt (F edge)
      (fderiv ℝ (F edge) (x₀ (G.source edge), θ₀)) (x₀ (G.source edge), θ₀) :=
    fun edge he => (hreg edge he).hasStrictFDerivAt_fderiv (by norm_cast; omega)
  obtain ⟨-, -, -, -, U, -, hfix, hlim, -⟩ := exists_lfp_minMaxBellman_eq_branch hmono hxs hTR
    hFnn hne hx₀ hxs₀ hcont hstrict hcycle
  have hfix' : ∀ᶠ θ in 𝓝 θ₀, (parametricTransport G F θ).realMinMax isMax
      (fun v => (xs θ v).toReal) = fun v => (xs θ v).toReal := hfix.mono fun _ h => h.2.1
  have hcont0 : ∀ edge, ContinuousAt (F edge) (x₀ (G.source edge), θ₀) := fun edge =>
    hcont edge _ ⟨hx₀ _, le_rfl⟩
  exact ⟨exists_hasRightGerm_higherOrder_of_walkProd_lt_one k hcont0 hreg hcycle
      (hfix'.filter_mono nhdsWithin_le_nhds) (hlim.mono_left nhdsWithin_le_nhds),
    exists_hasLeftGerm_higherOrder_of_walkProd_lt_one k hcont0 hreg hcycle
      (hfix'.filter_mono nhdsWithin_le_nhds) (hlim.mono_left nhdsWithin_le_nhds)⟩

end Real

end Maths
