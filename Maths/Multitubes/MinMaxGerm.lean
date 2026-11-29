/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.MaxAffine.ContractiveGauge
public import Maths.Multitubes.MinMaxBellman
public import Maths.Multitubes.ParametricGerm
public import Maths.Recursion.OneSidedGerm

import Mathlib.Topology.MetricSpace.Contracting

/-!
# First-order germs of min-max fixed points

Let every edge `e` of a finite directed multigraph carry a real map `F e : ℝ × ℝ → ℝ`, read as
`x ↦ F e (x, θ)` depending on a parameter `θ` (`Maths.parametricTransport`), and split the
vertices into maximizing and minimizing vertices.  The *real min-max operator*
(`Maths.Transport.realMinMax`) takes at a maximizing vertex the largest, and at a minimizing
vertex the smallest, value transported into it along its incoming edges.  Lower data, upper
data, the bottom value and every other constant option are edges whose maps do not depend on
the state, for instance loops.

**Contraction.**  Let the edge maps be Lipschitz with constants `L e`, and let `w` be a
contractive gauge for them with rate `μ < 1`
(`Maths.MaxAffineTransport.IsContractiveGauge`: `w > 0` and
`L e * w (source e) ≤ μ * w (target e)`).  Then the real min-max operator is a `μ`-contraction
for the weighted norm `max_v |z v| / w v`, whatever the players
(`Maths.Transport.abs_realMinMax_sub_realMinMax_le`), so it has exactly one fixed point
(`Maths.Transport.existsUnique_realMinMax_eq`).  For a min-max affine system, with edge maps
`z ↦ shift e + slope e * z` (`Maths.affineTransport`), a gauge for the absolute slopes exists
exactly when every nonempty closed walk has product of absolute slopes below one
(`Maths.MaxAffineTransport.exists_contractiveGauge_iff_cycleProduct_lt_one`), and the system
then has exactly one solution
(`Maths.existsUnique_realMinMax_affineTransport_eq_of_walkProd_lt_one`).

**First-order germs.**  Let `x₀` be a fixed point at `θ₀`.  Its *tight edges*
(`Maths.tightEdges`) carry `x₀ (source e)` to `x₀ (target e)`.  Let `F' e` be the derivative of
`F e` at `(x₀ (source e), θ₀)`, with *slope* `F' e (1, 0)`.  The *first-order system* is the
min-max affine system on the tight edges with edge maps `z ↦ F' e (z, 1)`
(`Maths.firstOrderTransport`).  Under the *cycle condition*, that every nonempty closed walk of
tight edges has product of absolute slopes below one, the first-order system has exactly one
solution `δ` (`Maths.existsUnique_firstOrder_eq_of_walkProd_lt_one`), and every family `x θ` of
fixed points at `θ > θ₀` tending to `x₀` as `θ` decreases to `θ₀` satisfies
`x θ = x₀ + (θ - θ₀) δ + o(θ - θ₀)` (`Maths.hasRightGerm_of_realMinMax_eq_of_tendsto`,
`Maths.existsUnique_hasRightGerm_of_realMinMax_eq`).  On the left the same holds with the
players exchanged in the first-order system (`Maths.hasLeftGerm_of_realMinMax_eq_of_tendsto`),
because the reflection `θ ↦ 2 θ₀ - θ` changes the sign of the first coefficient.

The proof is a contraction estimate.  Near `(x₀, θ₀)` an edge that is not tight loses to a tight
edge into the same vertex (`Maths.eventually_realMinMax_eq_restrictEdges`).  The deviation
`d = x θ - x₀ - (θ - θ₀) δ` then satisfies `|d v| ≤ (μ + ε) * C * w v + o(θ - θ₀)` whenever
`|d u| ≤ C * w u` at every vertex, by the first-order expansion of each tight edge map and
because joins and meets are `1`-Lipschitz, and this forces `d = o(θ - θ₀)`.  Monotonicity of the
edge maps is not used; the edges that are not tight need only be continuous at
`(x₀ (source e), θ₀)`, and the tight ones differentiable there.

**The local branch.**  If the tight edge maps are strictly differentiable at
`(x₀ (source e), θ₀)`, then for `θ` near `θ₀` the operator has exactly one fixed point within
`r * w` of `x₀`, and every family of such fixed points tends to `x₀`
(`Maths.exists_existsUnique_realMinMax_eq_near`).  This yields a family of fixed points through
`x₀` with both one-sided germs (`Maths.exists_realMinMax_branch`,
`Maths.exists_realMinMax_branch_of_walkProd_lt_one`), and every family of fixed points that
stays in the neighborhood agrees with it near `θ₀`.

**Bellman operators.**  On extended-real fibers, the min-max Bellman operator with lower data
`⊥` and upper data `⊤` sends a real family to the real min-max operator
(`Maths.Transport.minMaxBellman_coe`).  On `[0, ∞]`, the Bellman operator with real lower data
sends a real family to the cast of the maximum of the lower data and the incoming join
(`Maths.Transport.bellman_ofReal`).

## Main definitions

* `Maths.Transport.realMinMax`: the real min-max operator of a transport with real fibers.
* `Maths.affineTransport`: the transport with affine edge maps.
* `Maths.tightEdges`: the edges tight at a family.
* `Maths.firstOrderTransport`: the edge maps `z ↦ F' e (z, 1)` of the first-order system.

## Main results

* `Maths.Transport.abs_realMinMax_sub_realMinMax_le`: under a contractive gauge the real min-max
  operator is a contraction for the weighted norm.
* `Maths.Transport.existsUnique_realMinMax_eq`: it then has exactly one fixed point.
* `Maths.existsUnique_realMinMax_affineTransport_eq`,
  `Maths.existsUnique_realMinMax_affineTransport_eq_of_walkProd_lt_one`: contracting min-max
  affine systems have exactly one solution.
* `Maths.existsUnique_firstOrder_eq`, `Maths.existsUnique_firstOrder_eq_of_walkProd_lt_one`:
  unique solvability of the first-order system.
* `Maths.eventually_realMinMax_eq_restrictEdges`: near a fixed point only tight edges matter.
* `Maths.hasRightGerm_of_realMinMax_eq_of_tendsto`,
  `Maths.hasLeftGerm_of_realMinMax_eq_of_tendsto`: first-order one-sided germs of a converging
  family of fixed points.
* `Maths.existsUnique_hasRightGerm_of_realMinMax_eq`,
  `Maths.existsUnique_hasLeftGerm_of_realMinMax_eq`: the same under the cycle condition.
* `Maths.exists_existsUnique_realMinMax_eq_near`: local existence, uniqueness and continuity of
  fixed points.
* `Maths.exists_realMinMax_branch`, `Maths.exists_realMinMax_branch_of_walkProd_lt_one`: the
  implicit function theorem for min-max fixed points, with first-order germs.
* `Maths.Transport.minMaxBellman_coe`, `Maths.Transport.minMaxBellman_coe_eq_iff`,
  `Maths.Transport.bellman_ofReal`: the min-max Bellman operator and the Bellman operator on real
  families.

## Implementation notes

The empty join and the empty meet of real numbers are `0`, so a vertex without incoming edges
takes the value `0`; no statement needs every vertex to have an incoming edge, except the
bridge to extended-real fibers, where the empty join is `⊥`.  The weighted norm is never formed:
statements bound `|z v|` by `C * w v` at every vertex.  The unique fixed points come from the
contraction principle for the sup metric on `V → ℝ`, after the change of variables `z ↦ z / w`.

## TODO

* Higher-order one-sided germs: the order-`m` coefficient solves the min-max affine system over
  the options tight through order `m - 1`, with shifts from the jet transports
  (`Maths.jetTransport`), and with the players exchanged at odd orders on the left.

## References

* S. Scholtes, *Introduction to Piecewise Differentiable Equations*, Springer, 2012.

## Tags

implicit function theorem, nonsmooth implicit function, directional derivative, sensitivity,
min-max function, deterministic discounted game, contraction, weighted sup norm, Banach fixed
point theorem, Danskin's theorem
-/

@[expose] public section

noncomputable section

open Filter Topology Asymptotics Set

namespace Maths

variable {V E : Type*} {G : EdgeGraph V E}

/-! ### Joins and meets of finite real families -/

section FiniteFamily

variable {ι κ : Type*}

/-- Termwise close finite real families have close joins. -/
private theorem abs_ciSup_sub_ciSup_le [Finite ι] {a b : ι → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, |a i - b i| ≤ C) : |(⨆ i, a i) - ⨆ i, b i| ≤ C := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simpa [Real.iSup_of_isEmpty] using hC
  · refine abs_sub_le_iff.2 ⟨?_, ?_⟩
    · refine sub_le_iff_le_add.2 (ciSup_le fun i => ?_)
      have := le_ciSup (Finite.bddAbove_range b) i
      linarith [(abs_sub_le_iff.1 (h i)).1]
    · refine sub_le_iff_le_add.2 (ciSup_le fun i => ?_)
      have := le_ciSup (Finite.bddAbove_range a) i
      linarith [(abs_sub_le_iff.1 (h i)).2]

/-- Termwise close finite real families have close meets. -/
private theorem abs_ciInf_sub_ciInf_le [Finite ι] {a b : ι → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, |a i - b i| ≤ C) : |(⨅ i, a i) - ⨅ i, b i| ≤ C := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simpa [Real.iInf_of_isEmpty] using hC
  · have hlo : (⨅ i, a i) - C ≤ ⨅ i, b i := le_ciInf fun i => by
      have := ciInf_le (Finite.bddBelow_range a) i
      linarith [(abs_sub_le_iff.1 (h i)).1]
    have hhi : (⨅ i, b i) - C ≤ ⨅ i, a i := le_ciInf fun i => by
      have := ciInf_le (Finite.bddBelow_range b) i
      linarith [(abs_sub_le_iff.1 (h i)).2]
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- A finite join is unchanged by restricting to a subfamily dominating every term. -/
private theorem ciSup_eq_ciSup_comp [Finite ι] [Finite κ] {a : ι → ℝ} {g : κ → ι}
    (h : ∀ i, ∃ k, a i ≤ a (g k)) : ⨆ i, a i = ⨆ k, a (g k) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : IsEmpty κ := ⟨fun k => isEmptyElim (g k)⟩
    simp
  · have : Nonempty κ := ⟨(h (Classical.arbitrary ι)).choose⟩
    refine le_antisymm (ciSup_le fun i => ?_) (ciSup_le fun k => ?_)
    · obtain ⟨k, hk⟩ := h i
      exact hk.trans (le_ciSup (f := fun k => a (g k)) (Finite.bddAbove_range _) k)
    · exact le_ciSup (Finite.bddAbove_range a) (g k)

/-- A finite meet is unchanged by restricting to a subfamily lying below every term. -/
private theorem ciInf_eq_ciInf_comp [Finite ι] [Finite κ] {a : ι → ℝ} {g : κ → ι}
    (h : ∀ i, ∃ k, a (g k) ≤ a i) : ⨅ i, a i = ⨅ k, a (g k) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : IsEmpty κ := ⟨fun k => isEmptyElim (g k)⟩
    simp
  · have : Nonempty κ := ⟨(h (Classical.arbitrary ι)).choose⟩
    refine le_antisymm (le_ciInf fun k => ?_) (le_ciInf fun i => ?_)
    · exact ciInf_le (Finite.bddBelow_range a) (g k)
    · obtain ⟨k, hk⟩ := h i
      exact (ciInf_le (f := fun k => a (g k)) (Finite.bddBelow_range _) k).trans hk

/-- A nondecreasing affine map commutes with a nonempty finite join. -/
private theorem ciSup_const_add_mul [Finite ι] [Nonempty ι] (a : ι → ℝ) (c : ℝ) {t : ℝ}
    (ht : 0 ≤ t) : ⨆ i, (c + t * a i) = c + t * ⨆ i, a i :=
  ((Monotone.map_ciSup_of_continuousAt (f := fun y => c + t * y)
    (continuous_const.add (continuous_const.mul continuous_id)).continuousAt
    (fun _ _ h => by dsimp only; gcongr)
    (Finite.bddAbove_range a))).symm

/-- A nondecreasing affine map commutes with a nonempty finite meet. -/
private theorem ciInf_const_add_mul [Finite ι] [Nonempty ι] (a : ι → ℝ) (c : ℝ) {t : ℝ}
    (ht : 0 ≤ t) : ⨅ i, (c + t * a i) = c + t * ⨅ i, a i :=
  ((Monotone.map_ciInf_of_continuousAt (f := fun y => c + t * y)
    (continuous_const.add (continuous_const.mul continuous_id)).continuousAt
    (fun _ _ h => by dsimp only; gcongr)
    (Finite.bddBelow_range a))).symm

/-- Negation turns a finite meet into a finite join. -/
private theorem ciSup_neg [Finite ι] (a : ι → ℝ) : ⨆ i, -a i = -⨅ i, a i := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · exact ((Antitone.map_ciInf_of_continuousAt (f := fun y : ℝ => -y)
      continuous_neg.continuousAt (fun _ _ h => neg_le_neg h) (Finite.bddBelow_range a))).symm

/-- Negation turns a finite join into a finite meet. -/
private theorem ciInf_neg [Finite ι] (a : ι → ℝ) : ⨅ i, -a i = -⨆ i, a i := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · exact ((Antitone.map_ciSup_of_continuousAt (f := fun y : ℝ => -y)
      continuous_neg.continuousAt (fun _ _ h => neg_le_neg h) (Finite.bddAbove_range a))).symm

/-- **Bound propagation.**  If every weighted bound `|d u| ≤ C * w u` improves to
`|d v| ≤ (μ * C + K) * w v`, with `μ < 1`, then `|d v| ≤ K / (1 - μ) * w v`. -/
private theorem abs_le_div_of_bound_imp [Finite V] {d w : V → ℝ} (hw : ∀ v, 0 < w v)
    {μ K : ℝ} (hμ : μ < 1)
    (h : ∀ C, 0 ≤ C → (∀ u, |d u| ≤ C * w u) → ∀ v, |d v| ≤ (μ * C + K) * w v) (v : V) :
    |d v| ≤ K / (1 - μ) * w v := by
  have : Nonempty V := ⟨v⟩
  have hbdd := Finite.bddAbove_range fun u => |d u| / w u
  have hle : ∀ u, |d u| ≤ (⨆ u, |d u| / w u) * w u :=
    fun u => (div_le_iff₀ (hw u)).1 (le_ciSup hbdd u)
  have hB0 : 0 ≤ ⨆ u, |d u| / w u :=
    (div_nonneg (abs_nonneg _) (hw v).le).trans (le_ciSup hbdd v)
  have hstep := h _ hB0 hle
  have hBle : (⨆ u, |d u| / w u) ≤ μ * (⨆ u, |d u| / w u) + K :=
    ciSup_le fun u => (div_le_iff₀ (hw u)).2 (hstep u)
  have hB : (⨆ u, |d u| / w u) ≤ K / (1 - μ) := by
    rw [le_div_iff₀ (sub_pos.2 hμ)]
    linarith
  exact (hle v).trans (mul_le_mul_of_nonneg_right hB (hw v).le)

end FiniteFamily

/-- A contractive gauge for a rate stays one for any larger rate. -/
private theorem isContractiveGauge_max_zero {H : EdgeGraph V E} {slope : E → ℝ} {μ : ℝ}
    {w : V → ℝ} (hgauge : MaxAffineTransport.IsContractiveGauge (G := H) slope μ w) :
    MaxAffineTransport.IsContractiveGauge (G := H) slope (max μ 0) w :=
  ⟨hgauge.1, fun edge =>
    (hgauge.2 edge).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hgauge.1 _).le)⟩

/-! ### The real min-max operator -/

namespace Transport

section RealMinMax

variable {isMax : V → Prop}

variable (T : Transport G fun _ => ℝ) in
open scoped Classical in
/-- The real min-max operator of a transport with real fibers: at a maximizing vertex the join,
and at a minimizing vertex the meet, of the values transported into it along its incoming
edges.  A vertex without incoming edges takes the value `0`, the real join and meet of the
empty family. -/
def realMinMax (isMax : V → Prop) (family : V → ℝ) (vertex : V) : ℝ :=
  if isMax vertex then
    ⨆ edge : IncomingAt (G := G) vertex, (T.edgeMap edge.1 (family (G.source edge.1)) : ℝ)
  else ⨅ edge : IncomingAt (G := G) vertex, (T.edgeMap edge.1 (family (G.source edge.1)) : ℝ)

variable {T T' : Transport G fun _ => ℝ}

/-- At a maximizing vertex the real min-max operator is the incoming join. -/
theorem realMinMax_of_isMax {vertex : V} (hvertex : isMax vertex) (family : V → ℝ) :
    T.realMinMax isMax family vertex =
      ⨆ edge : IncomingAt (G := G) vertex, (T.edgeMap edge.1 (family (G.source edge.1)) : ℝ) := by
  simp [realMinMax, hvertex]

/-- At a minimizing vertex the real min-max operator is the incoming meet. -/
theorem realMinMax_of_not_isMax {vertex : V} (hvertex : ¬isMax vertex) (family : V → ℝ) :
    T.realMinMax isMax family vertex =
      ⨅ edge : IncomingAt (G := G) vertex, (T.edgeMap edge.1 (family (G.source edge.1)) : ℝ) := by
  simp [realMinMax, hvertex]

/-- A vertex without incoming edges takes the value `0`. -/
theorem realMinMax_of_isEmpty {vertex : V} [IsEmpty (IncomingAt (G := G) vertex)]
    (family : V → ℝ) : T.realMinMax isMax family vertex = 0 := by
  by_cases hvertex : isMax vertex
  · simp [realMinMax_of_isMax hvertex]
  · simp [realMinMax_of_not_isMax hvertex]

/-- At a vertex with an incoming edge, some incoming edge attains the real min-max operator. -/
theorem exists_edgeMap_eq_realMinMax [Finite E] {vertex : V}
    [Nonempty (IncomingAt (G := G) vertex)] (family : V → ℝ) :
    ∃ edge : IncomingAt (G := G) vertex,
      T.edgeMap edge.1 (family (G.source edge.1)) = T.realMinMax isMax family vertex := by
  by_cases hvertex : isMax vertex
  · rw [realMinMax_of_isMax hvertex]
    exact exists_eq_ciSup_of_finite
  · rw [realMinMax_of_not_isMax hvertex]
    exact exists_eq_ciInf_of_finite

/-- **Lipschitz bound.**  If the values transported into a vertex by two transports differ
termwise by at most `C`, so do their real min-max operators there. -/
theorem abs_realMinMax_sub_le [Finite E] {family other : V → ℝ} {vertex : V} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ edge : IncomingAt (G := G) vertex,
      |T.edgeMap edge.1 (family (G.source edge.1)) -
        T'.edgeMap edge.1 (other (G.source edge.1))| ≤ C) :
    |T.realMinMax isMax family vertex - T'.realMinMax isMax other vertex| ≤ C := by
  by_cases hvertex : isMax vertex
  · rw [realMinMax_of_isMax hvertex, realMinMax_of_isMax hvertex]
    exact abs_ciSup_sub_ciSup_le hC h
  · rw [realMinMax_of_not_isMax hvertex, realMinMax_of_not_isMax hvertex]
    exact abs_ciInf_sub_ciInf_le hC h

/-- The Lipschitz bound against a nondecreasing affine image of a real min-max operator, at a
vertex with an incoming edge. -/
theorem abs_realMinMax_sub_const_add_mul_le [Finite E] {family other : V → ℝ} {vertex : V}
    [Nonempty (IncomingAt (G := G) vertex)] {c t C : ℝ} (ht : 0 ≤ t) (hC : 0 ≤ C)
    (h : ∀ edge : IncomingAt (G := G) vertex,
      |T.edgeMap edge.1 (family (G.source edge.1)) -
        (c + t * T'.edgeMap edge.1 (other (G.source edge.1)))| ≤ C) :
    |T.realMinMax isMax family vertex - (c + t * T'.realMinMax isMax other vertex)| ≤ C := by
  by_cases hvertex : isMax vertex
  · rw [realMinMax_of_isMax hvertex, realMinMax_of_isMax hvertex,
      ← ciSup_const_add_mul _ c ht]
    exact abs_ciSup_sub_ciSup_le hC h
  · rw [realMinMax_of_not_isMax hvertex, realMinMax_of_not_isMax hvertex,
      ← ciInf_const_add_mul _ c ht]
    exact abs_ciInf_sub_ciInf_le hC h

/-- If `T' e (-a) = -T e a` for every edge `e` and real `a`, the real min-max operator of `T'` at
`-x` is the negative of that of `T` at `x` with the players exchanged. -/
theorem realMinMax_neg [Finite E] (h : ∀ edge a, T'.edgeMap edge (-a) = -T.edgeMap edge a)
    (family : V → ℝ) (vertex : V) :
    T'.realMinMax isMax (-family) vertex =
      -T.realMinMax (fun vertex => ¬isMax vertex) family vertex := by
  by_cases hvertex : isMax vertex
  · rw [realMinMax_of_isMax hvertex,
      realMinMax_of_not_isMax (isMax := fun v => ¬isMax v) (not_not_intro hvertex), ← ciSup_neg]
    simp only [Pi.neg_apply, h]
  · rw [realMinMax_of_not_isMax hvertex, realMinMax_of_isMax (isMax := fun v => ¬isMax v) hvertex,
      ← ciInf_neg]
    simp only [Pi.neg_apply, h]

/-! ### Contractive gauges and unique fixed points -/

/-- **Gauge contraction.**  Let the edge maps be Lipschitz with constants `L e` admitting a
contractive gauge `w` with rate `μ`.  If two families differ by at most `C * w u` at every
vertex `u`, their images under the real min-max operator differ by at most `μ * C * w v` at
every vertex `v`: the operator is a `μ`-contraction for the norm `‖z‖ = max_v |z v| / w v`. -/
theorem abs_realMinMax_sub_realMinMax_le [Finite E] {L : E → ℝ}
    (hL : ∀ edge a b, |T.edgeMap edge a - T.edgeMap edge b| ≤ L edge * |a - b|)
    (hL0 : ∀ edge, 0 ≤ L edge) {μ : ℝ} (hμ : 0 ≤ μ) {w : V → ℝ}
    (hgauge : MaxAffineTransport.IsContractiveGauge (G := G) L μ w) {family other : V → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ u, |family u - other u| ≤ C * w u) (vertex : V) :
    |T.realMinMax isMax family vertex - T.realMinMax isMax other vertex| ≤
      μ * C * w vertex := by
  have hw := hgauge.1 vertex
  refine abs_realMinMax_sub_le (by positivity) fun edge => ?_
  calc _ ≤ L edge.1 * |family (G.source edge.1) - other (G.source edge.1)| := hL _ _ _
    _ ≤ L edge.1 * (C * w (G.source edge.1)) := mul_le_mul_of_nonneg_left (hbound _) (hL0 _)
    _ = C * (L edge.1 * w (G.source edge.1)) := by ring
    _ ≤ C * (μ * w (G.target edge.1)) := mul_le_mul_of_nonneg_left (hgauge.2 _) hC
    _ = μ * C * w vertex := by rw [edge.2]; ring

/-- **Unique fixed point.**  If the edge maps are Lipschitz with constants admitting a
contractive gauge with rate `μ < 1`, the real min-max operator has exactly one fixed point, for
every assignment of players. -/
theorem existsUnique_realMinMax_eq [Fintype V] [Finite E] {L : E → ℝ}
    (hL : ∀ edge a b, |T.edgeMap edge a - T.edgeMap edge b| ≤ L edge * |a - b|)
    (hL0 : ∀ edge, 0 ≤ L edge) {μ : ℝ} (hμ : μ < 1) {w : V → ℝ}
    (hgauge : MaxAffineTransport.IsContractiveGauge (G := G) L μ w) (isMax : V → Prop) :
    ∃! family : V → ℝ, T.realMinMax isMax family = family := by
  replace hgauge := isContractiveGauge_max_zero hgauge
  have hμ0 : 0 ≤ max μ 0 := le_max_right μ 0
  replace hμ : max μ 0 < 1 := max_lt hμ zero_lt_one
  set μ := max μ 0
  have hw := hgauge.1
  set Ψ : (V → ℝ) → V → ℝ := fun z v => T.realMinMax isMax (fun u => w u * z u) v / w v
  have hlip : LipschitzWith μ.toNNReal Ψ := LipschitzWith.of_dist_le_mul fun z z' => by
    rw [Real.coe_toNNReal μ hμ0]
    refine (dist_pi_le_iff (mul_nonneg hμ0 dist_nonneg)).2 fun v => ?_
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos (hw v), div_le_iff₀ (hw v)]
    refine abs_realMinMax_sub_realMinMax_le hL hL0 hμ0 hgauge dist_nonneg (fun u => ?_) v
    rw [← mul_sub, abs_mul, abs_of_pos (hw u), mul_comm]
    exact mul_le_mul_of_nonneg_right (by simpa [Real.dist_eq] using dist_le_pi_dist z z' u)
      (hw u).le
  have hcontr : ContractingWith μ.toNNReal Ψ := ⟨Real.toNNReal_lt_one.2 hμ, hlip⟩
  have hz := ContractingWith.fixedPoint_isFixedPt (f := Ψ) hcontr
  set z := ContractingWith.fixedPoint Ψ hcontr
  refine ⟨fun u => w u * z u, funext fun v => ?_, fun y hy => funext fun v => ?_⟩
  · have hv := congrFun hz v
    simp only [Ψ] at hv
    rw [div_eq_iff (hw v).ne'] at hv
    rw [hv, mul_comm]
  · have hd := abs_le_div_of_bound_imp hw hμ (d := fun u => y u - w u * z u) (K := 0)
      (fun C hC hbound v => ?_) v
    · simpa [sub_eq_zero] using hd
    · have hfix : T.realMinMax isMax (fun u => w u * z u) v = w v * z v := by
        have hv := congrFun hz v
        simp only [Ψ] at hv
        rw [div_eq_iff (hw v).ne'] at hv
        rw [hv, mul_comm]
      have := abs_realMinMax_sub_realMinMax_le (isMax := isMax) hL hL0 hμ0 hgauge hC hbound v
      rw [congrFun hy v, hfix] at this
      simpa using this

end RealMinMax

/-! ### Bellman operators on extended fibers -/

section Extended

variable [Finite E] {T : Transport G fun _ => EReal} {R : Transport G fun _ => ℝ}

/-- **Bridge to the min-max Bellman operator.**  Let a transport with extended-real fibers
agree on real values with a transport with real fibers.  When every vertex has an incoming edge,
the min-max Bellman operator with lower data `⊥` and upper data `⊤` sends a real family to the
real min-max operator of the real transport. -/
theorem minMaxBellman_coe
    (hTR : ∀ edge (a : ℝ), T.edgeMap edge (a : EReal) = (R.edgeMap edge a : EReal))
    (hne : ∀ vertex, Nonempty (IncomingAt (G := G) vertex)) (isMax : V → Prop)
    (family : V → ℝ) :
    T.minMaxBellman isMax ⊥ ⊤ (fun vertex => (family vertex : EReal)) =
      fun vertex => (R.realMinMax isMax family vertex : EReal) := by
  funext vertex
  have := hne vertex
  have hmono : Monotone fun a : ℝ => (a : EReal) := fun _ _ h => EReal.coe_le_coe_iff.2 h
  by_cases hvertex : isMax vertex
  · rw [minMaxBellman_of_isMax hvertex, realMinMax_of_isMax hvertex]
    simp only [bellman, Pi.sup_apply, Pi.bot_apply, bot_sup_eq, incomingSup, fiberCast_const,
      hTR]
    exact (Monotone.map_ciSup_of_continuousAt continuous_coe_real_ereal.continuousAt hmono
      (Finite.bddAbove_range _)).symm
  · rw [minMaxBellman_of_not_isMax hvertex, realMinMax_of_not_isMax hvertex]
    simp only [Pi.top_apply, top_inf_eq, incomingInf, fiberCast_const, hTR]
    exact (Monotone.map_ciInf_of_continuousAt continuous_coe_real_ereal.continuousAt hmono
      (Finite.bddBelow_range _)).symm

/-- Under the hypotheses of `Maths.Transport.minMaxBellman_coe`, a real family is a fixed point of
the real min-max operator exactly when its cast is a fixed point of the min-max Bellman
operator with lower data `⊥` and upper data `⊤`. -/
theorem minMaxBellman_coe_eq_iff
    (hTR : ∀ edge (a : ℝ), T.edgeMap edge (a : EReal) = (R.edgeMap edge a : EReal))
    (hne : ∀ vertex, Nonempty (IncomingAt (G := G) vertex)) (isMax : V → Prop)
    (family : V → ℝ) :
    T.minMaxBellman isMax ⊥ ⊤ (fun vertex => (family vertex : EReal)) =
        (fun vertex => (family vertex : EReal)) ↔ R.realMinMax isMax family = family := by
  rw [minMaxBellman_coe hTR hne]
  constructor
  · intro h
    funext vertex
    exact EReal.coe_eq_coe_iff.1 (congrFun h vertex)
  · intro h
    rw [h]

/-- **Bridge to the Bellman operator on `[0, ∞]`.**  Let a transport with fibers `ℝ≥0∞` agree
with a transport with real fibers at the values of a real family.  Then the Bellman operator
with lower data `ENNReal.ofReal ∘ lower` sends `ENNReal.ofReal ∘ family` to the cast of the
maximum of the lower data and the real incoming join: lower data act as one more option at
every vertex, and the empty join is `0`. -/
theorem bellman_ofReal {T : Transport G fun _ => ENNReal} {family : V → ℝ}
    (hTR : ∀ edge, T.edgeMap edge (ENNReal.ofReal (family (G.source edge))) =
      ENNReal.ofReal (R.edgeMap edge (family (G.source edge))))
    (lower : V → ℝ) :
    T.bellman (fun vertex => ENNReal.ofReal (lower vertex))
        (fun vertex => ENNReal.ofReal (family vertex)) =
      fun vertex => ENNReal.ofReal (max (lower vertex)
        (R.realMinMax (fun _ => True) family vertex)) := by
  funext vertex
  rw [realMinMax_of_isMax trivial, ENNReal.ofReal_max]
  simp only [bellman, Pi.sup_apply, incomingSup, fiberCast_const, hTR]
  congr 1
  rcases isEmpty_or_nonempty (IncomingAt (G := G) vertex) with h | h
  · simp
  · exact (Monotone.map_ciSup_of_continuousAt ENNReal.continuous_ofReal.continuousAt
      ENNReal.ofReal_mono (Finite.bddAbove_range _)).symm

end Extended

end Transport

open Transport

variable (G) in
/-- The transport with affine edge maps `z ↦ shift e + slope e * z`. -/
def affineTransport (shift slope : E → ℝ) : Transport G fun _ => ℝ where
  edgeMap edge z := shift edge + slope edge * z

/-- **Contracting min-max affine systems.**  If the absolute slopes admit a contractive gauge
with rate `μ < 1`, the min-max affine system `z v = opt_e (shift e + slope e * z (source e))`,
with `opt` the join at maximizing and the meet at minimizing vertices, has exactly one
solution. -/
theorem existsUnique_realMinMax_affineTransport_eq [Fintype V] [Finite E]
    (shift slope : E → ℝ) {μ : ℝ} (hμ : μ < 1) {w : V → ℝ}
    (hgauge : MaxAffineTransport.IsContractiveGauge (G := G) (fun edge => |slope edge|) μ w)
    (isMax : V → Prop) :
    ∃! family : V → ℝ, (affineTransport G shift slope).realMinMax isMax family = family :=
  existsUnique_realMinMax_eq (L := fun edge => |slope edge|)
    (fun edge a b => by simp [affineTransport, ← mul_sub, abs_mul])
    (fun _ => abs_nonneg _) hμ hgauge isMax

/-- **Contracting min-max affine systems under the cycle condition.**  If every nonempty closed
walk has product of absolute slopes below one, the min-max affine system has exactly one
solution, for every assignment of players. -/
theorem existsUnique_realMinMax_affineTransport_eq_of_walkProd_lt_one [Fintype V] [Finite E]
    (shift slope : E → ℝ)
    (hcycle : ∀ (vertex : V) (cycle : G.Walk vertex vertex),
      0 < cycle.length → walkProd (fun edge => |slope edge|) cycle < 1)
    (isMax : V → Prop) :
    ∃! family : V → ℝ, (affineTransport G shift slope).realMinMax isMax family = family := by
  obtain ⟨μ, w, -, hμ, hgauge⟩ :=
    (MaxAffineTransport.exists_contractiveGauge_iff_cycleProduct_lt_one (G := G) _
      fun _ => abs_nonneg _).2 hcycle
  exact existsUnique_realMinMax_affineTransport_eq shift slope hμ hgauge isMax

/-! ### Tight edges and the first-order system -/

variable (G) in
/-- The edges tight at a family `x₀` for the edge maps `x ↦ F e (x, θ₀)`. -/
def tightEdges (F : E → ℝ × ℝ → ℝ) (θ₀ : ℝ) (x₀ : V → ℝ) : Set E :=
  {edge | (parametricTransport G F θ₀).IsTightAt x₀ edge}

/-- An edge is tight when its map carries the source value to the target value. -/
theorem mem_tightEdges {F : E → ℝ × ℝ → ℝ} {θ₀ : ℝ} {x₀ : V → ℝ} {edge : E} :
    edge ∈ tightEdges G F θ₀ x₀ ↔ F edge (x₀ (G.source edge), θ₀) = x₀ (G.target edge) :=
  Iff.rfl

variable (G) in
/-- The first-order transport of derivatives `F' e : ℝ × ℝ →L[ℝ] ℝ`, with edge maps
`z ↦ F' e (z, 1)`.  At order one the jet transport of an edge map sends a right germ
`(c₀, c₁)` to `(F e (c₀, θ₀), F' e (c₁, 1))` (`Maths.HasRightGerm.comp_hasFDerivAt`). -/
def firstOrderTransport (F' : E → ℝ × ℝ →L[ℝ] ℝ) : Transport G fun _ => ℝ where
  edgeMap edge z := F' edge (z, 1)

/-- A continuous linear functional on `ℝ × ℝ` in coordinates. -/
private theorem clm_apply_pair (L : ℝ × ℝ →L[ℝ] ℝ) (a b : ℝ) :
    L (a, b) = a * L (1, 0) + b * L (0, 1) := by
  have : ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- **Unique solvability of the first-order system.**  If the absolute slopes `|F' e (1, 0)|`
of the edges of a set `S` admit a contractive gauge with rate below one, the first-order system
`δ v = opt_e (F' e (δ (source e), 1))` over the edges of `S` has exactly one solution, for every
assignment of players. -/
theorem existsUnique_firstOrder_eq [Fintype V] [Finite E] {F' : E → ℝ × ℝ →L[ℝ] ℝ}
    {S : Set E} {μ : ℝ} (hμ : μ < 1) {w : V → ℝ}
    (hgauge : MaxAffineTransport.IsContractiveGauge (G := G.restrictEdges S)
      (fun edge => |F' edge.1 (1, 0)|) μ w) (isMax : V → Prop) :
    ∃! δ : V → ℝ, ((firstOrderTransport G F').restrictEdges S).realMinMax isMax δ = δ :=
  existsUnique_realMinMax_eq (L := fun edge => |F' edge.1 (1, 0)|)
    (fun edge a b => by
      change |F' edge.1 (a, 1) - F' edge.1 (b, 1)| ≤ _
      rw [clm_apply_pair (F' edge.1) a, clm_apply_pair (F' edge.1) b,
        show a * F' edge.1 (1, 0) + 1 * F' edge.1 (0, 1) -
          (b * F' edge.1 (1, 0) + 1 * F' edge.1 (0, 1)) = F' edge.1 (1, 0) * (a - b) by ring,
        abs_mul])
    (fun _ => abs_nonneg _) hμ hgauge isMax

/-- **Unique solvability under the cycle condition.**  If every nonempty closed walk of edges of
`S` has product of absolute slopes `|F' e (1, 0)|` below one, the first-order system over the
edges of `S` has exactly one solution, for every assignment of players. -/
theorem existsUnique_firstOrder_eq_of_walkProd_lt_one [Fintype V] [Finite E]
    {F' : E → ℝ × ℝ →L[ℝ] ℝ} {S : Set E}
    (hcycle : ∀ (vertex : V) (cycle : (G.restrictEdges S).Walk vertex vertex),
      0 < cycle.length → walkProd (fun edge => |F' edge.1 (1, 0)|) cycle < 1)
    (isMax : V → Prop) :
    ∃! δ : V → ℝ, ((firstOrderTransport G F').restrictEdges S).realMinMax isMax δ = δ := by
  obtain ⟨μ, w, -, hμ, hgauge⟩ :=
    (MaxAffineTransport.exists_contractiveGauge_iff_cycleProduct_lt_one
      (G := G.restrictEdges S) _ fun _ => abs_nonneg _).2 hcycle
  exact existsUnique_firstOrder_eq hμ hgauge isMax

section Germ

variable [Finite E] {isMax : V → Prop} {F : E → ℝ × ℝ → ℝ} {θ₀ : ℝ} {x₀ : V → ℝ}

/-- Some edge into each vertex with an incoming edge is tight at a fixed point. -/
theorem exists_mem_tightEdges (hfix : (parametricTransport G F θ₀).realMinMax isMax x₀ = x₀)
    {vertex : V} [Nonempty (IncomingAt (G := G) vertex)] :
    ∃ edge : IncomingAt (G := G) vertex, edge.1 ∈ tightEdges G F θ₀ x₀ := by
  obtain ⟨edge, hedge⟩ :=
    (parametricTransport G F θ₀).exists_edgeMap_eq_realMinMax (isMax := isMax)
      (vertex := vertex) x₀
  refine ⟨edge, ?_⟩
  rw [mem_tightEdges, edge.2]
  exact hedge.trans (congrFun hfix vertex)

/-- **Only tight edges matter nearby.**  Let `x₀` be a fixed point of the real min-max operator
at `θ₀`, with every edge map continuous at `(x₀ (source e), θ₀)`.  Along any filter on which
`θ` tends to `θ₀` and the family `y` tends to `x₀`, the operator at `θ` agrees at `y` with the
operator of the edges tight at `x₀`: an edge that is not tight is eventually beaten by a tight
edge into the same vertex. -/
theorem eventually_realMinMax_eq_restrictEdges [Finite V]
    (hfix : (parametricTransport G F θ₀).realMinMax isMax x₀ = x₀)
    (hcont : ∀ edge, ContinuousAt (F edge) (x₀ (G.source edge), θ₀))
    {ι : Type*} {l : Filter ι} {θ : ι → ℝ} {y : ι → V → ℝ}
    (hθ : Tendsto θ l (𝓝 θ₀)) (hy : Tendsto y l (𝓝 x₀)) :
    ∀ᶠ i in l, ∀ vertex, (parametricTransport G F (θ i)).realMinMax isMax (y i) vertex =
      ((parametricTransport G F (θ i)).restrictEdges (tightEdges G F θ₀ x₀)).realMinMax isMax
        (y i) vertex := by
  set S := tightEdges G F θ₀ x₀
  have hlim : ∀ edge, Tendsto (fun i => F edge (y i (G.source edge), θ i)) l
      (𝓝 (F edge (x₀ (G.source edge), θ₀))) := fun edge =>
    (hcont edge).tendsto.comp ((((continuous_apply _).tendsto _).comp hy).prodMk_nhds hθ)
  have hval : ∀ vertex (edge : IncomingAt (G := G) vertex),
      F edge.1 (x₀ (G.source edge.1), θ₀) = x₀ vertex ↔ edge.1 ∈ S := fun vertex edge => by
    rw [mem_tightEdges, edge.2]
  refine eventually_all.2 fun vertex => ?_
  set g : IncomingAt (G := G.restrictEdges S) vertex → IncomingAt (G := G) vertex :=
    fun edge => ⟨edge.1.1, edge.2⟩
  by_cases hvertex : isMax vertex
  · have hdom : ∀ᶠ i in l, ∀ edge : IncomingAt (G := G) vertex, ∃ tight,
        F edge.1 (y i (G.source edge.1), θ i) ≤
          F (g tight).1 (y i (G.source (g tight).1), θ i) := by
      refine eventually_all.2 fun edge => ?_
      by_cases htight : edge.1 ∈ S
      · exact Eventually.of_forall fun i => ⟨⟨⟨edge.1, htight⟩, edge.2⟩, le_rfl⟩
      · have : Nonempty (IncomingAt (G := G) vertex) := ⟨edge⟩
        obtain ⟨best, hbest⟩ := (parametricTransport G F θ₀).exists_edgeMap_eq_realMinMax
          (isMax := isMax) (vertex := vertex) x₀
        replace hbest : F best.1 (x₀ (G.source best.1), θ₀) = x₀ vertex :=
          hbest.trans (congrFun hfix vertex)
        have hle : F edge.1 (x₀ (G.source edge.1), θ₀) ≤ x₀ vertex := by
          rw [← congrFun hfix vertex, realMinMax_of_isMax hvertex]
          exact le_ciSup (f := fun edge : IncomingAt (G := G) vertex =>
            F edge.1 (x₀ (G.source edge.1), θ₀)) (Finite.bddAbove_range _) edge
        have hlt : F edge.1 (x₀ (G.source edge.1), θ₀) <
            F best.1 (x₀ (G.source best.1), θ₀) :=
          hbest ▸ lt_of_le_of_ne hle fun h => htight ((hval vertex edge).1 h)
        filter_upwards [(hlim edge.1).eventually_lt (hlim best.1) hlt] with i hi
        exact ⟨⟨⟨best.1, (hval vertex best).1 hbest⟩, best.2⟩, hi.le⟩
    filter_upwards [hdom] with i hi
    rw [realMinMax_of_isMax hvertex, realMinMax_of_isMax hvertex]
    exact ciSup_eq_ciSup_comp (g := g) hi
  · have hdom : ∀ᶠ i in l, ∀ edge : IncomingAt (G := G) vertex, ∃ tight,
        F (g tight).1 (y i (G.source (g tight).1), θ i) ≤
          F edge.1 (y i (G.source edge.1), θ i) := by
      refine eventually_all.2 fun edge => ?_
      by_cases htight : edge.1 ∈ S
      · exact Eventually.of_forall fun i => ⟨⟨⟨edge.1, htight⟩, edge.2⟩, le_rfl⟩
      · have : Nonempty (IncomingAt (G := G) vertex) := ⟨edge⟩
        obtain ⟨best, hbest⟩ := (parametricTransport G F θ₀).exists_edgeMap_eq_realMinMax
          (isMax := isMax) (vertex := vertex) x₀
        replace hbest : F best.1 (x₀ (G.source best.1), θ₀) = x₀ vertex :=
          hbest.trans (congrFun hfix vertex)
        have hle : x₀ vertex ≤ F edge.1 (x₀ (G.source edge.1), θ₀) := by
          rw [← congrFun hfix vertex, realMinMax_of_not_isMax hvertex]
          exact ciInf_le (f := fun edge : IncomingAt (G := G) vertex =>
            F edge.1 (x₀ (G.source edge.1), θ₀)) (Finite.bddBelow_range _) edge
        have hlt : F best.1 (x₀ (G.source best.1), θ₀) <
            F edge.1 (x₀ (G.source edge.1), θ₀) :=
          hbest ▸ lt_of_le_of_ne hle fun h => htight ((hval vertex edge).1 h.symm)
        filter_upwards [(hlim best.1).eventually_lt (hlim edge.1) hlt] with i hi
        exact ⟨⟨⟨best.1, (hval vertex best).1 hbest⟩, best.2⟩, hi.le⟩
    filter_upwards [hdom] with i hi
    rw [realMinMax_of_not_isMax hvertex, realMinMax_of_not_isMax hvertex]
    exact ciInf_eq_ciInf_comp (g := g) hi

/-- At a fixed point, a vertex without tight incoming edges has no incoming edges, so the
fixed point vanishes there. -/
private theorem eq_zero_of_isEmpty_tight
    (hfix : (parametricTransport G F θ₀).realMinMax isMax x₀ = x₀) {vertex : V}
    (hempty : IsEmpty (IncomingAt (G := G.restrictEdges (tightEdges G F θ₀ x₀)) vertex)) :
    x₀ vertex = 0 := by
  rcases isEmpty_or_nonempty (IncomingAt (G := G) vertex) with h | h
  · rw [← congrFun hfix vertex]
    exact realMinMax_of_isEmpty _
  · obtain ⟨edge, hedge⟩ := exists_mem_tightEdges hfix (vertex := vertex)
    exact (hempty.false ⟨⟨edge.1, hedge⟩, edge.2⟩).elim

/-- **First-order right germ of a min-max fixed point.**  Let `x₀` be a fixed point at `θ₀` of
the real min-max operator of the edge maps `x ↦ F e (x, θ₀)`.  Assume every edge map is
continuous at `(x₀ (source e), θ₀)` and every tight edge map has derivative `F' e` there, and
that the absolute slopes `|F' e (1, 0)|` of the tight edges admit a contractive gauge with rate
`μ < 1`.  Let `δ` solve the first-order system on the tight edges,
`δ v = opt_e (F' e (δ (source e), 1))`, with the join at maximizing and the meet at minimizing
vertices.  Then every family `x θ` of fixed points at `θ > θ₀` tending to `x₀` as `θ`
decreases to `θ₀` satisfies `x θ = x₀ + (θ - θ₀) δ + o(θ - θ₀)`.

Monotonicity of the edge maps is not used.  The edges that are not tight need only be
continuous at `(x₀ (source e), θ₀)`, and the tight ones differentiable there. -/
theorem hasRightGerm_of_realMinMax_eq_of_tendsto [Finite V]
    (hfix : (parametricTransport G F θ₀).realMinMax isMax x₀ = x₀)
    (hcont : ∀ edge, ContinuousAt (F edge) (x₀ (G.source edge), θ₀))
    {F' : E → ℝ × ℝ →L[ℝ] ℝ} (hderiv : ∀ edge ∈ tightEdges G F θ₀ x₀,
      HasFDerivAt (F edge) (F' edge) (x₀ (G.source edge), θ₀))
    {μ : ℝ} (hμ : μ < 1) {w : V → ℝ}
    (hgauge : MaxAffineTransport.IsContractiveGauge (G := G.restrictEdges (tightEdges G F θ₀ x₀))
      (fun edge => |F' edge.1 (1, 0)|) μ w)
    {δ : V → ℝ} (hδ : ((firstOrderTransport G F').restrictEdges
      (tightEdges G F θ₀ x₀)).realMinMax isMax δ = δ)
    {x : ℝ → V → ℝ}
    (hx : ∀ᶠ θ in 𝓝[>] θ₀, (parametricTransport G F θ).realMinMax isMax (x θ) = x θ)
    (hlim : Tendsto x (𝓝[>] θ₀) (𝓝 x₀)) (vertex : V) :
    HasRightGerm (fun θ => x θ vertex) θ₀ ![x₀ vertex, δ vertex] := by
  set ρ := max μ 0 with hρ
  set S := tightEdges G F θ₀ x₀ with hS
  have hw := hgauge.1
  have : Nonempty V := ⟨vertex⟩
  obtain ⟨vmin, hvmin⟩ := Finite.exists_min w
  obtain ⟨vmax, hvmax⟩ := Finite.exists_max w
  obtain ⟨vδ, hvδ⟩ := Finite.exists_max fun u => |δ u|
  set m := w vmin
  set W := w vmax
  set D := |δ vδ|
  have hm : 0 < m := hw vmin
  have hW : 0 < W := hw vmax
  have hD : 0 ≤ D := abs_nonneg _
  have hρ0 : 0 ≤ ρ := le_max_right _ _
  have h1μ : 0 < 1 - ρ := sub_pos.2 (max_lt hμ zero_lt_one)
  have h1μ' : 1 - ρ ≠ 0 := h1μ.ne'
  have hgaugeρ : ∀ edge : S, |F' edge.1 (1, 0)| * w (G.source edge.1) ≤
      ρ * w (G.target edge.1) := fun edge =>
    (hgauge.2 edge).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw _).le)
  have hsum : ∀ θ, ∑ j : Fin 2, ![x₀ vertex, δ vertex] j * (θ - θ₀) ^ (j : ℕ) =
      x₀ vertex + δ vertex * (θ - θ₀) := fun θ => by simp [Fin.sum_univ_two]
  unfold HasRightGerm
  simp only [hsum, pow_one]
  refine isLittleO_iff.2 fun c hc => ?_
  set ε := min (m * (1 - ρ) / (2 * W)) (c * m * (1 - ρ) / (2 * W * (D + 1))) with hε_def
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεW : ε * W ≤ (1 - ρ) / 2 * m := by
    have := (le_div_iff₀ (by positivity)).1 (min_le_left _ _ : ε ≤ m * (1 - ρ) / (2 * W))
    linarith
  have hεc : ε * (2 * W * (D + 1)) ≤ c * m * (1 - ρ) :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hid : Tendsto (fun θ : ℝ => θ) (𝓝[>] θ₀) (𝓝 θ₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hA := eventually_realMinMax_eq_restrictEdges hfix hcont hid hlim
  have hB : ∀ᶠ θ in 𝓝[>] θ₀, ∀ edge : S,
      |F edge.1 (x θ (G.source edge.1), θ) - x₀ (G.target edge.1) -
        F' edge.1 (x θ (G.source edge.1) - x₀ (G.source edge.1), θ - θ₀)| ≤
        ε * (|x θ (G.source edge.1) - x₀ (G.source edge.1)| + |θ - θ₀|) := by
    refine eventually_all.2 fun edge => ?_
    have hp : Tendsto (fun θ => (x θ (G.source edge.1), θ)) (𝓝[>] θ₀)
        (𝓝 (x₀ (G.source edge.1), θ₀)) :=
      (((continuous_apply _).tendsto _).comp hlim).prodMk_nhds hid
    have htight : F edge.1 (x₀ (G.source edge.1), θ₀) = x₀ (G.target edge.1) := edge.2
    filter_upwards [((hasFDerivAt_iff_isLittleO.1 (hderiv edge.1 edge.2)).comp_tendsto
      hp).def hε] with θ hθ
    simp only [Function.comp_apply, Prod.mk_sub_mk, Prod.norm_mk, Real.norm_eq_abs,
      htight] at hθ
    exact hθ.trans (mul_le_mul_of_nonneg_left
      (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _)) hε.le)
  filter_upwards [hx, hA, hB, self_mem_nhdsWithin] with θ hxθ hAθ hBθ hθ
  have ht : 0 < θ - θ₀ := sub_pos.2 hθ
  set t := θ - θ₀ with ht_def
  have key := abs_le_div_of_bound_imp hw (μ := (1 + ρ) / 2) (K := ε * t * (D + 1) / m)
    (by linarith) (d := fun u => x θ u - (x₀ u + δ u * t)) (fun C hC hbound v => ?_) vertex
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht]
    refine key.trans ?_
    have hrw : ε * t * (D + 1) / m / (1 - (1 + ρ) / 2) =
        ε * (2 * (D + 1)) * t / (m * (1 - ρ)) := by
      rw [show 1 - (1 + ρ) / 2 = (1 - ρ) / 2 by ring]
      field_simp
    rw [hrw]
    calc ε * (2 * (D + 1)) * t / (m * (1 - ρ)) * w vertex
        ≤ ε * (2 * (D + 1)) * t / (m * (1 - ρ)) * W :=
          mul_le_mul_of_nonneg_left (hvmax vertex) (by positivity)
      _ = ε * (2 * W * (D + 1)) * t / (m * (1 - ρ)) := by ring
      _ ≤ c * m * (1 - ρ) * t / (m * (1 - ρ)) := by gcongr
      _ = c * t := by field_simp
  · rcases isEmpty_or_nonempty (IncomingAt (G := G.restrictEdges S) v) with hv | hv
    · have hx0 : x₀ v = 0 := eq_zero_of_isEmpty_tight hfix hv
      have hxv : x θ v = 0 := by
        rw [← congrFun hxθ v, hAθ v]
        exact realMinMax_of_isEmpty _
      have hδv : δ v = 0 := by
        rw [← congrFun hδ v]
        exact realMinMax_of_isEmpty _
      rw [hx0, hxv, hδv]
      simp only [zero_mul, add_zero, sub_zero, abs_zero]
      have := hw v
      positivity
    · have hxv : x θ v = ((parametricTransport G F θ).restrictEdges S).realMinMax isMax (x θ) v :=
        by rw [← hAθ v]; exact (congrFun hxθ v).symm
      have hδv : x₀ v + δ v * t = x₀ v + t * ((firstOrderTransport G F').restrictEdges
          S).realMinMax isMax δ v := by
        rw [congrFun hδ v]; ring
      rw [hxv, hδv]
      refine abs_realMinMax_sub_const_add_mul_le ht.le (by have := hw v; positivity)
        fun edge => ?_
      set e := edge.1.1
      set u := G.source e
      have he : G.target e = v := edge.2
      have hBe := hBθ edge.1
      change |F e (x θ u, θ) - (x₀ v + t * F' e (δ u, 1))| ≤ _
      rw [he, clm_apply_pair, abs_of_pos ht] at hBe
      rw [clm_apply_pair]
      set lam := F' e (1, 0)
      set sig := F' e (0, 1)
      have h1 : |F e (x θ u, θ) - (x₀ v + t * (δ u * lam + 1 * sig))| ≤
          ε * (|x θ u - x₀ u| + t) + |lam| * |x θ u - (x₀ u + δ u * t)| := by
        have : F e (x θ u, θ) - (x₀ v + t * (δ u * lam + 1 * sig)) =
            (F e (x θ u, θ) - x₀ v - ((x θ u - x₀ u) * lam + t * sig)) +
              lam * (x θ u - (x₀ u + δ u * t)) := by ring
        rw [this, ← abs_mul]
        exact (abs_add_le _ _).trans (add_le_add_left hBe _)
      have h2 : |lam| * |x θ u - (x₀ u + δ u * t)| ≤ ρ * C * w v :=
        calc |lam| * |x θ u - (x₀ u + δ u * t)| ≤ |lam| * (C * w u) :=
              mul_le_mul_of_nonneg_left (hbound u) (abs_nonneg _)
          _ = C * (|lam| * w u) := by ring
          _ ≤ C * (ρ * w v) := mul_le_mul_of_nonneg_left (he ▸ hgaugeρ edge.1) hC
          _ = ρ * C * w v := by ring
      have h3 : |x θ u - x₀ u| ≤ C * W + D * t := by
        have hsplit : |x θ u - x₀ u| ≤ |x θ u - (x₀ u + δ u * t)| + |δ u| * t := by
          calc |x θ u - x₀ u| = |(x θ u - (x₀ u + δ u * t)) + δ u * t| := by ring_nf
            _ ≤ |x θ u - (x₀ u + δ u * t)| + |δ u * t| := abs_add_le _ _
            _ = |x θ u - (x₀ u + δ u * t)| + |δ u| * t := by rw [abs_mul, abs_of_pos ht]
        have hdu := (hbound u).trans (mul_le_mul_of_nonneg_left (hvmax u) hC)
        have hδu := mul_le_mul_of_nonneg_right (hvδ u) ht.le
        linarith
      have h4 : ε * (C * W + D * t + t) ≤ ((1 - ρ) / 2 * C + ε * t * (D + 1) / m) * w v := by
        have hwv : m ≤ w v := hvmin v
        calc ε * (C * W + D * t + t) = (ε * W) * C + (ε * t * (D + 1) / m) * m := by
              field_simp
              ring
          _ ≤ ((1 - ρ) / 2 * m) * C + (ε * t * (D + 1) / m) * m := by gcongr
          _ ≤ ((1 - ρ) / 2 * w v) * C + (ε * t * (D + 1) / m) * w v := by gcongr
          _ = ((1 - ρ) / 2 * C + ε * t * (D + 1) / m) * w v := by ring
      have h5 : ε * (|x θ u - x₀ u| + t) ≤ ε * (C * W + D * t + t) :=
        mul_le_mul_of_nonneg_left (by linarith) hε.le
      linarith

/-- The reflection about `θ₀` maps the right neighborhoods to the left ones. -/
private theorem tendsto_reflect_nhdsGT' :
    Tendsto (fun θ => 2 * θ₀ - θ) (𝓝[>] θ₀) (𝓝[<] θ₀) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (((continuous_const.sub continuous_id).tendsto' θ₀ θ₀ (by simp [two_mul])).mono_left
      nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun θ (hθ : θ₀ < θ) => show 2 * θ₀ - θ < θ₀ by linarith)

/-- **First-order left germ of a min-max fixed point.**  Under the hypotheses of
`Maths.hasRightGerm_of_realMinMax_eq_of_tendsto`, let `δ` solve the first-order system on the
tight edges with the players exchanged: the meet at maximizing and the join at minimizing
vertices.  Then every family `x θ` of fixed points at `θ < θ₀` tending to `x₀` as `θ` increases
to `θ₀` has left germ `(x₀ v, δ v)`: `x θ = x₀ + (θ - θ₀) δ + o(θ - θ₀)`. -/
theorem hasLeftGerm_of_realMinMax_eq_of_tendsto [Finite V]
    (hfix : (parametricTransport G F θ₀).realMinMax isMax x₀ = x₀)
    (hcont : ∀ edge, ContinuousAt (F edge) (x₀ (G.source edge), θ₀))
    {F' : E → ℝ × ℝ →L[ℝ] ℝ} (hderiv : ∀ edge ∈ tightEdges G F θ₀ x₀,
      HasFDerivAt (F edge) (F' edge) (x₀ (G.source edge), θ₀))
    {μ : ℝ} (hμ : μ < 1) {w : V → ℝ}
    (hgauge : MaxAffineTransport.IsContractiveGauge (G := G.restrictEdges (tightEdges G F θ₀ x₀))
      (fun edge => |F' edge.1 (1, 0)|) μ w)
    {δ : V → ℝ} (hδ : ((firstOrderTransport G F').restrictEdges
      (tightEdges G F θ₀ x₀)).realMinMax (fun vertex => ¬isMax vertex) δ = δ)
    {x : ℝ → V → ℝ}
    (hx : ∀ᶠ θ in 𝓝[<] θ₀, (parametricTransport G F θ).realMinMax isMax (x θ) = x θ)
    (hlim : Tendsto x (𝓝[<] θ₀) (𝓝 x₀)) (vertex : V) :
    HasLeftGerm (fun θ => x θ vertex) θ₀ ![x₀ vertex, δ vertex] := by
  set R : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, 2 * θ₀ - p.2) with hR
  set Lr : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ) with hLr
  have hRd : ∀ p, HasFDerivAt R Lr p := fun p => by
    have : R = fun q => Lr q + ((0 : ℝ), 2 * θ₀) := by
      funext q
      simp [hR, hLr]
      ring
    rw [this]
    exact Lr.hasFDerivAt.add_const _
  have hR0 : ∀ a, R (a, θ₀) = (a, θ₀) := fun a => by
    simp only [hR, Prod.mk.injEq, true_and]
    ring
  set Fr : E → ℝ × ℝ → ℝ := fun e => F e ∘ R with hFr
  set Fr' : E → ℝ × ℝ →L[ℝ] ℝ := fun e => (F' e).comp Lr with hFr'
  have hpar : ∀ θ, parametricTransport G Fr θ = parametricTransport G F (2 * θ₀ - θ) :=
    fun θ => rfl
  have hT : tightEdges G Fr θ₀ x₀ = tightEdges G F θ₀ x₀ := by
    ext e
    simp only [mem_tightEdges, hFr, Function.comp_apply, hR0]
  have hFr'1 : ∀ e, Fr' e (1, 0) = F' e (1, 0) := fun e => by
    simp [hFr', hLr]
  have hneg : ∀ (edge : tightEdges G F θ₀ x₀) (a : ℝ), Fr' edge.1 (-a, 1) = -F' edge.1 (a, 1) :=
    fun edge a => by
      simp only [hFr', hLr, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.coe_fst', neg_apply, ContinuousLinearMap.coe_snd']
      rw [clm_apply_pair (F' edge.1) (-a), clm_apply_pair (F' edge.1) a]
      ring
  have hright := hasRightGerm_of_realMinMax_eq_of_tendsto (G := G) (F := Fr) (F' := Fr')
    (isMax := isMax)
    (θ₀ := θ₀) (x₀ := x₀) (by rw [hpar, show 2 * θ₀ - θ₀ = θ₀ by ring]; exact hfix)
    (fun e => ContinuousAt.comp_of_eq (hcont e) (hRd _).continuousAt (hR0 _))
    (fun e he => by
      rw [hT] at he
      have hg : HasFDerivAt (F e) (F' e) (R (x₀ (G.source e), θ₀)) := by
        rw [hR0]
        exact hderiv e he
      exact hg.comp _ (hRd _))
    hμ (w := w) (by rw [hT]; simpa only [hFr'1] using hgauge) (δ := -δ)
    (by
      rw [hT]
      funext v
      rw [realMinMax_neg (T := (firstOrderTransport G F').restrictEdges
        (tightEdges G F θ₀ x₀)) (fun edge a => hneg edge a), congrFun hδ v]
      rfl)
    (x := fun θ => x (2 * θ₀ - θ)) (tendsto_reflect_nhdsGT'.eventually hx)
    (hlim.comp tendsto_reflect_nhdsGT') vertex
  rw [hasLeftGerm_iff_hasRightGerm_reflect]
  convert hright using 1
  funext j
  fin_cases j <;> simp [alternatingJet]

/-- **The first-order germ theorem, right side.**  Let `x₀` be a fixed point at `θ₀` of the real
min-max operator of the edge maps `x ↦ F e (x, θ₀)`, with every edge map continuous at
`(x₀ (source e), θ₀)` and every tight edge map differentiable there with derivative `F' e`.
Assume the cycle condition: every nonempty closed walk of tight edges has product of absolute
slopes `|F' e (1, 0)|` below one.  Then the first-order system on the tight edges has exactly
one solution `δ`, and every family of fixed points at `θ > θ₀` tending to `x₀` as `θ` decreases
to `θ₀` has right germ `(x₀ v, δ v)` at every vertex `v`.  With every vertex maximizing this is
the max-only case. -/
theorem existsUnique_hasRightGerm_of_realMinMax_eq [Fintype V]
    (hfix : (parametricTransport G F θ₀).realMinMax isMax x₀ = x₀)
    (hcont : ∀ edge, ContinuousAt (F edge) (x₀ (G.source edge), θ₀))
    {F' : E → ℝ × ℝ →L[ℝ] ℝ} (hderiv : ∀ edge ∈ tightEdges G F θ₀ x₀,
      HasFDerivAt (F edge) (F' edge) (x₀ (G.source edge), θ₀))
    (hcycle : ∀ (vertex : V)
      (cycle : (G.restrictEdges (tightEdges G F θ₀ x₀)).Walk vertex vertex),
      0 < cycle.length → walkProd (fun edge => |F' edge.1 (1, 0)|) cycle < 1)
    {x : ℝ → V → ℝ}
    (hx : ∀ᶠ θ in 𝓝[>] θ₀, (parametricTransport G F θ).realMinMax isMax (x θ) = x θ)
    (hlim : Tendsto x (𝓝[>] θ₀) (𝓝 x₀)) :
    ∃! δ : V → ℝ, ((firstOrderTransport G F').restrictEdges
      (tightEdges G F θ₀ x₀)).realMinMax isMax δ = δ ∧
        ∀ vertex, HasRightGerm (fun θ => x θ vertex) θ₀ ![x₀ vertex, δ vertex] := by
  obtain ⟨μ, w, -, hμ, hgauge⟩ :=
    (MaxAffineTransport.exists_contractiveGauge_iff_cycleProduct_lt_one
      (G := G.restrictEdges (tightEdges G F θ₀ x₀)) _ fun _ => abs_nonneg _).2 hcycle
  obtain ⟨δ, hδ, huniq⟩ := existsUnique_firstOrder_eq hμ hgauge isMax
  exact ⟨δ, ⟨hδ, hasRightGerm_of_realMinMax_eq_of_tendsto hfix hcont hderiv hμ hgauge hδ hx hlim⟩,
    fun δ' h => huniq δ' h.1⟩

/-- **The first-order germ theorem, left side.**  Under the hypotheses of
`Maths.existsUnique_hasRightGerm_of_realMinMax_eq`, the first-order system on the tight edges
with the players exchanged has exactly one solution `δ`, and every family of fixed points at
`θ < θ₀` tending to `x₀` as `θ` increases to `θ₀` has left germ `(x₀ v, δ v)` at every vertex
`v`. -/
theorem existsUnique_hasLeftGerm_of_realMinMax_eq [Fintype V]
    (hfix : (parametricTransport G F θ₀).realMinMax isMax x₀ = x₀)
    (hcont : ∀ edge, ContinuousAt (F edge) (x₀ (G.source edge), θ₀))
    {F' : E → ℝ × ℝ →L[ℝ] ℝ} (hderiv : ∀ edge ∈ tightEdges G F θ₀ x₀,
      HasFDerivAt (F edge) (F' edge) (x₀ (G.source edge), θ₀))
    (hcycle : ∀ (vertex : V)
      (cycle : (G.restrictEdges (tightEdges G F θ₀ x₀)).Walk vertex vertex),
      0 < cycle.length → walkProd (fun edge => |F' edge.1 (1, 0)|) cycle < 1)
    {x : ℝ → V → ℝ}
    (hx : ∀ᶠ θ in 𝓝[<] θ₀, (parametricTransport G F θ).realMinMax isMax (x θ) = x θ)
    (hlim : Tendsto x (𝓝[<] θ₀) (𝓝 x₀)) :
    ∃! δ : V → ℝ, ((firstOrderTransport G F').restrictEdges
      (tightEdges G F θ₀ x₀)).realMinMax (fun vertex => ¬isMax vertex) δ = δ ∧
        ∀ vertex, HasLeftGerm (fun θ => x θ vertex) θ₀ ![x₀ vertex, δ vertex] := by
  obtain ⟨μ, w, -, hμ, hgauge⟩ :=
    (MaxAffineTransport.exists_contractiveGauge_iff_cycleProduct_lt_one
      (G := G.restrictEdges (tightEdges G F θ₀ x₀)) _ fun _ => abs_nonneg _).2 hcycle
  obtain ⟨δ, hδ, huniq⟩ := existsUnique_firstOrder_eq hμ hgauge fun vertex => ¬isMax vertex
  exact ⟨δ, ⟨hδ, hasLeftGerm_of_realMinMax_eq_of_tendsto hfix hcont hderiv hμ hgauge hδ hx hlim⟩,
    fun δ' h => huniq δ' h.1⟩

end Germ

/-! ### The local branch of fixed points -/

section Local

variable [Fintype V] [Finite E] {isMax : V → Prop} {F : E → ℝ × ℝ → ℝ} {θ₀ : ℝ} {x₀ : V → ℝ}

/-- **Local contraction.**  Near `(x₀, θ₀)`, if the tight edge maps are strictly differentiable
and their absolute slopes admit a contractive gauge `w` with rate `μ < 1`, the real min-max
operator at `θ` is a `(1 + max μ 0) / 2`-contraction for the norm `max_v |z v| / w v` on a box
around `x₀`. -/
private theorem exists_local_contraction
    (hfix : (parametricTransport G F θ₀).realMinMax isMax x₀ = x₀)
    (hcont : ∀ edge, ContinuousAt (F edge) (x₀ (G.source edge), θ₀))
    {F' : E → ℝ × ℝ →L[ℝ] ℝ} (hstrict : ∀ edge ∈ tightEdges G F θ₀ x₀,
      HasStrictFDerivAt (F edge) (F' edge) (x₀ (G.source edge), θ₀))
    {μ : ℝ} (hμ : μ < 1) {w : V → ℝ}
    (hgauge : MaxAffineTransport.IsContractiveGauge (G := G.restrictEdges (tightEdges G F θ₀ x₀))
      (fun edge => |F' edge.1 (1, 0)|) μ w) :
    ∃ ρ > 0, ∀ θ (y y' : V → ℝ), |θ - θ₀| < ρ → (∀ u, |y u - x₀ u| < ρ) →
      (∀ u, |y' u - x₀ u| < ρ) → ∀ C, 0 ≤ C → (∀ u, |y u - y' u| ≤ C * w u) → ∀ v,
        |(parametricTransport G F θ).realMinMax isMax y v -
          (parametricTransport G F θ).realMinMax isMax y' v| ≤ (1 + max μ 0) / 2 * C * w v := by
  set S := tightEdges G F θ₀ x₀
  have hw := hgauge.1
  have hgaugeρ := (isContractiveGauge_max_zero hgauge).2
  set ρg := max μ 0
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨1, one_pos, fun _ _ _ _ _ _ _ _ _ v => isEmptyElim v⟩
  obtain ⟨vmin, hvmin⟩ := Finite.exists_min w
  obtain ⟨vmax, hvmax⟩ := Finite.exists_max w
  set m := w vmin
  set W := w vmax
  have hm : 0 < m := hw vmin
  have hW : 0 < W := hw vmax
  have h1 : 0 < 1 - ρg := sub_pos.2 (max_lt hμ zero_lt_one)
  set ε := (1 - ρg) * m / (2 * W) with hε_def
  have hε : 0 < ε := by positivity
  have hεW : ε * W = (1 - ρg) / 2 * m := by
    rw [hε_def]
    field_simp
  set l : Filter (ℝ × (V → ℝ) × (V → ℝ)) := 𝓝 (θ₀, x₀, x₀)
  have hθ : Tendsto (fun p : ℝ × (V → ℝ) × (V → ℝ) => p.1) l (𝓝 θ₀) :=
    continuous_fst.tendsto _
  have hy : Tendsto (fun p : ℝ × (V → ℝ) × (V → ℝ) => p.2.1) l (𝓝 x₀) :=
    (continuous_fst.comp continuous_snd).tendsto _
  have hy' : Tendsto (fun p : ℝ × (V → ℝ) × (V → ℝ) => p.2.2) l (𝓝 x₀) :=
    (continuous_snd.comp continuous_snd).tendsto _
  have hA := eventually_realMinMax_eq_restrictEdges hfix hcont hθ hy
  have hA' := eventually_realMinMax_eq_restrictEdges hfix hcont hθ hy'
  have hL : ∀ᶠ p in l, ∀ edge : S,
      |F edge.1 (p.2.1 (G.source edge.1), p.1) - F edge.1 (p.2.2 (G.source edge.1), p.1) -
        (p.2.1 (G.source edge.1) - p.2.2 (G.source edge.1)) * F' edge.1 (1, 0)| ≤
        ε * |p.2.1 (G.source edge.1) - p.2.2 (G.source edge.1)| := by
    refine eventually_all.2 fun edge => ?_
    set u := G.source edge.1
    have hQ : Tendsto (fun p : ℝ × (V → ℝ) × (V → ℝ) => ((p.2.1 u, p.1), (p.2.2 u, p.1))) l
        (𝓝 ((x₀ u, θ₀), (x₀ u, θ₀))) := by
      have hc : Continuous fun p : ℝ × (V → ℝ) × (V → ℝ) => ((p.2.1 u, p.1), (p.2.2 u, p.1)) := by
        fun_prop
      exact hc.tendsto _
    filter_upwards [((hstrict edge.1 edge.2).isLittleO.comp_tendsto hQ).def hε] with p hp
    simp only [Function.comp_apply, Prod.mk_sub_mk, sub_self, Prod.norm_mk, Real.norm_eq_abs,
      abs_zero] at hp
    rw [clm_apply_pair, zero_mul, add_zero, max_eq_left (abs_nonneg _)] at hp
    exact hp
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 (hA.and (hA'.and hL))
  refine ⟨ρ, hρ, fun θ y y' hθρ hyρ hy'ρ C hC hyy' v => ?_⟩
  have hdist : dist (θ, y, y') (θ₀, x₀, x₀) < ρ := by
    simp only [Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_pi_lt_iff hρ]
    exact ⟨hθρ, hyρ, hy'ρ⟩
  obtain ⟨hAp, hA'p, hLp⟩ := hball hdist
  rw [hAp v, hA'p v]
  refine abs_realMinMax_sub_le (by have := hw v; positivity) fun edge => ?_
  set e := edge.1.1
  set u := G.source e
  have he : G.target e = v := edge.2
  have hle : |F e (y u, θ) - F e (y' u, θ) - (y u - y' u) * F' e (1, 0)| ≤ ε * |y u - y' u| :=
    hLp edge.1
  change |F e (y u, θ) - F e (y' u, θ)| ≤ _
  have hyu : |y u - y' u| ≤ C * W := (hyy' u).trans (mul_le_mul_of_nonneg_left (hvmax u) hC)
  have hg : |F' e (1, 0)| * w u ≤ ρg * w v := by
    have := hgaugeρ edge.1
    rw [← he]
    exact this
  have htri := abs_add_le (F e (y u, θ) - F e (y' u, θ) - (y u - y' u) * F' e (1, 0))
    ((y u - y' u) * F' e (1, 0))
  rw [sub_add_cancel, abs_mul, mul_comm |y u - y' u|] at htri
  calc |F e (y u, θ) - F e (y' u, θ)|
      ≤ ε * (C * W) + |F' e (1, 0)| * (C * w u) :=
        htri.trans (add_le_add (hle.trans (mul_le_mul_of_nonneg_left hyu hε.le))
          (mul_le_mul_of_nonneg_left (hyy' u) (abs_nonneg _)))
    _ = (1 - ρg) / 2 * m * C + C * (|F' e (1, 0)| * w u) := by rw [← hεW]; ring
    _ ≤ (1 - ρg) / 2 * w v * C + C * (ρg * w v) :=
        add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hvmin v) (by linarith)) hC)
          (mul_le_mul_of_nonneg_left hg hC)
    _ = (1 + ρg) / 2 * C * w v := by ring

/-- **The local branch of fixed points.**  Let `x₀` be a fixed point at `θ₀` of the real min-max
operator, with every edge map continuous at `(x₀ (source e), θ₀)`, every tight edge map strictly
differentiable there with derivative `F' e`, and absolute slopes `|F' e (1, 0)|` of the tight
edges admitting a contractive gauge `w` with rate `μ < 1`.  Then there is `r > 0` such that for
`θ` near `θ₀` the operator at `θ` has exactly one fixed point within `r * w` of `x₀`, and every
family of fixed points within `r * w` of `x₀` tends to `x₀` along any filter converging to
`θ₀`.  No monotonicity is used. -/
theorem exists_existsUnique_realMinMax_eq_near
    (hfix : (parametricTransport G F θ₀).realMinMax isMax x₀ = x₀)
    (hcont : ∀ edge, ContinuousAt (F edge) (x₀ (G.source edge), θ₀))
    {F' : E → ℝ × ℝ →L[ℝ] ℝ} (hstrict : ∀ edge ∈ tightEdges G F θ₀ x₀,
      HasStrictFDerivAt (F edge) (F' edge) (x₀ (G.source edge), θ₀))
    {μ : ℝ} (hμ : μ < 1) {w : V → ℝ}
    (hgauge : MaxAffineTransport.IsContractiveGauge (G := G.restrictEdges (tightEdges G F θ₀ x₀))
      (fun edge => |F' edge.1 (1, 0)|) μ w) :
    ∃ r > 0, (∀ᶠ θ in 𝓝 θ₀, ∃! y : V → ℝ,
        (parametricTransport G F θ).realMinMax isMax y = y ∧ ∀ v, |y v - x₀ v| ≤ r * w v) ∧
      ∀ {l : Filter ℝ} {x : ℝ → V → ℝ}, l ≤ 𝓝 θ₀ →
        (∀ᶠ θ in l, (parametricTransport G F θ).realMinMax isMax (x θ) = x θ ∧
          ∀ v, |x θ v - x₀ v| ≤ r * w v) → Tendsto x l (𝓝 x₀) := by
  have hw := hgauge.1
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨1, one_pos, Eventually.of_forall fun θ => ⟨x₀, ⟨funext fun v => isEmptyElim v,
      fun v => isEmptyElim v⟩, fun y _ => funext fun v => isEmptyElim v⟩,
      fun _ _ => tendsto_pi_nhds.2 fun v => isEmptyElim v⟩
  obtain ⟨ρ, hρ, hcontr⟩ := exists_local_contraction hfix hcont hstrict hμ hgauge
  set q := (1 + max μ 0) / 2 with hq_def
  have hq : q < 1 := by have := max_lt hμ zero_lt_one; rw [hq_def]; linarith
  have hq0 : 0 ≤ q := by have := le_max_right μ 0; rw [hq_def]; linarith
  obtain ⟨vmin, hvmin⟩ := Finite.exists_min w
  obtain ⟨vmax, hvmax⟩ := Finite.exists_max w
  set m := w vmin
  set W := w vmax
  have hm : 0 < m := hw vmin
  have hW : 0 < W := hw vmax
  set r := ρ / (2 * W) with hr_def
  have hr : 0 < r := by positivity
  have hbox : ∀ y : V → ℝ, (∀ v, |y v - x₀ v| ≤ r * w v) → ∀ u, |y u - x₀ u| < ρ :=
    fun y hy u => by
      have h1 : r * w u ≤ r * W := mul_le_mul_of_nonneg_left (hvmax u) hr.le
      have h2 : r * W = ρ / 2 := by rw [hr_def]; field_simp
      linarith [hy u]
  have hbox0 : ∀ u, |x₀ u - x₀ u| < ρ := fun u => by simpa using hρ
  have hη : ∀ η > 0, ∀ᶠ θ in 𝓝 θ₀, ∀ v,
      |(parametricTransport G F θ).realMinMax isMax x₀ v - x₀ v| ≤ η := by
    intro η hη
    have hedges : ∀ᶠ θ in 𝓝 θ₀, ∀ edge,
        |F edge (x₀ (G.source edge), θ) - F edge (x₀ (G.source edge), θ₀)| ≤ η := by
      refine eventually_all.2 fun edge => ?_
      have ht : Tendsto (fun θ => F edge (x₀ (G.source edge), θ)) (𝓝 θ₀)
          (𝓝 (F edge (x₀ (G.source edge), θ₀))) :=
        (hcont edge).tendsto.comp (tendsto_const_nhds.prodMk_nhds tendsto_id)
      filter_upwards [Metric.tendsto_nhds.1 ht η hη] with θ hθ
      rw [Real.dist_eq] at hθ
      exact hθ.le
    filter_upwards [hedges] with θ hθ v
    have := abs_realMinMax_sub_le (T := parametricTransport G F θ)
      (T' := parametricTransport G F θ₀) (isMax := isMax) (family := x₀) (other := x₀)
      (vertex := v) hη.le fun edge => hθ edge.1
    rwa [congrFun hfix v] at this
  have hρθ : ∀ᶠ θ in 𝓝 θ₀, |θ - θ₀| < ρ := by
    filter_upwards [Metric.ball_mem_nhds θ₀ hρ] with θ hθ
    exact hθ
  -- the step estimate around `x₀`
  have hstep : ∀ θ (y : V → ℝ), |θ - θ₀| < ρ → (∀ v, |y v - x₀ v| ≤ r * w v) →
      ∀ C, 0 ≤ C → (∀ u, |y u - x₀ u| ≤ C * w u) → ∀ v,
        |(parametricTransport G F θ).realMinMax isMax y v - x₀ v| ≤
          q * C * w v + |(parametricTransport G F θ).realMinMax isMax x₀ v - x₀ v| :=
    fun θ y hθ hy C hC hyC v => by
      have := hcontr θ y x₀ hθ (hbox y hy) hbox0 C hC hyC v
      calc _ ≤ |(parametricTransport G F θ).realMinMax isMax y v -
              (parametricTransport G F θ).realMinMax isMax x₀ v| +
            |(parametricTransport G F θ).realMinMax isMax x₀ v - x₀ v| := abs_sub_le _ _ _
        _ ≤ _ := add_le_add_left this _
  refine ⟨r, hr, ?_, fun {l x} hl hx => ?_⟩
  · filter_upwards [hρθ, hη ((1 - q) * r * m) (by have := sub_pos.2 hq; positivity)]
      with θ hθ hθη
    set Φ := (parametricTransport G F θ).realMinMax isMax
    -- uniqueness
    have huniq : ∀ y y' : V → ℝ, Φ y = y → (∀ v, |y v - x₀ v| ≤ r * w v) → Φ y' = y' →
        (∀ v, |y' v - x₀ v| ≤ r * w v) → y = y' := fun y y' hy hyr hy' hy'r => by
      funext v
      have hd := abs_le_div_of_bound_imp hw hq (d := fun u => y u - y' u) (K := 0)
        (fun C hC hbound v => ?_) v
      · simpa [sub_eq_zero] using hd
      · have := hcontr θ y y' hθ (hbox y hyr) (hbox y' hy'r) C hC hbound v
        rw [show (parametricTransport G F θ).realMinMax isMax y v = y v from congrFun hy v,
          show (parametricTransport G F θ).realMinMax isMax y' v = y' v from congrFun hy' v]
          at this
        simpa using this
    -- existence, by the contraction principle in coordinates scaled by `w`
    set Ψ : (V → ℝ) → V → ℝ := fun z v => (Φ (fun u => x₀ u + w u * z u) v - x₀ v) / w v
    set s := Metric.closedBall (0 : V → ℝ) r
    have hmem : ∀ z ∈ s, ∀ u, |(x₀ u + w u * z u) - x₀ u| ≤ r * w u := fun z hz u => by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hr.le] at hz
      rw [add_sub_cancel_left, abs_mul, abs_of_pos (hw u), mul_comm]
      exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hz u) (hw u).le
    have hmaps : MapsTo Ψ s s := fun z hz => by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hr.le]
      intro v
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hw v), div_le_iff₀ (hw v)]
      have h1 := hstep θ _ hθ (hmem z hz) r hr.le (hmem z hz) v
      have h2 : (1 - q) * r * m ≤ (1 - q) * r * w v :=
        mul_le_mul_of_nonneg_left (hvmin v) (by have := sub_pos.2 hq; positivity)
      linarith [hθη v]
    have hlip : LipschitzWith q.toNNReal (hmaps.restrict Ψ s s) :=
      LipschitzWith.of_dist_le_mul fun a b => by
        rw [Real.coe_toNNReal q hq0, Subtype.dist_eq, Subtype.dist_eq,
          MapsTo.val_restrict_apply, MapsTo.val_restrict_apply]
        refine (dist_pi_le_iff (mul_nonneg hq0 dist_nonneg)).2 fun v => ?_
        rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos (hw v), div_le_iff₀ (hw v),
          sub_sub_sub_cancel_right]
        refine hcontr θ _ _ hθ (fun u => hbox _ (hmem a a.2) u) (fun u => hbox _ (hmem b b.2) u)
          _ dist_nonneg (fun u => ?_) v
        rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos (hw u), mul_comm]
        exact mul_le_mul_of_nonneg_right
          (by simpa [Real.dist_eq] using dist_le_pi_dist (a : V → ℝ) b u) (hw u).le
    obtain ⟨z, hz, hzfix, -⟩ := ContractingWith.exists_fixedPoint'
      Metric.isClosed_closedBall.isComplete hmaps ⟨Real.toNNReal_lt_one.2 hq, hlip⟩
      (Metric.mem_closedBall_self hr.le) (edist_ne_top _ _)
    have hyfix : Φ (fun u => x₀ u + w u * z u) = fun u => x₀ u + w u * z u := by
      funext v
      have hv := congrFun hzfix v
      simp only [Ψ] at hv
      rw [div_eq_iff (hw v).ne'] at hv
      linarith
    refine ⟨fun u => x₀ u + w u * z u, ⟨hyfix, hmem z hz⟩, fun y hy => ?_⟩
    exact huniq y _ hy.1 hy.2 hyfix (hmem z hz)
  · refine tendsto_pi_nhds.2 fun v => Metric.tendsto_nhds.2 fun ε hε => ?_
    have h1q : 0 < 1 - q := sub_pos.2 hq
    set η := ε * m * (1 - q) / (2 * W) with hη_def
    have hηpos : 0 < η := by positivity
    filter_upwards [hx, hl hρθ, hl (hη η hηpos)] with θ hxθ hθ hθη
    have hd := abs_le_div_of_bound_imp hw hq (d := fun u => x θ u - x₀ u) (K := η / m)
      (fun C hC hbound u => ?_) v
    · rw [Real.dist_eq]
      refine hd.trans_lt ?_
      calc η / m / (1 - q) * w v ≤ η / m / (1 - q) * W :=
            mul_le_mul_of_nonneg_left (hvmax v) (by positivity)
        _ = ε / 2 := by rw [hη_def]; field_simp
        _ < ε := half_lt_self hε
    · have := hstep θ (x θ) hθ hxθ.2 C hC hbound u
      rw [congrFun hxθ.1 u] at this
      have hm' : η ≤ η / m * w u := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hm]
        exact mul_le_mul_of_nonneg_left (hvmin u) hηpos.le
      have := hθη u
      calc |x θ u - x₀ u| ≤ q * C * w u + η := by linarith
        _ ≤ (q * C + η / m) * w u := by nlinarith

/-- **Implicit function theorem for min-max fixed points, with first-order germs.**  Under the
hypotheses of `Maths.exists_existsUnique_realMinMax_eq_near`, let `δr` solve the first-order
system on the tight edges and `δl` the one with the players exchanged.  There are `r > 0` and a
family `x θ` of fixed points such that, for `θ` near `θ₀`, `x θ` is the only fixed point within
`r * w` of `x₀`; `x θ` tends to `x₀` as `θ` tends to `θ₀`; and at every vertex `x` has right
germ `(x₀ v, δr v)` and left germ `(x₀ v, δl v)`. -/
theorem exists_realMinMax_branch
    (hfix : (parametricTransport G F θ₀).realMinMax isMax x₀ = x₀)
    (hcont : ∀ edge, ContinuousAt (F edge) (x₀ (G.source edge), θ₀))
    {F' : E → ℝ × ℝ →L[ℝ] ℝ} (hstrict : ∀ edge ∈ tightEdges G F θ₀ x₀,
      HasStrictFDerivAt (F edge) (F' edge) (x₀ (G.source edge), θ₀))
    {μ : ℝ} (hμ : μ < 1) {w : V → ℝ}
    (hgauge : MaxAffineTransport.IsContractiveGauge (G := G.restrictEdges (tightEdges G F θ₀ x₀))
      (fun edge => |F' edge.1 (1, 0)|) μ w)
    {δr δl : V → ℝ}
    (hδr : ((firstOrderTransport G F').restrictEdges
      (tightEdges G F θ₀ x₀)).realMinMax isMax δr = δr)
    (hδl : ((firstOrderTransport G F').restrictEdges
      (tightEdges G F θ₀ x₀)).realMinMax (fun vertex => ¬isMax vertex) δl = δl) :
    ∃ r > 0, ∃ x : ℝ → V → ℝ,
      (∀ᶠ θ in 𝓝 θ₀, (parametricTransport G F θ).realMinMax isMax (x θ) = x θ ∧
        (∀ v, |x θ v - x₀ v| ≤ r * w v) ∧
        ∀ y : V → ℝ, (parametricTransport G F θ).realMinMax isMax y = y →
          (∀ v, |y v - x₀ v| ≤ r * w v) → y = x θ) ∧
      Tendsto x (𝓝 θ₀) (𝓝 x₀) ∧
      ∀ v, HasRightGerm (fun θ => x θ v) θ₀ ![x₀ v, δr v] ∧
        HasLeftGerm (fun θ => x θ v) θ₀ ![x₀ v, δl v] := by
  classical
  obtain ⟨r, hr, hex, htend⟩ := exists_existsUnique_realMinMax_eq_near hfix hcont hstrict hμ hgauge
  set x : ℝ → V → ℝ := fun θ =>
    if h : ∃ y : V → ℝ, (parametricTransport G F θ).realMinMax isMax y = y ∧
      ∀ v, |y v - x₀ v| ≤ r * w v then h.choose else x₀ with hx_def
  have hx : ∀ᶠ θ in 𝓝 θ₀, (parametricTransport G F θ).realMinMax isMax (x θ) = x θ ∧
      (∀ v, |x θ v - x₀ v| ≤ r * w v) ∧
      ∀ y : V → ℝ, (parametricTransport G F θ).realMinMax isMax y = y →
        (∀ v, |y v - x₀ v| ≤ r * w v) → y = x θ := by
    filter_upwards [hex] with θ hθ
    obtain ⟨y, hy, huniq⟩ := hθ
    have h : ∃ y : V → ℝ, (parametricTransport G F θ).realMinMax isMax y = y ∧
        ∀ v, |y v - x₀ v| ≤ r * w v := ⟨y, hy⟩
    have hxθ : x θ = h.choose := dite_eq_left h
    have hc := h.choose_spec
    rw [hxθ]
    exact ⟨hc.1, hc.2, fun y' hy'1 hy'2 => (huniq y' ⟨hy'1, hy'2⟩).trans (huniq _ hc).symm⟩
  have hlim : Tendsto x (𝓝 θ₀) (𝓝 x₀) := htend le_rfl (hx.mono fun _ h => ⟨h.1, h.2.1⟩)
  have hfixθ := hx.mono fun _ h => h.1
  refine ⟨r, hr, x, hx, hlim, fun v => ⟨?_, ?_⟩⟩
  · exact hasRightGerm_of_realMinMax_eq_of_tendsto hfix hcont
      (fun e he => (hstrict e he).hasFDerivAt) hμ hgauge
      hδr (hfixθ.filter_mono nhdsWithin_le_nhds) (hlim.mono_left nhdsWithin_le_nhds) v
  · exact hasLeftGerm_of_realMinMax_eq_of_tendsto hfix hcont
      (fun e he => (hstrict e he).hasFDerivAt) hμ hgauge
      hδl (hfixθ.filter_mono nhdsWithin_le_nhds) (hlim.mono_left nhdsWithin_le_nhds) v

/-- **The germ theorem for min-max fixed points.**  Let `x₀` be a fixed point at `θ₀` of the real
min-max operator of the edge maps `x ↦ F e (x, θ₀)`, with every edge map continuous at
`(x₀ (source e), θ₀)` and every tight edge map strictly differentiable there with derivative
`F' e`.  Assume the cycle condition: every nonempty closed walk of tight edges has product of
absolute slopes `|F' e (1, 0)|` below one.  Then:

* the first-order system on the tight edges has exactly one solution `δr`, and with the players
  exchanged exactly one solution `δl`;
* there are a neighborhood `U` of `x₀` and a family `x θ` of fixed points such that, for `θ`
  near `θ₀`, `x θ` is the only fixed point in `U`;
* `x θ` tends to `x₀`, with right germ `(x₀ v, δr v)` and left germ `(x₀ v, δl v)` at every
  vertex `v`.

With every vertex maximizing this is the max-only case.  Any family of fixed points eventually
in `U` agrees with `x` near `θ₀`. -/
theorem exists_realMinMax_branch_of_walkProd_lt_one
    (hfix : (parametricTransport G F θ₀).realMinMax isMax x₀ = x₀)
    (hcont : ∀ edge, ContinuousAt (F edge) (x₀ (G.source edge), θ₀))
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
      ∃ U ∈ 𝓝 x₀, ∃ x : ℝ → V → ℝ,
        (∀ᶠ θ in 𝓝 θ₀, (parametricTransport G F θ).realMinMax isMax (x θ) = x θ ∧ x θ ∈ U ∧
          ∀ y ∈ U, (parametricTransport G F θ).realMinMax isMax y = y → y = x θ) ∧
        Tendsto x (𝓝 θ₀) (𝓝 x₀) ∧
        ∀ v, HasRightGerm (fun θ => x θ v) θ₀ ![x₀ v, δr v] ∧
          HasLeftGerm (fun θ => x θ v) θ₀ ![x₀ v, δl v] := by
  obtain ⟨μ, w, -, hμ, hgauge⟩ :=
    (MaxAffineTransport.exists_contractiveGauge_iff_cycleProduct_lt_one
      (G := G.restrictEdges (tightEdges G F θ₀ x₀)) _ fun _ => abs_nonneg _).2 hcycle
  obtain ⟨δr, hδr, hur⟩ := existsUnique_firstOrder_eq hμ hgauge isMax
  obtain ⟨δl, hδl, hul⟩ := existsUnique_firstOrder_eq hμ hgauge fun vertex => ¬isMax vertex
  obtain ⟨r, hr, x, hx, hlim, hgerm⟩ :=
    exists_realMinMax_branch hfix hcont hstrict hμ hgauge hδr hδl
  refine ⟨δr, δl, fun δ => ⟨hur δ, fun h => h ▸ hδr⟩, fun δ => ⟨hul δ, fun h => h ▸ hδl⟩,
    {y | ∀ v, |y v - x₀ v| ≤ r * w v}, ?_, x,
    hx.mono fun θ h => ⟨h.1, h.2.1, fun y hy hfy => h.2.2 y hfy hy⟩, hlim, hgerm⟩
  rw [Set.ofPred_forall]
  refine iInter_mem.2 fun v => ?_
  have hball : Metric.closedBall (x₀ v) (r * w v) ∈ 𝓝 (x₀ v) :=
    Metric.closedBall_mem_nhds _ (mul_pos hr (hgauge.1 v))
  filter_upwards [(continuous_apply v).continuousAt.preimage_mem_nhds hball] with y hy
  simpa [Real.dist_eq] using hy

end Local

end Maths
