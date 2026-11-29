/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.StrategyIteration.HowardGatedPerturbation
public import Maths.Networks.StrategyIteration.DiscountedSubdivision
public import Maths.Networks.AffineMobiusConjugation

/-!
# The gated two-ring instance: an exponential run of strategy iteration

This file carries the run of the lexicographic rule on the gated two-ring instance
(`Maths.HowardGated.lexRunData`) to the library's strategy iteration
(`Maths.Transport.maxStrategyIterate`) on a network of affine edge maps.

* **One perturbation.**  For some perturbation `δ > 0` of the weights by the tie-breaking weights
  (`Maths.HowardGated.perturbedWeight`), at every vertex of every strategy of the run the move of
  the next strategy, and at the last strategy its own move, lexicographically dominates every
  other move (`Maths.HowardGated.eventually_lexDominates_perturbedWeight`).
* **One discount.**  Lexicographic domination decides the discounted comparisons for every
  discount close enough to `1` (`Maths.HowardIteration.eventually_isRun_of_lexDominates`), so for
  some discount the strategies of the run form a run of Howard's rule for the deterministic
  discounted problem, made of forced steps, that stops at its last strategy.
* **One common shift.**  Adding a constant to every weight changes no step of Howard's rule
  (`Maths.DiscountedHoward.isRun_add_const_iff`), so the rewards can be taken above `2`, above
  the installing shifts.
* **The installation.**  On the subdivided network (`Maths.Transport.subdivisionNetwork`) of
  slope `a` with `a²` that discount (`Maths.Transport.exists_slope_of_eventually`), strategy
  iteration from the all-floor start makes one installing improvement and then follows Howard's
  rule (`Maths.Transport.maxStrategyIterate_subdivision_of_isRun`).

Hence for every `d ≥ 2` there are a slope `0 < a < 1` and rewards above `2` on the moves such
that, for every improvement rule satisfying Howard's rule (`Maths.Transport.IsHowardRule`),
strategy iteration from the all-floor start strictly raises its iterate exactly `6 · 2^d + 4`
times and is stationary from then on (`Maths.HowardGated.exists_subdivisionIterate`).  The network
has `209d` vertices and `308d` edges (`Maths.HowardGated.card_subdivision_vertex`,
`Maths.HowardGated.card_subdivision_edge`), every shift is positive and every slope lies in
`(0, 1)`.

**Strictly concave Möbius maps.**  The affine maps keep a box `[0, S]` with
`S (1 - a) > b_e` on every edge, and the Möbius chart `x ↦ x / (1 - λ x)` with `λ = 1 / (2S)`
conjugates them into nonnegative Möbius maps, strictly increasing and strictly concave on
`[0, ∞)` (`Maths.Transport.chartConjugate`), whose matrices have positive entries and positive
determinant and so are positive multiples of Riccati matrices `!![r g, r q; g, q + r]`
(`Maths.Transport.exists_riccati_of_pos`).  On the box the chart preserves every comparison of
options and commutes with evaluation (`Maths.Transport.maxStrategyIterate_chartConjugate`), so
every improvement rule satisfying Howard's rule for the conjugate network
(`Maths.HowardGated.conjugateNetwork`) yields, through the chart, one for the affine network, with
the same run: strategy iteration on the conjugate network also strictly raises its iterate exactly
`6 · 2^d + 4` times and is stationary from then on (`Maths.HowardGated.exists_conjugateIterate`).

The statements are qualitative: they give some perturbation, some discount, some slope and some
rate, not a bound on the number of bits of the coefficients.

## Main definitions

* `Maths.HowardGated.conjugateNetwork`, `Maths.HowardGated.conjugateIterate`: the conjugate network
  of the subdivided network, and strategy iteration on it from the all-floor start.

## Main results

* `Maths.HowardGated.card_subdivision_vertex`, `Maths.HowardGated.card_subdivision_edge`: the
  subdivided network has `209d` vertices and `308d` edges.
* `Maths.HowardGated.eventually_isRun_perturbedWeight`: **some perturbation and every discount
  close enough to `1`** give a forced run of Howard's rule on the discounted problem.
* `Maths.HowardGated.exists_subdivisionIterate`: **the strategy-iteration lower bound**.
* `Maths.HowardGated.exists_conjugateIterate`: **the same on strictly concave Möbius maps**.

## Tags

strategy iteration, policy iteration, Howard's algorithm, lower bound, exponential run,
discounted problem, subdivision, Riccati map, Möbius map
-/

@[expose] public section

noncomputable section

namespace Maths.HowardGated

open Filter Function EdgeGraph EdgeGraph.PositionalStrategy HowardIteration Transport
open scoped Topology NNReal ENNReal

variable {d : ℕ}

/-- **The subdivided network has `209d` vertices.** -/
theorem card_subdivision_vertex : Fintype.card (Vertex d ⊕ Move d) = 209 * d := by
  rw [Fintype.card_sum, card_vertex, card_move]
  ring

/-- **The subdivided network has `308d` edges.** -/
theorem card_subdivision_edge : Fintype.card (Move d ⊕ Move d) = 308 * d := by
  rw [Fintype.card_sum, card_move]
  ring

/-- **One perturbation and one discount.**  Let `d ≥ 2`.  For some perturbation `δ > 0` and
every discount close enough to `1`, the strategies of the run of the lexicographic rule form a run
of Howard's rule of `6 · 2^d + 3` forced steps for the discounted problem with the perturbed
weights, and no vertex has an improving move at the last strategy. -/
theorem eventually_isRun_perturbedWeight (hd : 2 ≤ d) :
    ∃ δ > 0, ∀ᶠ discount in 𝓝[<] 1,
      DiscountedHoward.IsRun (perturbedWeight d δ) discount (fun t => (lexRunData d t).1)
          (6 * 2 ^ d + 3) ∧
        (∀ t < 6 * 2 ^ d + 3, DiscountedHoward.IsForcedStep (perturbedWeight d δ) discount
          (lexRunData d t).1 (lexRunData d (t + 1)).1) ∧
        ∀ vertex, ¬DiscountedHoward.HasImprovingMove (perturbedWeight d δ) discount
          (lexRunData d (6 * 2 ^ d + 3)).1 vertex := by
  have hd0 : d ≠ 0 := by omega
  obtain ⟨δ, hδ, hpos⟩ :=
    ((eventually_lexDominates_perturbedWeight hd).and self_mem_nhdsWithin).exists
  obtain ⟨mean, bias, hpair, hstep, hstop⟩ := hδ
  refine ⟨δ, hpos, ?_⟩
  rw [← runLength_eq]
  exact eventually_isRun_of_lexDominates (choice := fun t => (lexRunData d t).1) hpair hstep
    hstop fun t ht => (isLexStep_lexRun hd ht).1.ne (isMeanBias_lexRun hd0 ht.le)

/-- **The strategy-iteration lower bound.**  Let `d ≥ 2`.  There are a slope `0 < a < 1` and
rewards above `2` on the moves of the gated two-ring instance such that every shift of the
subdivided network, installing the start strategy, is positive, and for every improvement rule
satisfying Howard's rule, strategy iteration on the subdivided network from the all-floor start
strictly raises its iterate at each of its first `6 · 2^d + 4` improvements and is stationary from
then on.  The slope comes from some discount close to `1` and the rewards from some perturbation
of the weights; no bound on their size is claimed. -/
theorem exists_subdivisionIterate (hd : 2 ≤ d) :
    ∃ (slope : ℝ≥0) (reward : Move d → ℝ≥0), 0 < slope ∧ slope < 1 ∧ (∀ e, 2 < reward e) ∧
      (∀ e, 0 < subdivisionShift slope reward (startStrategy d) e) ∧
      ∀ next : MaxStrategy (graph d).subdivision.reverse → (Vertex d ⊕ Move d → ℝ≥0∞) →
          MaxStrategy (graph d).subdivision.reverse,
        (subdivisionNetwork slope reward (startStrategy d)).IsHowardRule 0 next →
          (∀ k < 6 * 2 ^ d + 4, (subdivisionIterate slope reward (startStrategy d) next k).2 <
            (subdivisionIterate slope reward (startStrategy d) next (k + 1)).2) ∧
          ∀ k, subdivisionIterate slope reward (startStrategy d) next (6 * 2 ^ d + 4 + k) =
            subdivisionIterate slope reward (startStrategy d) next (6 * 2 ^ d + 4) := by
  have hd0 : d ≠ 0 := by omega
  have : Nonempty (Vertex d) := ⟨.headGate ⟨0, Nat.pos_of_ne_zero hd0⟩⟩
  obtain ⟨δ, -, hrun⟩ := eventually_isRun_perturbedWeight hd
  set w := perturbedWeight d δ
  -- a common shift making every reward exceed `2`
  set c : ℝ := 3 + ∑ e, |w e| with hc
  have hwc : ∀ e, 3 ≤ w e + c := fun e => by
    have h1 : |w e| ≤ ∑ e, |w e| :=
      Finset.single_le_sum (fun e _ => abs_nonneg (w e)) (Finset.mem_univ e)
    have h2 := neg_abs_le (w e)
    linarith
  set reward : Move d → ℝ≥0 := fun e => Real.toNNReal (w e + c) with hreward_def
  have hreward : ∀ e, (reward e : ℝ) = w e + c := fun e =>
    Real.coe_toNNReal _ (by linarith [hwc e])
  have hreward2 : ∀ e, 2 < reward e := fun e => by
    have : (2 : ℝ) < reward e := by rw [hreward]; linarith [hwc e]
    exact_mod_cast this
  have hfun : (fun e => (reward e : ℝ)) = fun e => w e + c := funext hreward
  have hp : ∀ᶠ discount in 𝓝[<] 1,
      DiscountedHoward.IsRun (fun e => (reward e : ℝ)) discount (fun t => (lexRunData d t).1)
          (runLength d) ∧
        (∀ t < runLength d, DiscountedHoward.IsForcedStep (fun e => (reward e : ℝ)) discount
          (lexRunData d t).1 (lexRunData d (t + 1)).1) ∧
        ∀ vertex, ¬DiscountedHoward.HasImprovingMove (fun e => (reward e : ℝ)) discount
          (lexRunData d (runLength d)).1 vertex := by
    filter_upwards [hrun, Ioo_mem_nhdsLT zero_lt_one] with discount h hdisc
    have habs : |discount| < 1 := by rw [abs_of_pos hdisc.1]; exact hdisc.2
    rw [hfun, runLength_eq, DiscountedHoward.isRun_add_const_iff habs]
    refine ⟨h.1, fun t ht => (DiscountedHoward.isForcedStep_add_const_iff habs _ _ c).2
      (h.2.1 t ht), fun vertex => ?_⟩
    rw [DiscountedHoward.hasImprovingMove_add_const_iff habs]
    exact h.2.2 vertex
  obtain ⟨slope, hslope, hslope1, hdisc⟩ := exists_slope_of_eventually hp
  have hshift : ∀ e, installShift (startStrategy d) e < reward e :=
    installShift_lt_of_two_lt hreward2
  refine ⟨slope, reward, hslope, hslope1, hreward2, subdivisionShift_pos hslope hshift,
    fun next hnext => ?_⟩
  obtain ⟨-, hraise, hstat⟩ := maxStrategyIterate_subdivision_of_isRun hslope hslope1 hshift
    hnext (run := fun t => (lexRunData d t).1) lexRunData_zero hdisc.1 hdisc.2.1 hdisc.2.2
  rw [runLength_eq] at hraise hstat
  exact ⟨fun k hk => hraise k (by omega), hstat⟩

/-! ### Strictly concave Möbius maps -/

variable (d) in
/-- The conjugate network of the subdivided network of the instance by the Möbius chart of rate
`λ` (`Maths.Transport.chartConjugate`): its edge maps are Möbius maps. -/
abbrev conjugateNetwork (slope : ℝ≥0) (reward : Move d → ℝ≥0) (rate : ℝ) :
    Transport (graph d).subdivision.reverse fun _ => ℝ≥0∞ :=
  chartConjugate (graph d).subdivision rate (fun _ => slope)
    (subdivisionShift slope reward (startStrategy d))

variable (d) in
/-- Strategy iteration on the conjugate network with lower data `0`, from the all-floor start. -/
abbrev conjugateIterate (slope : ℝ≥0) (reward : Move d → ℝ≥0) (rate : ℝ)
    (next : MaxStrategy (graph d).subdivision.reverse → (Vertex d ⊕ Move d → ℝ≥0∞) →
      MaxStrategy (graph d).subdivision.reverse) :
    ℕ → MaxStrategy (graph d).subdivision.reverse × (Vertex d ⊕ Move d → ℝ≥0∞) :=
  (conjugateNetwork d slope reward rate).maxStrategyIterate (isMonotone_chartConjugate _ _ _ _) 0
    next (fun _ => none, 0)

open ConcaveCrossing in
/-- **The strategy-iteration lower bound on strictly concave Möbius maps.**  Let `d ≥ 2`.  There
are a slope, rewards and a rate `λ > 0` such that every edge map of the conjugate network of the
subdivided network is a nonnegative Möbius map, strictly increasing and strictly concave on
`[0, ∞)`, and the Riccati map of a matrix `!![r g, r q; g, q + r]` with `g, q, r > 0`, and for
every improvement rule satisfying Howard's rule for the conjugate network,
strategy iteration from the all-floor start strictly raises its iterate at each of its first
`6 · 2^d + 4` improvements and is stationary from then on.  As in
`Maths.HowardGated.exists_subdivisionIterate`, the coefficients come from some perturbation and
some discount. -/
theorem exists_conjugateIterate (hd : 2 ≤ d) :
    ∃ (slope : ℝ≥0) (reward : Move d → ℝ≥0) (rate : ℝ), 0 < slope ∧ slope < 1 ∧ 0 < rate ∧
      (∀ e, IsNonnegMobius (affineConjMatrix rate slope
          (subdivisionShift slope reward (startStrategy d) e)) ∧
        StrictMonoOn (mobius (affineConjMatrix rate slope
          (subdivisionShift slope reward (startStrategy d) e))) (Set.Ici 0) ∧
        StrictConcaveOn ℝ (Set.Ici 0) (mobius (affineConjMatrix rate slope
          (subdivisionShift slope reward (startStrategy d) e))) ∧
        ∃ g q r : ℝ, 0 < g ∧ 0 < q ∧ 0 < r ∧
          mobius (affineConjMatrix rate slope (subdivisionShift slope reward (startStrategy d) e)) =
            mobius !![r * g, r * q; g, q + r]) ∧
      ∀ next : MaxStrategy (graph d).subdivision.reverse → (Vertex d ⊕ Move d → ℝ≥0∞) →
          MaxStrategy (graph d).subdivision.reverse,
        (conjugateNetwork d slope reward rate).IsHowardRule 0 next →
          (∀ k < 6 * 2 ^ d + 4, (conjugateIterate d slope reward rate next k).2 <
            (conjugateIterate d slope reward rate next (k + 1)).2) ∧
          ∀ k, conjugateIterate d slope reward rate next (6 * 2 ^ d + 4 + k) =
            conjugateIterate d slope reward rate next (6 * 2 ^ d + 4) := by
  classical
  obtain ⟨slope, reward, hslope, hslope1, -, hshift, hrun⟩ := exists_subdivisionIterate hd
  set shift := subdivisionShift slope reward (startStrategy d) with hshift_def
  have h1 : (0 : ℝ) < 1 - slope := by
    have : (slope : ℝ) < 1 := by exact_mod_cast hslope1
    linarith
  -- a box `[0, S]` mapped strictly into itself by every affine edge map
  set S : ℝ := 1 + ∑ e, (shift e : ℝ) / (1 - slope) with hS
  have hsum : ∀ e, (shift e : ℝ) / (1 - slope) ≤ ∑ e, (shift e : ℝ) / (1 - slope) := fun e =>
    Finset.single_le_sum (fun e _ => div_nonneg (shift e).coe_nonneg h1.le) (Finset.mem_univ e)
  have hS0 : 0 < S := by
    have he : (0 : ℝ) ≤ ∑ e, (shift e : ℝ) / (1 - slope) :=
      Finset.sum_nonneg fun e _ => div_nonneg (shift e).coe_nonneg h1.le
    linarith
  have hlt : ∀ e, (shift e : ℝ) < (1 - slope) * S := fun e => by
    have h := hsum e
    rw [div_le_iff₀ h1] at h
    nlinarith
  have hbox : ∀ e, ((fun _ => slope) e : ℝ) * S + shift e ≤ S := fun e => by
    have := hlt e
    simp only
    nlinarith
  have hlower : ∀ v, ((0 : Vertex d ⊕ Move d → ℝ≥0) v : ℝ) ≤ S := fun _ => by
    simp only [Pi.zero_apply, NNReal.coe_zero]
    exact hS0.le
  set rate : ℝ := (2 * S)⁻¹ with hrate_def
  have hrate : 0 < rate := by positivity
  have hrateS : rate * S < 1 := by
    rw [hrate_def, inv_mul_lt_iff₀ (by positivity)]
    linarith
  have hslope' : (0 : ℝ) < slope := by exact_mod_cast hslope
  have hriccati : ∀ e, ∃ g q r : ℝ, 0 < g ∧ 0 < q ∧ 0 < r ∧
      mobius (affineConjMatrix rate slope (shift e)) = mobius !![r * g, r * q; g, q + r] := by
    intro e
    obtain ⟨e00, e01, e10, -⟩ := affineConjMatrix_apply (rate := rate) (slope := (slope : ℝ))
      (shift := (shift e : ℝ))
    have hb : (0 : ℝ) < shift e := by exact_mod_cast hshift e
    have hrb : rate * shift e < 1 - slope := by
      have h1' : rate * shift e < rate * ((1 - slope) * S) := mul_lt_mul_of_pos_left (hlt e) hrate
      have h2' : rate * ((1 - slope) * S) = (1 - slope) / 2 := by
        rw [hrate_def]
        field_simp
      linarith
    have hdet := det_affineConjMatrix (rate := rate) (slope := (slope : ℝ))
      (shift := (shift e : ℝ))
    rw [Matrix.det_fin_two] at hdet
    refine exists_riccati_of_pos ?_ ?_ ?_ (by linarith)
    · rw [e00]
      positivity
    · rw [e01]
      exact hb
    · rw [e10]
      exact mul_pos hrate (by linarith)
  refine ⟨slope, reward, rate, hslope, hslope1, hrate, fun e => ?_, fun next' hnext' => ?_⟩
  · obtain ⟨hm, hc⟩ := strictMonoOn_and_strictConcaveOn_affineConjMatrix_inv_two_mul hS0 hslope'
      (shift e).coe_nonneg (hlt e)
    exact ⟨isNonnegMobius_affineConjMatrix_of_box hrate.le hS0 hrateS hbox e, hm, hc, hriccati e⟩
  -- the affine improvement rule seen through the chart
  obtain ⟨nextH, hH⟩ := exists_isHowardRule (subdivisionNetwork slope reward (startStrategy d)) 0
  set B : Vertex d ⊕ Move d → ℝ≥0∞ := fun _ => ENNReal.ofReal S with hB
  set next : MaxStrategy (graph d).subdivision.reverse → (Vertex d ⊕ Move d → ℝ≥0∞) →
      MaxStrategy (graph d).subdivision.reverse := fun σ x =>
    if x ≤ B then next' σ (chartFamily rate x) else nextH σ x with hnext_def
  have htight := fun x (hx : x ≤ B) σ =>
    isTightMaxStrategy_chartConjugate_iff (G := (graph d).subdivision)
      (lower := (0 : Vertex d ⊕ Move d → ℝ≥0)) hrate.le hS0 hrateS hlower hbox hx σ
  have hle := fun x (hx : x ≤ B) v o o' =>
    minOptionValue_chartConjugate_le_iff (G := (graph d).subdivision)
      (lower := (0 : Vertex d ⊕ Move d → ℝ≥0)) hrate.le hS0 hrateS hlower hbox hx v o o'
  simp only [chartLower_zero] at htight hle
  have hnext : (subdivisionNetwork slope reward (startStrategy d)).IsHowardRule 0 next := by
    refine ⟨fun σ x => ?_, fun σ x v hv => ?_⟩
    · by_cases hx : x ≤ B
      · simp only [hnext_def, ite_eq_left hx]
        exact (htight x hx _).1 (hnext'.isTightMaxStrategy σ (chartFamily rate x))
      · simp only [hnext_def, ite_eq_right hx]
        exact hH.isTightMaxStrategy σ x
    · by_cases hx : x ≤ B
      · simp only [hnext_def, ite_eq_left hx]
        refine hnext'.eq_of_minOptionValue_eq σ (chartFamily rate x) v
          (minOptionValue_eq_bellman_iff.2 fun o => ?_)
        exact (hle x hx v o (σ v)).2 (minOptionValue_eq_bellman_iff.1 hv o)
      · simp only [hnext_def, ite_eq_right hx]
        exact hH.eq_of_minOptionValue_eq σ x v hv
  obtain ⟨hraise, hstat⟩ := hrun next hnext
  -- the affine iterates stay in the box
  have hmono := isMonotone_reverseAffine (graph d).subdivision (fun _ => slope) shift
  have hboxk : ∀ k, (subdivisionIterate slope reward (startStrategy d) next k).2 ≤ B := by
    intro k
    induction k with
    | zero => exact fun _ => zero_le
    | succ k ih =>
      rw [subdivisionIterate, maxStrategyIterate_succ hmono k]
      exact maxStrategyValue_le_of_maxStrategyBellman_le ih
        (maxStrategyBellman_le_ofReal (lower := (0 : Vertex d ⊕ Move d → ℝ≥0)) hS0 hlower hbox
          le_rfl _)
  -- the conjugate iterates are the charts of the affine iterates
  have hconj : ∀ k, conjugateIterate d slope reward rate next' k =
      ((subdivisionIterate slope reward (startStrategy d) next k).1,
        chartFamily rate (subdivisionIterate slope reward (startStrategy d) next k).2) := by
    intro k
    have h := maxStrategyIterate_chartConjugate (G := (graph d).subdivision)
      (lower := (0 : Vertex d ⊕ Move d → ℝ≥0)) hrate.le hS0 hrateS hlower hbox
      hnext.isTightMaxStrategy (next' := next')
      (fun σ x hx => (ite_eq_left (show x ≤ B from hx)).symm)
      (start := (fun _ => none, 0)) (fun _ => zero_le) (fun _ => zero_le) k
    have hzero : chartFamily rate (0 : Vertex d ⊕ Move d → ℝ≥0∞) = 0 :=
      funext fun _ => chartValue_zero
    rw [chartLower_zero] at h
    simp only [hzero] at h
    exact h
  refine ⟨fun k hk => ?_, fun k => ?_⟩
  · rw [hconj, hconj]
    have hlt' := hraise k hk
    have hle' := (chartFamily_le_chartFamily_iff hrate.le hS0 hrateS (hboxk k)
      (hboxk (k + 1))).2 hlt'.le
    refine lt_of_le_of_ne hle' fun heq => hlt'.ne (le_antisymm hlt'.le ?_)
    exact (chartFamily_le_chartFamily_iff hrate.le hS0 hrateS (hboxk (k + 1)) (hboxk k)).1
      heq.ge
  · rw [hconj, hconj, hstat]

end Maths.HowardGated
