/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.StrategyIteration.HowardDiscount
public import Maths.Networks.StrategyIteration.HowardLexicographic
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Perturbations of the weights that break ties

Every positional strategy of a finite directed multigraph has a mean–bias pair
(`Maths.HowardIteration.exists_isMeanBias`): the mean is an average of the weights over a period
of the play, and the bias an average of partial sums of the weights minus the mean.

Mean–bias pairs are linear in the weights.  If `η, x` is a mean–bias pair of a positional
strategy for weights `w` and `η', x'` one for weights `χ`, then `η + δη', x + δx'` is one for
`w + δχ` (`Maths.HowardIteration.IsMeanBias.add_smul`), and every appraisal is affine in `δ`
(`Maths.HowardIteration.appraisal_add_smul`).  So a strict comparison of lexicographic keys for
`w` survives a small perturbation, and a comparison that ties for `w` is decided by the
appraisals for `χ`: if a move `e` has a key above that of `e'` for `w`, or the same key and a
larger appraisal for `χ`, and the closed walks of the strategy have pairwise distinct means for
`w`, then `e` lexicographically dominates `e'` (`Maths.HowardIteration.LexDominates`) for `w + δχ`
and every small enough `δ > 0` (`Maths.HowardIteration.eventually_lexDominates_add_smul`).
Lexicographic domination gives a larger key
(`Maths.HowardIteration.LexDominates.lexKey_lt`).

Two bounds on the mean serve to compare the appraisals for `χ`: if every move of the strategy has
weight at least `c` and every play meets a move of weight above `c`, the mean exceeds `c`
everywhere (`Maths.HowardIteration.IsMeanBias.lt_mean_of_forall`); on a set of vertices closed
under the strategy whose moves have weight `0`, the mean vanishes
(`Maths.HowardIteration.IsMeanBias.mean_eq_zero_of_mapsTo`).

The statements here are qualitative in the perturbation: they hold for some interval of `δ > 0`.
For weights of bounded denominator the interval is explicit
(`Maths.HowardIteration.lexDominates_add_smul_of_int`).

## Main results

* `Maths.HowardIteration.exists_isMeanBias`: **every positional strategy has a mean–bias pair**.
* `Maths.HowardIteration.IsMeanBias.add_smul`, `Maths.HowardIteration.appraisal_add_smul`:
  linearity in the weights.
* `Maths.HowardIteration.IsMeanBias.lt_mean_of_forall`,
  `Maths.HowardIteration.IsMeanBias.mean_eq_zero_of_mapsTo`: bounds on the mean.
* `Maths.HowardIteration.eventually_lexDominates_add_smul`: **a perturbation breaks the ties of
  the keys by its own appraisals**.
* `Maths.HowardIteration.LexDominates.lexKey_lt`: lexicographic domination gives a larger key.
* `Maths.HowardIteration.IsLexStep.ne`, `Maths.HowardIteration.not_isLexStep_of_isStrictLexMax`:
  a lexicographic step changes the strategy, and none leaves a strategy of strict maxima.

## Tags

Howard's algorithm, policy iteration, perturbation, tie-breaking, gain, bias
-/

@[expose] public section

noncomputable section

namespace Maths.HowardIteration

open Filter Finset Function EdgeGraph EdgeGraph.PositionalStrategy
open scoped Topology

universe uV uE

variable {V : Type uV} {E : Type uE} {G : EdgeGraph V E}

/-! ### Existence of mean–bias pairs -/

section Existence

variable [Fintype V] (weight : E → ℝ) (choice : G.PositionalStrategy)

/-- After as many moves as there are vertices, the play of a positional strategy is periodic with
a period dividing the factorial of the number of vertices. -/
theorem iterate_card_add_factorial (vertex : V) :
    choice.next^[Fintype.card V + (Fintype.card V).factorial] vertex =
      choice.next^[Fintype.card V] vertex := by
  have hp := cycleBase_mem_periodicPts choice vertex
  have hpos := minimalPeriod_pos_of_mem_periodicPts hp
  obtain ⟨c, hc⟩ := Nat.dvd_factorial hpos (minimalPeriod_le_card (f := choice.next)
    (x := choice.cycleBase vertex))
  have hper : IsPeriodicPt choice.next (Fintype.card V).factorial (choice.cycleBase vertex) := by
    rw [hc]
    exact (isPeriodicPt_minimalPeriod _ _).mul_const c
  rw [add_comm, iterate_add_apply]
  exact hper

/-- **Every positional strategy has a mean–bias pair.**  The mean at a vertex is the average of
the weights over `L` moves of its play after `N` moves, for `N` the number of vertices and
`L = N!`, and the bias is the average over `n < L` of the sums of the first `N + n` weights minus
the mean. -/
theorem exists_isMeanBias : ∃ mean bias : V → ℝ, IsMeanBias weight choice mean bias := by
  set N := Fintype.card V
  set L := N.factorial
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.factorial_pos N
  set a : ℕ → V → ℝ := fun i v => weight (choice.playEdge v i) with ha
  have ha_succ : ∀ i v, a (i + 1) v = a i (choice.next v) := by
    intro i v
    simp only [ha, playEdge, playVertex, iterate_succ_apply]
  have ha_per : ∀ i v, a (N + L + i) v = a (N + i) v := by
    intro i v
    simp only [ha, playEdge, playVertex]
    rw [add_comm (N + L), iterate_add_apply, iterate_card_add_factorial, ← iterate_add_apply,
      add_comm i]
  set mean : V → ℝ := fun v => (∑ i ∈ range L, a (N + i) v) / L with hmean
  have hmean_next : ∀ v, mean (choice.next v) = mean v := by
    intro v
    simp only [hmean]
    congr 1
    have h1 := sum_range_succ' (fun i => a (N + i) v) L
    have h2 := sum_range_succ (fun i => a (N + i) v) L
    have h3 := ha_per 0 v
    simp only [add_zero] at h3
    have h4 : ∀ i, a (N + i) (choice.next v) = a (N + (i + 1)) v := by
      intro i
      rw [← add_assoc, ha_succ]
    simp only [h4]
    rw [h2] at h1
    simp only [add_zero] at h1
    linarith
  set S : ℕ → V → ℝ := fun m v => ∑ i ∈ range m, (a i v - mean v) with hS
  have hS_succ : ∀ m v, S (m + 1) v = (a 0 v - mean v) + S m (choice.next v) := by
    intro m v
    simp only [hS]
    rw [sum_range_succ', add_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [ha_succ, hmean_next]
  set bias : V → ℝ := fun v => (∑ n ∈ range L, S (N + n) v) / L with hbias
  refine ⟨mean, bias, ⟨hmean_next, fun v => ?_⟩⟩
  have hN : 0 < N := Fintype.card_pos_iff.2 ⟨v⟩
  set u := choice.next v
  have hstep : ∀ n, S (N + n) v = (a 0 v - mean v) + S (N - 1 + n) u := by
    intro n
    rw [show N + n = N - 1 + n + 1 by omega, hS_succ]
  have htel : ∑ n ∈ range L, (S (N - 1 + n) u - S (N - 1 + (n + 1)) u) =
      S (N - 1) u - S (N - 1 + L) u := by
    have := sum_range_sub' (fun n => S (N - 1 + n) u) L
    simpa only [add_zero] using this
  have hblock : S (N - 1 + L) u - S (N - 1) u = 0 := by
    simp only [hS]
    rw [sum_range_add, add_sub_cancel_left, sum_sub_distrib, sum_const, card_range,
      nsmul_eq_mul]
    have h5 : ∀ i, a (N - 1 + i) u = a (N + i) v := by
      intro i
      rw [show N + i = N - 1 + i + 1 by omega, ha_succ]
    simp only [h5]
    have h6 : ∑ i ∈ range L, a (N + i) v = L * mean v := by
      simp only [hmean]
      field_simp
    rw [h6, show mean u = mean v from hmean_next v]
    ring
  change bias v = weight (choice v).1 - mean v + bias u
  have ha0 : a 0 v = weight (choice v).1 := rfl
  simp only [hbias]
  rw [← ha0, sum_congr rfl fun n _ => hstep n, sum_add_distrib, sum_const, card_range,
    nsmul_eq_mul]
  have hshift : ∑ n ∈ range L, S (N + n) u = ∑ n ∈ range L, S (N - 1 + (n + 1)) u := by
    refine sum_congr rfl fun n _ => ?_
    rw [show N - 1 + (n + 1) = N + n by omega]
  rw [hshift]
  have hsplit : ∑ n ∈ range L, S (N - 1 + n) u =
      ∑ n ∈ range L, S (N - 1 + (n + 1)) u + (S (N - 1) u - S (N - 1 + L) u) := by
    rw [← htel, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    ring
  rw [hsplit]
  field_simp
  linarith

end Existence

/-! ### Linearity in the weights -/

variable {weight weight' : E → ℝ} {choice : G.PositionalStrategy} {mean bias mean' bias' : V → ℝ}

/-- **Mean–bias pairs add.**  A mean–bias pair for `w` plus `δ` times one for `χ` is a mean–bias
pair for `w + δχ`. -/
theorem IsMeanBias.add_smul (h : IsMeanBias weight choice mean bias)
    (h' : IsMeanBias weight' choice mean' bias') (δ : ℝ) :
    IsMeanBias (fun e => weight e + δ * weight' e) choice (fun v => mean v + δ * mean' v)
      (fun v => bias v + δ * bias' v) := by
  refine ⟨fun v => by simp only [h.mean_next, h'.mean_next], fun v => ?_⟩
  rw [h.bias_eq v, h'.bias_eq v]
  ring

/-- Appraisals are affine in the perturbation. -/
theorem appraisal_add_smul (δ : ℝ) (e : E) :
    appraisal G (fun f => weight f + δ * weight' f) (fun v => mean v + δ * mean' v)
        (fun v => bias v + δ * bias' v) e =
      appraisal G weight mean bias e + δ * appraisal G weight' mean' bias' e := by
  unfold appraisal
  ring

/-! ### Bounds on the mean -/

/-- **A lower bound on the mean.**  If every move of a positional strategy has weight at least `c`
and the play from every vertex meets a move of weight above `c`, the mean exceeds `c` at every
vertex. -/
theorem IsMeanBias.lt_mean_of_forall [Fintype V] (h : IsMeanBias weight choice mean bias)
    {c : ℝ} (hle : ∀ v, c ≤ weight (choice v).1)
    (hlt : ∀ v, ∃ m, c < weight (choice (choice.next^[m] v)).1) (v : V) : c < mean v := by
  set u := choice.cycleBase v
  have hp := cycleBase_mem_periodicPts choice v
  set n := minimalPeriod choice.next u
  have hn := minimalPeriod_pos_of_mem_periodicPts hp
  have hper : IsPeriodicPt choice.next n u := isPeriodicPt_minimalPeriod _ _
  have hsum := h.sum_weight_eq hper
  obtain ⟨m, hm⟩ := hlt u
  have hlt' : ∑ i ∈ range n, c < ∑ i ∈ range n, weight (choice.playEdge u i) := by
    refine sum_lt_sum (fun i _ => hle _) ⟨m % n, mem_range.2 (Nat.mod_lt _ hn), ?_⟩
    simp only [playEdge, playVertex]
    rw [hper.iterate_mod_apply]
    exact hm
  rw [sum_const, card_range, nsmul_eq_mul, hsum] at hlt'
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hu : mean u = mean v := h.mean_iterate _ v
  rw [← hu]
  exact lt_of_mul_lt_mul_left hlt' hn'.le

/-- **The mean on a closed set of moves of weight `0`.**  On a set of vertices closed under a
positional strategy whose moves there have weight `0`, the mean vanishes. -/
theorem IsMeanBias.mean_eq_zero_of_mapsTo [Fintype V] (h : IsMeanBias weight choice mean bias)
    {S : Set V} (hS : ∀ v ∈ S, choice.next v ∈ S) (hw : ∀ v ∈ S, weight (choice v).1 = 0)
    {v : V} (hv : v ∈ S) : mean v = 0 := by
  have hiter : ∀ k, ∀ v ∈ S, choice.next^[k] v ∈ S := by
    intro k
    induction k with
    | zero => exact fun v hv => hv
    | succ k ih => exact fun v hv => by rw [iterate_succ_apply']; exact hS _ (ih v hv)
  set u := choice.cycleBase v
  have huS : u ∈ S := hiter _ v hv
  have hp := cycleBase_mem_periodicPts choice v
  set n := minimalPeriod choice.next u
  have hn := minimalPeriod_pos_of_mem_periodicPts hp
  have hsum := h.sum_weight_eq (isPeriodicPt_minimalPeriod choice.next u)
  have hzero : ∑ i ∈ range n, weight (choice.playEdge u i) = 0 :=
    sum_eq_zero fun i _ => hw _ (hiter i u huS)
  rw [hzero] at hsum
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hu : mean u = mean v := h.mean_iterate _ v
  rw [← hu]
  exact (mul_eq_zero.1 hsum.symm).resolve_left hn'

/-! ### Breaking ties by a perturbation -/

/-- An affine comparison that holds at `δ = 0`, or ties there and holds in its slope, holds for
every small enough `δ > 0`. -/
theorem eventually_add_mul_lt {a b c d : ℝ} (h : a < b ∨ a = b ∧ c < d) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), a + δ * c < b + δ * d := by
  rcases h with hab | ⟨rfl, hcd⟩
  · have h1 : Tendsto (fun δ : ℝ => a + δ * c) (𝓝 0) (𝓝 (a + 0 * c)) :=
      (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
    have h2 : Tendsto (fun δ : ℝ => b + δ * d) (𝓝 0) (𝓝 (b + 0 * d)) :=
      (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
    simp only [zero_mul, add_zero] at h1 h2
    exact (h1.eventually_lt h2 hab).filter_mono nhdsWithin_le_nhds
  · exact eventually_nhdsWithin_of_forall fun δ hδ => by
      have : δ * c < δ * d := mul_lt_mul_of_pos_left hcd hδ
      linarith

/-- **A perturbation breaks ties by its own appraisals.**  Let `η, x` be a mean–bias pair of a
positional strategy for `w`, whose closed walks have pairwise distinct means, and let `η', x'` be
any families.  If the move `e` has a larger key than `e'` for `w`, or the same key and a larger
appraisal for `χ`, `η'` and `x'`, then `e` lexicographically dominates `e'` for `w + δχ` and the
families `η + δη'`, `x + δx'`, for every small enough `δ > 0`. -/
theorem eventually_lexDominates_add_smul [Fintype V] (h : IsMeanBias weight choice mean bias)
    (hdistinct : HasDistinctCycleMeans weight choice) {e e' : E}
    (hlex : lexKey G weight mean bias e' < lexKey G weight mean bias e ∨
      lexKey G weight mean bias e' = lexKey G weight mean bias e ∧
        appraisal G weight' mean' bias' e' < appraisal G weight' mean' bias' e) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), LexDominates (fun f => weight f + δ * weight' f) choice
      (fun v => mean v + δ * mean' v) (fun v => bias v + δ * bias' v) e e' := by
  have happ : ∀ δ : ℝ, appraisal G weight mean bias e' + δ * appraisal G weight' mean' bias' e' <
      appraisal G weight mean bias e + δ * appraisal G weight' mean' bias' e →
      appraisal G (fun f => weight f + δ * weight' f) (fun v => mean v + δ * mean' v)
          (fun v => bias v + δ * bias' v) e' <
        appraisal G (fun f => weight f + δ * weight' f) (fun v => mean v + δ * mean' v)
          (fun v => bias v + δ * bias' v) e := fun δ hδ => by
    rw [appraisal_add_smul, appraisal_add_smul]
    exact hδ
  rcases hlex with hlt | ⟨heq, hχ⟩
  · rcases lexKey_lt_lexKey_iff.1 hlt with hmean | ⟨hmean, hlt'⟩
    · filter_upwards [eventually_add_mul_lt (c := mean' (G.target e'))
        (d := mean' (G.target e)) (Or.inl hmean)] with δ hδ
      exact Or.inl hδ
    · have hbasin := h.sameBasin_of_hasDistinctCycleMeans hdistinct hmean.symm
      filter_upwards [eventually_add_mul_lt (c := appraisal G weight' mean' bias' e')
        (d := appraisal G weight' mean' bias' e) (Or.inl hlt')] with δ hδ
      exact Or.inr ⟨hbasin, happ δ hδ⟩
  · simp only [lexKey, toLex_inj, Prod.mk.injEq] at heq
    have hbasin := h.sameBasin_of_hasDistinctCycleMeans hdistinct heq.1.symm
    filter_upwards [eventually_add_mul_lt (Or.inr ⟨heq.2, hχ⟩)] with δ hδ
    exact Or.inr ⟨hbasin, happ δ hδ⟩

/-- A lexicographic step changes the strategy. -/
theorem IsLexStep.ne (h : IsMeanBias weight choice mean bias) {choice' : G.PositionalStrategy}
    (hstep : IsLexStep weight choice mean bias choice') : choice' ≠ choice := by
  obtain ⟨v, hv⟩ := hstep.exists_hasLexMove
  have hlt := hstep.lt_lexKey hv
  intro heq
  rw [heq, h.lexKey_self] at hlt
  exact lt_irrefl _ hlt

/-- **No step from a strict maximum.**  If at every vertex the move of a positional strategy has
a key strictly above every other move, no lexicographic step leaves it. -/
theorem not_isLexStep_of_isStrictLexMax (h : IsMeanBias weight choice mean bias)
    (hmax : ∀ v, IsStrictLexMax weight mean bias choice v) (choice' : G.PositionalStrategy) :
    ¬IsLexStep weight choice mean bias choice' := by
  intro hstep
  obtain ⟨v, e, he, hlt⟩ := hstep.exists_hasLexMove
  rw [← h.lexKey_self] at hlt
  by_cases hne : e = (choice v).1
  · rw [hne] at hlt
    exact lt_irrefl _ hlt
  · exact lt_asymm hlt (hmax v e he hne)

/-- **Lexicographic domination gives a larger key.** -/
theorem LexDominates.lexKey_lt (h : IsMeanBias weight choice mean bias) {e e' : E}
    (hlex : LexDominates weight choice mean bias e e') :
    lexKey G weight mean bias e' < lexKey G weight mean bias e := by
  rcases hlex with hmean | ⟨hbasin, happ⟩
  · exact lexKey_lt_lexKey_iff.2 (Or.inl hmean)
  · exact lexKey_lt_lexKey_iff.2 (Or.inr ⟨(h.mean_eq_of_sameBasin hbasin).symm, happ⟩)

end Maths.HowardIteration
