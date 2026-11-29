/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Multitubes.MaxAffine.HowardGatedRun

/-!
# Consequences of the exponential forced run

This file draws two consequences from the forced run of Howard's algorithm on the gated two-ring
instance (`Maths.HowardGated.eq_runStrategy_of_isRun`, `Maths.HowardGated.length_eq_of_isRun`).

**No early approximation.**  Along every run from the start strategy, every vertex has mean below
`1 / (6d)` after each of the first `H = 6 · 2^d - 3` steps (`Maths.HowardGated.mean_lt_of_isRun`),
while the last strategy of a run that stops has mean `ρ = (16 + ε) / 18 > 8 / 9` at every vertex
(`Maths.HowardGated.mean_eq_tailMean_of_isRun`), and `ρ` is the largest cycle mean of any positional
strategy (`Maths.HowardGated.isGreatest_cycleMean`).  The optimality rests on a general fact: at a
strategy with a constant mean `η` and no improving move, every move `v → t` satisfies
`w ≤ η + x(v) - x(t)`, and summing around the simple cycle reached by any positional strategy shows
that its mean is at most `η` (`Maths.HowardIteration.cycleMean_le_of_not_hasBiasMove`).  So the
start strategy, of mean `0`, has an optimality gap of `ρ`, and after `H` steps it is still more
than half of it (`Maths.HowardGated.mean_lt_half_of_isRun`).

**Positive integer weights.**  The weights of the instance have denominators dividing
`Q = d · 2^(d+1)` (`Maths.HowardGated.gatedScale`) and are at least `-256d`, so
`Q (w + 256d) + 1` (`Maths.HowardGated.intWeight`) is a positive integer of at most
`Q (256d + 17) + 1` (`Maths.HowardGated.exists_nat_intWeight`, `Maths.HowardGated.intWeight_le`).
A positive affine change of weights changes neither the steps nor the runs
(`Maths.HowardIteration.isRun_of_affine`, `Maths.HowardIteration.isStep_of_affine`), so the forced
run of `6 · 2^d + 3` steps persists with these weights
(`Maths.HowardGated.eq_runStrategy_of_isRun_intWeight`,
`Maths.HowardGated.length_eq_of_isRun_intWeight`): the weights have `O(d)` bits, the instance
`O(d²)` bits, and the number of steps is exponential in the square root of the input length.

## Main definitions

* `Maths.HowardGated.gatedScale`, `Maths.HowardGated.intWeight`: the scale and the positive
  integer weights.

## Main results

* `Maths.HowardIteration.cycleMean_le_of_not_hasBiasMove`: **a strategy without improving moves
  is optimal**.
* `Maths.HowardIteration.isRun_of_affine`, `Maths.HowardIteration.isStep_of_affine`: runs and steps
  of positively affinely changed weights.
* `Maths.HowardGated.mean_lt_of_isRun`, `Maths.HowardGated.mean_eq_tailMean_of_isRun`,
  `Maths.HowardGated.isGreatest_cycleMean`, `Maths.HowardGated.mean_lt_half_of_isRun`:
  **no early approximation**.
* `Maths.HowardGated.exists_nat_intWeight`, `Maths.HowardGated.intWeight_le`,
  `Maths.HowardGated.eq_runStrategy_of_isRun_intWeight`,
  `Maths.HowardGated.length_eq_of_isRun_intWeight`: **positive integer weights**.

## Tags

Howard's algorithm, policy iteration, lower bound, approximation, optimal gain, integer weights
-/

@[expose] public section

noncomputable section

namespace Maths.HowardIteration

open Finset Function EdgeGraph EdgeGraph.PositionalStrategy

variable {V E : Type*} {G : EdgeGraph V E} {weight : E → ℝ}

/-- **A strategy without improving moves is optimal.**  If a constant mean `η` and a bias `x`
leave no vertex a move to a target of its mean whose appraisal exceeds its bias, then every
positional strategy has cycle mean at most `η` at every vertex: every move `v → t` of weight `w`
satisfies `w ≤ η + x v - x t`, and the biases cancel around a closed walk. -/
theorem cycleMean_le_of_not_hasBiasMove [Fintype V] {η : ℝ} {bias : V → ℝ}
    (h : ∀ v, ¬HasBiasMove G weight (fun _ => η) bias v) (π : G.PositionalStrategy) (v : V) :
    π.cycleMean weight v ≤ η := by
  have hle : ∀ edge, weight edge - η + bias (G.target edge) ≤ bias (G.source edge) := by
    intro edge
    by_contra hlt
    exact h (G.source edge) ⟨edge, rfl, rfl, lt_of_not_ge hlt⟩
  have hL : (0 : ℝ) < π.cycleLength v := by exact_mod_cast π.cycleLength_pos v
  have hper : IsPeriodicPt π.next (π.cycleLength v) (π.cycleBase v) :=
    isPeriodicPt_minimalPeriod π.next (π.cycleBase v)
  have htel := sum_range_sub_iterate hper bias
  have hterm : ∀ i ∈ range (π.cycleLength v), weight (π.playEdge (π.cycleBase v) i) ≤
      η + (bias (π.next^[i] (π.cycleBase v)) - bias (π.next^[i + 1] (π.cycleBase v))) := by
    intro i _
    have h1 := hle (π.playEdge (π.cycleBase v) i)
    have hs : G.source (π.playEdge (π.cycleBase v) i) = π.next^[i] (π.cycleBase v) :=
      (π (π.playVertex (π.cycleBase v) i)).2
    have ht : G.target (π.playEdge (π.cycleBase v) i) = π.next^[i + 1] (π.cycleBase v) := by
      rw [iterate_succ_apply']
      rfl
    rw [hs, ht] at h1
    linarith
  have hsum : π.cycleWeight weight v ≤ π.cycleLength v * η := by
    calc π.cycleWeight weight v
        = ∑ i ∈ range (π.cycleLength v), weight (π.playEdge (π.cycleBase v) i) := rfl
      _ ≤ ∑ i ∈ range (π.cycleLength v),
          (η + (bias (π.next^[i] (π.cycleBase v)) - bias (π.next^[i + 1] (π.cycleBase v)))) :=
        sum_le_sum hterm
      _ = π.cycleLength v * η := by
        rw [sum_add_distrib, htel, sum_const, card_range, nsmul_eq_mul]
        ring
  rw [cycleMean, div_le_iff₀ hL]
  linarith

section Affine

variable {a c : ℝ} {choice choice' : G.PositionalStrategy}

/-- The steps of the weights `a w + c`, `a > 0`, are the steps of `w` for the pair
`((η - c) / a, x / a)`. -/
theorem isStep_of_affine (ha : 0 < a) {mean bias : V → ℝ} :
    IsStep (fun e => a * weight e + c) choice mean bias choice' ↔
      IsStep weight choice (fun v => (mean v - c) / a) (fun v => bias v / a) choice' := by
  have hm : (fun v => a * ((mean v - c) / a) + c) = mean := by
    funext v
    field_simp
    ring
  have hb : (fun v => a * (bias v / a)) = bias := by
    funext v
    field_simp
  rw [← isStep_affine_iff (weight := weight) (c := c) ha, hm, hb]

/-- A run of the weights `a w + c`, `a > 0`, is a run of `w` for the pairs `((η - c) / a, x / a)`
with the same strategies. -/
theorem isRun_of_affine (ha : 0 < a) {choice : ℕ → G.PositionalStrategy}
    {mean bias : ℕ → V → ℝ} {n : ℕ} (h : IsRun (fun e => a * weight e + c) choice mean bias n) :
    IsRun weight choice (fun t v => (mean t v - c) / a) (fun t v => bias t v / a) n := by
  have hm : (fun t v => a * ((mean t v - c) / a) + c) = mean := by
    funext t v
    field_simp
    ring
  have hb : (fun t v => a * (bias t v / a)) = bias := by
    funext t v
    field_simp
  rw [← isRun_affine_iff (c := c) ha, hm, hb]
  exact h

end Affine

end Maths.HowardIteration

namespace Maths.HowardGated

open Finset Function EdgeGraph EdgeGraph.PositionalStrategy HowardIteration

variable {d : ℕ}

/-! ### No early approximation -/

/-- `3P = 6 · 2^d - 3`. -/
theorem three_mul_passages : 3 * passages d = 6 * 2 ^ d - 3 := by
  have := Nat.one_le_two_pow (n := d)
  simp only [passages, pow_succ]
  omega

/-- After `3n + 2` steps every vertex has the mean of `C_n` or of `C_(n+1)`. -/
theorem passMean_eq (n : ℕ) (v : Vertex d) :
    passMean d n v = baseMean d n ∨ passMean d n v = baseMean d (n + 1) := by
  have key : ∀ bA bB : ℕ → Bool,
      twoLapMean d bA bB v = lapMean d .a bA ∨ twoLapMean d bA bB v = lapMean d .b bB := by
    intro bA bB
    cases v with
    | lane r k p j => cases r <;> simp [twoLapMean]
    | head r k => cases r <;> simp [twoLapMean]
    | laneGate i p j => exact Or.inr rfl
    | headGate i => exact Or.inr rfl
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · obtain ⟨h1, h2⟩ := lapMean_of_even (d := d) he
    rw [passMean, ite_eq_left he, ← h1, ← h2]
    exact key _ _
  · obtain ⟨h1, h2⟩ := lapMean_of_odd (d := d) ho
    rw [passMean, ite_eq_right (by omega), ← h1, ← h2]
    exact (key _ _).symm

/-- **Along the first `3P = 6 · 2^d - 3` steps of the run every mean is below `1 / (6d)`.** -/
theorem runMean_lt (hd : d ≠ 0) {t : ℕ} (ht : t ≤ 3 * passages d) (v : Vertex d) :
    runMean d t v < 1 / (6 * d) := by
  rcases Nat.eq_or_lt_of_le ht with rfl | ht
  · rw [runMean_three_mul le_rfl]
    exact baseMean_lt hd le_rfl
  · rcases (show t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 by omega) with h0 | h0 | h0
    · obtain ⟨n, rfl⟩ : ∃ n, t = 3 * n := ⟨t / 3, by omega⟩
      rw [runMean_three_mul (by omega)]
      exact baseMean_lt hd (by omega)
    · obtain ⟨n, rfl⟩ : ∃ n, t = 3 * n + 1 := ⟨t / 3, by omega⟩
      rw [runMean_three_mul_add_one (by omega)]
      exact baseMean_lt hd (by omega)
    · obtain ⟨n, rfl⟩ : ∃ n, t = 3 * n + 2 := ⟨t / 3, by omega⟩
      rw [runMean_three_mul_add_two (by omega)]
      rcases passMean_eq n v with h | h <;> rw [h]
      · exact baseMean_lt hd (by omega)
      · exact baseMean_lt hd (by omega)

/-- **No early approximation.**  For `d ≥ 2`, along every run from the start strategy, every
vertex has mean below `1 / (6d)` after each of the first `6 · 2^d - 3` steps. -/
theorem mean_lt_of_isRun (hd : 2 ≤ d) {choice : ℕ → (graph d).PositionalStrategy}
    {mean bias : ℕ → Vertex d → ℝ} {n : ℕ} (hrun : IsRun (weight d) choice mean bias n)
    (hstart : choice 0 = startStrategy d) {t : ℕ} (htn : t ≤ n) (ht : t ≤ 6 * 2 ^ d - 3)
    (v : Vertex d) : mean t v < 1 / (6 * d) := by
  obtain ⟨-, heq⟩ := eq_runStrategy_of_isRun hd hrun hstart
  have h1 := hrun.isMeanBias t htn
  rw [heq t htn] at h1
  have hP := three_mul_passages (d := d)
  have h2 := isMeanBias_run (d := d) (t := t) (by unfold runLength; omega)
  rw [h2.mean_unique h1]
  exact runMean_lt (by omega) (by omega) v

/-- **The final mean.**  For `d ≥ 2`, every run from the start strategy whose last strategy admits
no step ends with the mean `ρ = (16 + ε) / 18` at every vertex. -/
theorem mean_eq_tailMean_of_isRun (hd : 2 ≤ d) {choice : ℕ → (graph d).PositionalStrategy}
    {mean bias : ℕ → Vertex d → ℝ} {n : ℕ} (hrun : IsRun (weight d) choice mean bias n)
    (hstart : choice 0 = startStrategy d)
    (hlast : ∀ choice', ¬IsStep (weight d) (choice n) (mean n) (bias n) choice') (v : Vertex d) :
    mean n v = tailMean d := by
  have hlen := length_eq_of_isRun hd hrun hstart hlast
  obtain ⟨-, heq⟩ := eq_runStrategy_of_isRun hd hrun hstart
  have h1 := hrun.isMeanBias n le_rfl
  rw [heq n le_rfl] at h1
  have hn : n = runLength d := by rw [runLength_eq, hlen]
  subst hn
  have h2 := isMeanBias_run (d := d) (t := runLength d) le_rfl
  rw [h2.mean_unique h1, runLength, runMean_final (by norm_num),
    finalMean_of_four_le (by norm_num)]

/-- **The final mean is optimal**: for `d ≥ 2` every positional strategy has cycle mean at most
`ρ` at every vertex. -/
theorem cycleMean_le_tailMean (hd : 2 ≤ d) (π : (graph d).PositionalStrategy) (v : Vertex d) :
    π.cycleMean (weight d) v ≤ tailMean d := by
  have h := not_hasBiasMove_finalStrategy hd
  rw [finalMean_of_four_le (by norm_num)] at h
  exact cycleMean_le_of_not_hasBiasMove h π v

/-- The last strategy of the run has cycle mean `ρ` at every vertex. -/
theorem cycleMean_runStrategy_runLength (v : Vertex d) :
    (runStrategy d (runLength d)).cycleMean (weight d) v = tailMean d := by
  have h2 := isMeanBias_run (d := d) (t := runLength d) le_rfl
  rw [← h2.mean_eq_cycleMean v, runLength, runMean_final (by norm_num),
    finalMean_of_four_le (by norm_num)]

/-- **The optimal mean of every vertex is `ρ`**: the largest cycle mean of a positional strategy
at any vertex is `ρ = (16 + ε) / 18`, for `d ≥ 2`. -/
theorem isGreatest_cycleMean (hd : 2 ≤ d) (v : Vertex d) :
    IsGreatest {m | ∃ π : (graph d).PositionalStrategy, π.cycleMean (weight d) v = m}
      (tailMean d) :=
  ⟨⟨_, cycleMean_runStrategy_runLength v⟩, fun _ ⟨π, hπ⟩ => hπ ▸ cycleMean_le_tailMean hd π v⟩

/-- The start strategy has mean `0` at every vertex. -/
theorem runMean_zero (v : Vertex d) : runMean d 0 v = 0 := by
  rw [show (0 : ℕ) = 3 * 0 from rfl, runMean_three_mul (Nat.zero_le _), baseMean, activeSide,
    ite_eq_left rfl, lapMean_a, word, Nat.zero_div]
  simp [wordValue]

/-- **Halving the optimality gap takes more than `6 · 2^d - 3` steps**: the start strategy has
mean `0` and the optimal mean is `ρ`, and after each of the first `6 · 2^d - 3` steps of every run
from the start strategy every mean is still below `ρ / 2`, for `d ≥ 2`. -/
theorem mean_lt_half_of_isRun (hd : 2 ≤ d) {choice : ℕ → (graph d).PositionalStrategy}
    {mean bias : ℕ → Vertex d → ℝ} {n : ℕ} (hrun : IsRun (weight d) choice mean bias n)
    (hstart : choice 0 = startStrategy d) {t : ℕ} (htn : t ≤ n) (ht : t ≤ 6 * 2 ^ d - 3)
    (v : Vertex d) : mean t v < tailMean d / 2 := by
  have h1 := mean_lt_of_isRun hd hrun hstart htn ht v
  have h2 := eight_ninths_lt_tailMean (d := d) (by omega)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h3 : 1 / (6 * (d : ℝ)) ≤ 1 / 12 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

/-! ### Positive integer weights -/

variable (d) in
/-- The scale `Q = d · 2^(d+1)`, a common denominator of the weights. -/
def gatedScale : ℕ :=
  d * 2 ^ (d + 1)

variable (d) in
/-- The positive integer weights `Q (w + 256d) + 1`. -/
def intWeight (e : Move d) : ℝ :=
  gatedScale d * (weight d e + 256 * d) + 1

/-- The positive integer weights are a positive affine change of the weights. -/
theorem intWeight_eq :
    intWeight d = fun e =>
      (gatedScale d : ℝ) * weight d e + ((gatedScale d : ℝ) * (256 * d) + 1) := by
  funext e
  unfold intWeight
  ring

/-- `Q f_i = 2d 2^i`. -/
theorem gatedScale_mul_bitWeight (i : ℕ) :
    (gatedScale d : ℝ) * bitWeight d i = 2 * d * 2 ^ i := by
  unfold gatedScale bitWeight
  push_cast
  rw [pow_succ]
  field_simp

/-- `Q ε = 3`. -/
theorem gatedScale_mul_perturbation (hd : d ≠ 0) : (gatedScale d : ℝ) * perturbation d = 3 := by
  have : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  unfold gatedScale perturbation
  push_cast
  field_simp

/-- The scale is positive. -/
theorem gatedScale_pos (hd : d ≠ 0) : (0 : ℝ) < gatedScale d := by
  have : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  unfold gatedScale
  push_cast
  positivity

/-- **The weights become positive integers.** -/
theorem exists_nat_intWeight (hd : d ≠ 0) (e : Move d) : ∃ m : ℕ, 0 < m ∧ intWeight d e = m := by
  have hf := gatedScale_mul_bitWeight (d := d)
  have hε := gatedScale_mul_perturbation hd
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.2 hd
  cases e with
  | reset r k p j =>
    refine ⟨gatedScale d * (256 * d - 24) + 1, by omega, ?_⟩
    simp only [intWeight, weight]
    push_cast [Nat.cast_sub (show 24 ≤ 256 * d by omega)]
    ring
  | advance r k p j =>
    simp only [intWeight, weight]
    split_ifs with h4
    · exact ⟨gatedScale d * (256 * d) + 1, by omega, by push_cast; ring⟩
    · cases r with
      | a =>
        cases p
        · refine ⟨gatedScale d * (256 * d) + 1, by omega, ?_⟩
          simp only [lastReward, Bool.false_eq_true, ite_false]
          push_cast
          ring
        · refine ⟨2 * d * 2 ^ (k : ℕ) + gatedScale d * (256 * d) + 1, by omega, ?_⟩
          simp only [lastReward, ite_true]
          push_cast
          linear_combination hf k
      | b =>
        by_cases h1 : (k : ℕ) < d
        · refine ⟨gatedScale d * (256 * d) + 1, by omega, ?_⟩
          simp only [lastReward, h1, ite_true]
          push_cast
          ring
        · by_cases h2 : (k : ℕ) < 2 * d
          · cases p
            · refine ⟨gatedScale d * (256 * d - 16) + 1, by omega, ?_⟩
              simp only [lastReward, h1, h2, ite_true, ite_false, Bool.false_eq_true]
              push_cast [Nat.cast_sub (show 16 ≤ 256 * d by omega)]
              ring
            · refine ⟨gatedScale d * (256 * d) + 1, by omega, ?_⟩
              simp only [lastReward, h1, h2, ite_true, ite_false]
              push_cast
              ring
          · cases p
            · refine ⟨16 * gatedScale d + 3 + gatedScale d * (256 * d) + 1, by omega, ?_⟩
              simp only [lastReward, h1, h2, ite_false, Bool.false_eq_true]
              push_cast
              linear_combination hε
            · refine ⟨6 * d * 2 ^ ((k : ℕ) - 2 * d) + 3 + gatedScale d * (256 * d) + 1, by omega,
                ?_⟩
              simp only [lastReward, h1, h2, ite_false, ite_true]
              push_cast
              linear_combination 3 * hf ((k : ℕ) - 2 * d) + hε
  | exit r k p j =>
    cases r with
    | a => exact ⟨gatedScale d * (256 * d) + 1, by omega, by
      simp only [intWeight, weight]; push_cast; ring⟩
    | b =>
      refine ⟨gatedScale d * (64 * k + j) + 1, by omega, ?_⟩
      simp only [intWeight, weight, exitOffset]
      push_cast
      ring
  | enter r k p => exact ⟨gatedScale d * (256 * d) + 1, by omega, by
      simp only [intWeight, weight]; push_cast; ring⟩
  | headExit r k =>
    cases r with
    | a => exact ⟨gatedScale d * (256 * d) + 1, by omega, by
      simp only [intWeight, weight]; push_cast; ring⟩
    | b =>
      refine ⟨gatedScale d * (64 * k + 24) + 1, by omega, ?_⟩
      simp only [intWeight, weight, exitOffset]
      push_cast
      ring
  | laneGateMove i p j second =>
    refine ⟨gatedScale d * (64 * i + j + if second then 8 else 0) + 1, by omega, ?_⟩
    simp only [intWeight, weight, exitOffset]
    split_ifs <;> push_cast <;> ring
  | headGateMove i second =>
    refine ⟨gatedScale d * (64 * i + if second then 32 else 24) + 1, by omega, ?_⟩
    simp only [intWeight, weight, exitOffset]
    split_ifs <;> push_cast <;> ring

/-- Every weight of the instance is at most `17`. -/
theorem weight_le (e : Move d) : weight d e ≤ 17 := by
  cases e with
  | reset => simp only [weight]; norm_num
  | advance r k p j =>
    simp only [weight]
    split_ifs
    · norm_num
    · exact (lastReward_bounds k.isLt p).2
  | exit r k p j =>
    cases r with
    | a => simp only [weight]; norm_num
    | b =>
      have hk : (k : ℝ) + 1 ≤ 3 * d := by exact_mod_cast k.isLt
      have hj : (j : ℝ) ≤ 4 := by exact_mod_cast (show (j : ℕ) ≤ 4 by omega)
      simp only [weight, exitOffset]
      nlinarith
  | enter => simp only [weight]; norm_num
  | headExit r k =>
    cases r with
    | a => simp only [weight]; norm_num
    | b =>
      have hk : (k : ℝ) + 1 ≤ 3 * d := by exact_mod_cast k.isLt
      simp only [weight, exitOffset]
      nlinarith
  | laneGateMove i p j second =>
    have hi : (i : ℝ) + 1 ≤ d := by exact_mod_cast i.isLt
    have hj : (j : ℝ) ≤ 4 := by exact_mod_cast (show (j : ℕ) ≤ 4 by omega)
    simp only [weight, exitOffset]
    split_ifs <;> nlinarith
  | headGateMove i second =>
    have hi : (i : ℝ) + 1 ≤ d := by exact_mod_cast i.isLt
    simp only [weight, exitOffset]
    split_ifs <;> nlinarith

/-- **The integer weights have `O(d)` bits**: they are at most `Q (256d + 17) + 1`. -/
theorem intWeight_le (hd : d ≠ 0) (e : Move d) :
    intWeight d e ≤ gatedScale d * (256 * d + 17) + 1 := by
  have := mul_le_mul_of_nonneg_left (show weight d e + 256 * d ≤ 256 * d + 17 by
    linarith [weight_le e]) (gatedScale_pos hd).le
  unfold intWeight
  linarith

/-- **The forced run persists with positive integer weights**: for `d ≥ 2` every run of the
weights `Q (w + 256d) + 1` from the start strategy follows `runStrategy`. -/
theorem eq_runStrategy_of_isRun_intWeight (hd : 2 ≤ d)
    {choice : ℕ → (graph d).PositionalStrategy} {mean bias : ℕ → Vertex d → ℝ} {n : ℕ}
    (hrun : IsRun (intWeight d) choice mean bias n) (hstart : choice 0 = startStrategy d) :
    n ≤ 6 * 2 ^ d + 3 ∧ ∀ t ≤ n, choice t = runStrategy d t := by
  rw [intWeight_eq] at hrun
  exact eq_runStrategy_of_isRun hd (isRun_of_affine (gatedScale_pos (by omega)) hrun) hstart

/-- **Theorem G with positive integer weights**: for `d ≥ 2` every run of the weights
`Q (w + 256d) + 1` from the start strategy whose last strategy admits no step has exactly
`6 · 2^d + 3` steps. -/
theorem length_eq_of_isRun_intWeight (hd : 2 ≤ d) {choice : ℕ → (graph d).PositionalStrategy}
    {mean bias : ℕ → Vertex d → ℝ} {n : ℕ} (hrun : IsRun (intWeight d) choice mean bias n)
    (hstart : choice 0 = startStrategy d)
    (hlast : ∀ choice', ¬IsStep (intWeight d) (choice n) (mean n) (bias n) choice') :
    n = 6 * 2 ^ d + 3 := by
  have hQ := gatedScale_pos (d := d) (by omega)
  rw [intWeight_eq] at hrun hlast
  exact length_eq_of_isRun hd (isRun_of_affine hQ hrun) hstart
    fun choice' h => hlast choice' ((isStep_of_affine hQ).2 h)

end Maths.HowardGated
