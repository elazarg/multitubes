/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.StrategyIteration.HowardPerturbation

/-!
# Explicit perturbations and discounts for weights of bounded denominator

Let the weights of a positional strategy on `N` vertices lie in `(1/Q) ℤ` and be at most `W` in
absolute value.  Then the comparisons behind the transfer of Howard's lexicographic rule to the
discounted problem hold for explicit perturbations and discounts.

**Gaps.**  The mean at a vertex is the mean of a closed walk of length `k ≤ N`, so `Q k η` is an
integer (`Maths.HowardIteration.IsMeanBias.exists_int_mul_mean`), and two distinct means differ by
at least `1 / (Q N²)` (`Maths.HowardIteration.IsMeanBias.le_abs_mean_sub`).  Within a basin the
bias difference of two vertices is a difference of sums of `w - η` along their plays to a common
vertex, so two distinct appraisals of moves into one basin differ by at least `1 / (Q N)`
(`Maths.HowardIteration.IsMeanBias.le_abs_appraisal_sub`).

**A bounded bias.**  The plays from two vertices of one basin meet within `N` moves each
(`Maths.HowardIteration.SameBasin.exists_lt_card`), and along a play the bias changes by at most
`2W` per move.  Subtracting from the bias its value at a representative of each basin
(`Maths.HowardIteration.normalizedBias`) gives a mean–bias pair bounded by `4NW`
(`Maths.HowardIteration.abs_normalizedBias_le`) for which the same moves lexicographically dominate
(`Maths.HowardIteration.LexDominates.normalize`).

**The discount.**  With these, the explicit comparisons of
`Maths.HowardIteration.discountedMoveValue_lt_of_mean_lt` and
`Maths.HowardIteration.discountedMoveValue_lt_of_sameBasin` hold whenever
`(1 - γ) · 25 Q N³ W < 1` and `W ≥ 1`
(`Maths.HowardIteration.discountedMoveValue_lt_of_lexDominates_of_int`), and a lexicographic run
is a run of Howard's rule for every such discount
(`Maths.HowardIteration.isRun_of_lexDominates_of_int`).  So `1 - γ` needs
`log₂ (25 Q N³ W)` bits, polynomial in `N` and the bits of the weights.

**The perturbation.**  For tie-breaking weights `χ` with `|χ| ≤ X`, a comparison of
lexicographic keys for `w`, strict or decided by the appraisals for `χ`, gives lexicographic
domination for `w + δχ` whenever `0 < δ` and `δ · 6 Q N² X < 1`
(`Maths.HowardIteration.lexDominates_add_smul_of_int`).

## Main definitions

* `Maths.HowardIteration.basinRep`: a representative of the basin of a vertex.
* `Maths.HowardIteration.normalizedBias`: the bias minus its value at the representative of the
  basin.

## Main results

* `Maths.HowardIteration.exists_lt_card_iterate_eq`: every iterate of a self-map of a finite type
  is one of the first `N` iterates.
* `Maths.HowardIteration.SameBasin.exists_lt_card`: plays of one basin meet within `N` moves each.
* `Maths.HowardIteration.IsMeanBias.normalize`, `Maths.HowardIteration.abs_normalizedBias_le`,
  `Maths.HowardIteration.LexDominates.normalize`: a mean–bias pair with bias at most `4NW`.
* `Maths.HowardIteration.IsMeanBias.le_abs_mean_sub` and
  `Maths.HowardIteration.IsMeanBias.le_abs_appraisal_sub`: **the gaps `1 / (Q N²)` and
  `1 / (Q N)`**.
* `Maths.HowardIteration.discountedMoveValue_lt_of_lexDominates_of_int` and
  `Maths.HowardIteration.isRun_of_lexDominates_of_int`: **an explicit discount**.
* `Maths.HowardIteration.lexDominates_add_smul_of_int`: **an explicit perturbation**.

## Tags

Howard's algorithm, policy iteration, discounted problem, Blackwell optimality, perturbation,
bit length, gain, bias
-/

@[expose] public section

noncomputable section

namespace Maths.HowardIteration

open Finset Function EdgeGraph EdgeGraph.PositionalStrategy

universe uV uE

variable {V : Type uV} {E : Type uE} {G : EdgeGraph V E}

/-! ### Plays in a finite set -/

/-- **Every iterate is an early iterate.**  In a finite type with `N` elements, every iterate of a
self-map at a point equals one of its first `N` iterates. -/
theorem exists_lt_card_iterate_eq {α : Type*} [Fintype α] (f : α → α) (x : α) (j : ℕ) :
    ∃ i < Fintype.card α, f^[j] x = f^[i] x := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases hj : j < Fintype.card α
    · exact ⟨j, hj, rfl⟩
    push Not at hj
    have key : ∀ a b : ℕ, a < b → b ≤ Fintype.card α → f^[a] x = f^[b] x →
        ∃ i < Fintype.card α, f^[j] x = f^[i] x := by
      intro a b hab hb heq
      obtain ⟨i, hi, hji⟩ := ih (j - b + a) (by omega)
      refine ⟨i, hi, ?_⟩
      calc f^[j] x = f^[j - b] (f^[b] x) := by
            rw [← iterate_add_apply, Nat.sub_add_cancel (by omega)]
        _ = f^[j - b] (f^[a] x) := by rw [heq]
        _ = f^[j - b + a] x := by rw [iterate_add_apply]
        _ = f^[i] x := hji
    obtain ⟨a, b, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (Fintype.card α + 1) => f^[i] x) (by simp)
    have ha := Nat.lt_succ_iff.1 a.isLt
    have hb := Nat.lt_succ_iff.1 b.isLt
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hne) with hab | hab
    · exact key a b hab hb heq
    · exact key b a hab ha heq.symm

/-- **Plays of one basin meet early.**  If the plays from two vertices meet, they meet after fewer
than `N` moves each. -/
theorem SameBasin.exists_lt_card [Fintype V] {choice : G.PositionalStrategy} {v v' : V}
    (h : SameBasin choice v v') :
    ∃ m < Fintype.card V, ∃ n < Fintype.card V, choice.next^[m] v = choice.next^[n] v' := by
  obtain ⟨m, n, hmn⟩ := h
  obtain ⟨m', hm', hm⟩ := exists_lt_card_iterate_eq choice.next v m
  obtain ⟨n', hn', hn⟩ := exists_lt_card_iterate_eq choice.next v' n
  exact ⟨m', hm', n', hn', by rw [← hm, hmn, hn]⟩

/-! ### Basins and their representatives -/

/-- Every vertex lies in its own basin. -/
theorem sameBasin_refl (choice : G.PositionalStrategy) (v : V) : SameBasin choice v v :=
  ⟨0, 0, rfl⟩

/-- Lying in one basin is symmetric. -/
theorem SameBasin.symm {choice : G.PositionalStrategy} {v v' : V} (h : SameBasin choice v v') :
    SameBasin choice v' v :=
  let ⟨m, n, hmn⟩ := h
  ⟨n, m, hmn.symm⟩

/-- Lying in one basin is transitive: once two plays meet they agree from then on. -/
theorem SameBasin.trans {choice : G.PositionalStrategy} {u v w : V} (h : SameBasin choice u v)
    (h' : SameBasin choice v w) : SameBasin choice u w := by
  obtain ⟨a, b, hab⟩ := h
  obtain ⟨c, e, hce⟩ := h'
  refine ⟨c + a, b + e, ?_⟩
  rw [iterate_add_apply, hab, ← iterate_add_apply, add_comm c b, iterate_add_apply, hce,
    ← iterate_add_apply]

/-- A vertex and its successor lie in one basin. -/
theorem sameBasin_next (choice : G.PositionalStrategy) (v : V) :
    SameBasin choice (choice.next v) v :=
  ⟨0, 1, rfl⟩

/-- The equivalence relation of lying in one basin. -/
def basinSetoid (choice : G.PositionalStrategy) : Setoid V where
  r := SameBasin choice
  iseqv := ⟨sameBasin_refl choice, SameBasin.symm, SameBasin.trans⟩

/-- A representative of the basin of a vertex. -/
def basinRep (choice : G.PositionalStrategy) (v : V) : V :=
  (Quotient.mk (basinSetoid choice) v).out

/-- A vertex lies in the basin of its representative. -/
theorem sameBasin_basinRep (choice : G.PositionalStrategy) (v : V) :
    SameBasin choice v (basinRep choice v) :=
  SameBasin.symm (Quotient.mk_out (s := basinSetoid choice) v)

/-- Vertices of one basin have the same representative. -/
theorem basinRep_eq_of_sameBasin {choice : G.PositionalStrategy} {v v' : V}
    (h : SameBasin choice v v') : basinRep choice v = basinRep choice v' :=
  congrArg Quotient.out (Quotient.sound (s := basinSetoid choice) h)

/-! ### Biases along plays -/

section Bias

variable {weight : E → ℝ} {choice : G.PositionalStrategy} {mean bias : V → ℝ}

variable (choice) in
/-- The bias minus its value at the representative of the basin. -/
def normalizedBias (bias : V → ℝ) (v : V) : ℝ :=
  bias v - bias (basinRep choice v)

/-- The normalized bias is a bias for the same mean. -/
theorem IsMeanBias.normalize (h : IsMeanBias weight choice mean bias) :
    IsMeanBias weight choice mean (normalizedBias choice bias) where
  mean_next := h.mean_next
  bias_eq v := by
    simp only [normalizedBias]
    rw [basinRep_eq_of_sameBasin (sameBasin_next choice v), h.bias_eq v]
    ring

/-- Lexicographic domination does not depend on the bias normalized basin by basin. -/
theorem LexDominates.normalize {e e' : E} (h : LexDominates weight choice mean bias e e') :
    LexDominates weight choice mean (normalizedBias choice bias) e e' := by
  rcases h with h | ⟨hb, ha⟩
  · exact Or.inl h
  · refine Or.inr ⟨hb, ?_⟩
    have hrep := basinRep_eq_of_sameBasin hb
    simp only [appraisal, normalizedBias] at ha ⊢
    rw [hrep]
    linarith

/-- Along the play, the bias drops by the sum of the weights minus the mean. -/
theorem IsMeanBias.bias_sub_bias_iterate (h : IsMeanBias weight choice mean bias) (k : ℕ)
    (v : V) : bias v - bias (choice.next^[k] v) =
      ∑ i ∈ range k, (weight (choice.playEdge v i) - mean v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ← ih, iterate_succ_apply', h.bias_eq (choice.next^[k] v), h.mean_iterate]
    simp only [playEdge, playVertex]
    ring

/-- The mean is at most the largest absolute weight. -/
theorem IsMeanBias.abs_mean_le [Fintype V] (h : IsMeanBias weight choice mean bias) {W : ℝ}
    (hW : ∀ e, |weight e| ≤ W) (v : V) : |mean v| ≤ W := by
  have hpos : (0 : ℝ) < choice.cycleLength v := by exact_mod_cast cycleLength_pos choice v
  rw [h.mean_eq_cycleMean, cycleMean, cycleWeight, abs_div, Nat.abs_cast, div_le_iff₀ hpos]
  calc |∑ k ∈ range (choice.cycleLength v), weight (choice.playEdge (choice.cycleBase v) k)|
      ≤ ∑ k ∈ range (choice.cycleLength v), |weight (choice.playEdge (choice.cycleBase v) k)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ range (choice.cycleLength v), W := sum_le_sum fun _ _ => hW _
    _ = W * choice.cycleLength v := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

/-- Along `k` moves of the play the bias changes by at most `2kW`. -/
theorem IsMeanBias.abs_bias_sub_bias_iterate_le [Fintype V]
    (h : IsMeanBias weight choice mean bias) {W : ℝ} (hW : ∀ e, |weight e| ≤ W) (k : ℕ)
    (v : V) : |bias v - bias (choice.next^[k] v)| ≤ k * (2 * W) := by
  rw [h.bias_sub_bias_iterate]
  calc _ ≤ ∑ i ∈ range k, |weight (choice.playEdge v i) - mean v| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ range k, 2 * W := sum_le_sum fun i _ =>
        (abs_sub _ _).trans (by linarith [hW (choice.playEdge v i), h.abs_mean_le hW v])
    _ = k * (2 * W) := by rw [sum_const, card_range, nsmul_eq_mul]

/-- If the plays from two vertices meet after `m` and `n` moves, their biases differ by at most
`2 (m + n) W`. -/
theorem IsMeanBias.abs_bias_sub_le_of_iterate_eq [Fintype V]
    (h : IsMeanBias weight choice mean bias) {W : ℝ} (hW : ∀ e, |weight e| ≤ W) {m n : ℕ}
    {v v' : V} (hmn : choice.next^[m] v = choice.next^[n] v') :
    |bias v - bias v'| ≤ (m + n) * (2 * W) := by
  have h1 := h.abs_bias_sub_bias_iterate_le hW m v
  have h2 := h.abs_bias_sub_bias_iterate_le hW n v'
  rw [hmn] at h1
  calc |bias v - bias v'| = |(bias v - bias (choice.next^[n] v')) -
        (bias v' - bias (choice.next^[n] v'))| := by ring_nf
    _ ≤ |bias v - bias (choice.next^[n] v')| + |bias v' - bias (choice.next^[n] v')| :=
        abs_sub _ _
    _ ≤ m * (2 * W) + n * (2 * W) := add_le_add h1 h2
    _ = (m + n) * (2 * W) := by ring

/-- **The normalized bias is bounded**: by `4NW` on `N` vertices, for weights at most `W` in
absolute value. -/
theorem abs_normalizedBias_le [Fintype V] (h : IsMeanBias weight choice mean bias) {W : ℝ}
    (hW : ∀ e, |weight e| ≤ W) (v : V) :
    |normalizedBias choice bias v| ≤ 4 * Fintype.card V * W := by
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW (choice v).1)
  obtain ⟨m, hm, n, hn, hmn⟩ := (sameBasin_basinRep choice v).exists_lt_card
  have hle := h.abs_bias_sub_le_of_iterate_eq hW hmn
  have hmn' : (m + n : ℝ) ≤ 2 * Fintype.card V := by
    have : m + n ≤ 2 * Fintype.card V := by omega
    exact_mod_cast this
  calc |normalizedBias choice bias v| ≤ (m + n) * (2 * W) := hle
    _ ≤ 2 * Fintype.card V * (2 * W) := by gcongr
    _ = 4 * Fintype.card V * W := by ring

end Bias

/-! ### Gaps for weights of bounded denominator -/

section Gaps

variable {weight : E → ℝ} {choice : G.PositionalStrategy} {mean bias : V → ℝ} {Q : ℕ}

/-- A nonzero number whose multiple by `c > 0` is an integer is at least `1 / c` in absolute
value. -/
theorem one_div_le_abs_of_mul_eq_int {c x : ℝ} (hc : 0 < c) (hx : x ≠ 0)
    (hint : ∃ z : ℤ, c * x = z) : 1 / c ≤ |x| := by
  obtain ⟨z, hz⟩ := hint
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero, mul_eq_zero] at hz
    rcases hz with h | h
    · exact hc.ne' h
    · exact hx h
  have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz0
  rw [← hz, abs_mul, abs_of_pos hc] at h1
  rw [div_le_iff₀ hc]
  linarith

/-- **The mean has a bounded denominator.**  For weights in `(1/Q) ℤ`, `Q k η` is an integer for
the length `k` of the closed walk reached by the play. -/
theorem IsMeanBias.exists_int_mul_mean [Fintype V] (h : IsMeanBias weight choice mean bias)
    (hint : ∀ e, ∃ z : ℤ, (Q : ℝ) * weight e = z) (v : V) :
    ∃ s : ℤ, (Q * choice.cycleLength v : ℝ) * mean v = s := by
  choose z hz using hint
  have hlen : (choice.cycleLength v : ℝ) ≠ 0 := by
    exact_mod_cast (cycleLength_pos choice v).ne'
  refine ⟨∑ k ∈ range (choice.cycleLength v), z (choice.playEdge (choice.cycleBase v) k), ?_⟩
  rw [h.mean_eq_cycleMean, cycleMean, cycleWeight, Int.cast_sum]
  rw [mul_assoc, mul_div_cancel₀ _ hlen, mul_sum]
  exact sum_congr rfl fun k _ => hz _

/-- **Distinct means are `1 / (Q N²)` apart** for weights in `(1/Q) ℤ` on `N` vertices. -/
theorem IsMeanBias.le_abs_mean_sub [Fintype V] (h : IsMeanBias weight choice mean bias)
    (hQ : 0 < Q) (hint : ∀ e, ∃ z : ℤ, (Q : ℝ) * weight e = z) {v v' : V}
    (hne : mean v ≠ mean v') : 1 / (Q * Fintype.card V ^ 2 : ℝ) ≤ |mean v - mean v'| := by
  obtain ⟨s, hs⟩ := h.exists_int_mul_mean hint v
  obtain ⟨s', hs'⟩ := h.exists_int_mul_mean hint v'
  set k := choice.cycleLength v
  set k' := choice.cycleLength v'
  have hk : (0 : ℝ) < k := by exact_mod_cast cycleLength_pos choice v
  have hk' : (0 : ℝ) < k' := by exact_mod_cast cycleLength_pos choice v'
  have hkN : (k : ℝ) ≤ Fintype.card V := by exact_mod_cast cycleLength_le_card choice v
  have hkN' : (k' : ℝ) ≤ Fintype.card V := by exact_mod_cast cycleLength_le_card choice v'
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hgap := one_div_le_abs_of_mul_eq_int (c := Q * k * k') (by positivity)
    (sub_ne_zero.2 hne) ⟨k' * s - k * s', by push_cast; linear_combination k' * hs - k * hs'⟩
  refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) hgap
  calc (Q : ℝ) * k * k' ≤ Q * Fintype.card V * Fintype.card V := by gcongr
    _ = Q * Fintype.card V ^ 2 := by ring

/-- **Distinct appraisals into one basin are `1 / (Q N)` apart** for weights in `(1/Q) ℤ` on `N`
vertices. -/
theorem IsMeanBias.le_abs_appraisal_sub [Fintype V] (h : IsMeanBias weight choice mean bias)
    (hQ : 0 < Q) (hint : ∀ e, ∃ z : ℤ, (Q : ℝ) * weight e = z) {e e' : E}
    (hb : SameBasin choice (G.target e) (G.target e'))
    (hne : appraisal G weight mean bias e ≠ appraisal G weight mean bias e') :
    1 / (Q * Fintype.card V : ℝ) ≤
      |appraisal G weight mean bias e - appraisal G weight mean bias e'| := by
  obtain ⟨m, n, hmn⟩ := hb
  set t := G.target e
  set t' := G.target e'
  have hmean : mean t = mean t' := h.mean_eq_of_sameBasin ⟨m, n, hmn⟩
  obtain ⟨s, hs⟩ := h.exists_int_mul_mean hint t
  have hint' := hint
  choose z hz using hint'
  set S := ∑ i ∈ range m, weight (choice.playEdge t i)
  set S' := ∑ i ∈ range n, weight (choice.playEdge t' i)
  have hS : (Q : ℝ) * S = ((∑ i ∈ range m, z (choice.playEdge t i) : ℤ) : ℝ) := by
    rw [Int.cast_sum, mul_sum]
    exact sum_congr rfl fun i _ => hz _
  have hS' : (Q : ℝ) * S' = ((∑ i ∈ range n, z (choice.playEdge t' i) : ℤ) : ℝ) := by
    rw [Int.cast_sum, mul_sum]
    exact sum_congr rfl fun i _ => hz _
  have hx : bias t - bias t' = S - m * mean t - (S' - n * mean t) := by
    have h1 := h.bias_sub_bias_iterate m t
    have h2 := h.bias_sub_bias_iterate n t'
    rw [hmn] at h1
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at h1 h2
    rw [← hmean] at h2
    linarith
  have hA : appraisal G weight mean bias e - appraisal G weight mean bias e' =
      weight e - weight e' + (S - S') - (m - n) * mean t := by
    simp only [appraisal]
    change weight e - mean t + bias t - (weight e' - mean t' + bias t') = _
    rw [← hmean]
    linear_combination hx
  set k := choice.cycleLength t
  have hk : (0 : ℝ) < k := by exact_mod_cast cycleLength_pos choice t
  have hkN : (k : ℝ) ≤ Fintype.card V := by exact_mod_cast cycleLength_le_card choice t
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hgap := one_div_le_abs_of_mul_eq_int (c := Q * k) (by positivity) (sub_ne_zero.2 hne)
    ⟨k * (z e - z e' + ∑ i ∈ range m, z (choice.playEdge t i) -
      ∑ i ∈ range n, z (choice.playEdge t' i)) - (m - n) * s, by
      push_cast at hs hS hS' ⊢
      linear_combination (Q * k : ℝ) * hA + (k : ℝ) * hz e - (k : ℝ) * hz e' + (k : ℝ) * hS -
        (k : ℝ) * hS' - ((m : ℝ) - n) * hs⟩
  refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) hgap
  gcongr

end Gaps

/-! ### An explicit discount -/

section Discount

variable {weight : E → ℝ} {Q : ℕ} {W : ℝ}

/-- **An explicit discount decides lexicographic domination.**  Let the weights lie in `(1/Q) ℤ`
and be at most `W ≥ 1` in absolute value, on `N` vertices.  If a move lexicographically dominates
another for a mean–bias pair of a positional strategy, its discounted value is the larger one for
every discount `0 < γ < 1` with `(1 - γ) · 25 Q N³ W < 1`. -/
theorem discountedMoveValue_lt_of_lexDominates_of_int [Fintype V] {choice : G.PositionalStrategy}
    {mean bias : V → ℝ} (h : IsMeanBias weight choice mean bias) (hQ : 0 < Q)
    (hint : ∀ e, ∃ z : ℤ, (Q : ℝ) * weight e = z) (hW : ∀ e, |weight e| ≤ W) (hW1 : 1 ≤ W)
    {e e' : E} (hlex : LexDominates weight choice mean bias e e') {discount : ℝ}
    (hpos : 0 < discount) (hlt : discount < 1)
    (hclose : (1 - discount) * (25 * Q * Fintype.card V ^ 3 * W) < 1) :
    choice.discountedMoveValue weight discount e' <
      choice.discountedMoveValue weight discount e := by
  set N := Fintype.card V
  have hN : (1 : ℝ) ≤ N := by
    have : 0 < N := Fintype.card_pos_iff.2 ⟨G.target e⟩
    exact_mod_cast this
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hsub : 0 < 1 - discount := by linarith
  have h' := h.normalize
  have hM := abs_normalizedBias_le h hW
  set x' := normalizedBias choice bias
  have hNW : (1 : ℝ) ≤ N * W := by nlinarith
  rcases hlex.normalize with hm | ⟨hb, ha⟩
  · -- different means: the gap `1 / (Q N²)`
    have hgap := h.le_abs_mean_sub hQ hint hm.ne'
    rw [abs_of_pos (sub_pos.2 hm)] at hgap
    refine discountedMoveValue_lt_of_mean_lt h' hM hpos hlt ?_
    have hA : |appraisal G weight mean x' e - appraisal G weight mean x' e'| ≤ 4 * W + 8 * N * W
        := by
      have h1 := abs_le.1 (hW e)
      have h2 := abs_le.1 (hW e')
      have h3 := abs_le.1 (h.abs_mean_le hW (G.target e))
      have h4 := abs_le.1 (h.abs_mean_le hW (G.target e'))
      have h5 := abs_le.1 (hM (G.target e))
      have h6 := abs_le.1 (hM (G.target e'))
      rw [abs_le]
      simp only [appraisal]
      constructor <;> linarith
    have hK : |appraisal G weight mean x' e - appraisal G weight mean x' e'| +
        2 * (4 * N * W) + 1 ≤ 21 * N * W := by nlinarith
    have hkey : (1 - discount) * (21 * N * W) * (Q * N ^ 2) < 1 := by
      have : (1 - discount) * (21 * N * W) * (Q * N ^ 2) ≤
          (1 - discount) * (25 * Q * N ^ 3 * W) := by
        have : (0 : ℝ) ≤ (1 - discount) * (Q * N ^ 3 * W) := by positivity
        nlinarith
      linarith
    have hkey' : (1 - discount) * (21 * N * W) < 1 / (Q * N ^ 2) := by
      rw [lt_div_iff₀ (by positivity)]
      exact hkey
    calc (1 - discount) * (|appraisal G weight mean x' e - appraisal G weight mean x' e'| +
          2 * (4 * N * W) + 1) ≤ (1 - discount) * (21 * N * W) := by gcongr
      _ < 1 / (Q * N ^ 2) := hkey'
      _ ≤ _ := hgap
  · -- one basin: the gap `1 / (Q N)`
    obtain ⟨m, hm, n, hn, hmn⟩ := hb.exists_lt_card
    have hgap := h'.le_abs_appraisal_sub hQ hint hb ha.ne'
    rw [abs_of_pos (sub_pos.2 ha)] at hgap
    refine discountedMoveValue_lt_of_sameBasin h' hM hpos hlt hmn ?_
    have hmn' : (m + n : ℝ) ≤ 2 * N := by
      have : m + n ≤ 2 * N := by omega
      exact_mod_cast this
    have hC : (m + n : ℝ) * (2 * (4 * N * W)) + 2 * (4 * N * W) + 1 ≤ 25 * N ^ 2 * W := by
      have : (m + n : ℝ) * (2 * (4 * N * W)) ≤ 2 * N * (2 * (4 * N * W)) := by
        have : (0 : ℝ) ≤ 2 * (4 * N * W) := by positivity
        nlinarith
      nlinarith
    have hkey : (1 - discount) * (25 * N ^ 2 * W) * (Q * N) < 1 := by
      have : (1 - discount) * (25 * N ^ 2 * W) * (Q * N) =
          (1 - discount) * (25 * Q * N ^ 3 * W) := by ring
      linarith
    have hkey' : (1 - discount) * (25 * N ^ 2 * W) < 1 / (Q * N) := by
      rw [lt_div_iff₀ (by positivity)]
      exact hkey
    calc (1 - discount) * ((m + n : ℝ) * (2 * (4 * N * W)) + 2 * (4 * N * W) + 1)
        ≤ (1 - discount) * (25 * N ^ 2 * W) := by gcongr
      _ < 1 / (Q * N) := hkey'
      _ ≤ _ := hgap

/-- **Lexicographic runs are runs of Howard's rule for an explicit discount.**  Under the
hypotheses of `Maths.HowardIteration.eventually_isRun_of_lexDominates`, with weights in
`(1/Q) ℤ` of absolute value at most `W ≥ 1` on `N` vertices, the strategies form a run of Howard's
rule for the discounted problem with `n` forced steps, and no vertex has an improving move for
`choice n`, for every discount `0 < γ < 1` with `(1 - γ) · 25 Q N³ W < 1`. -/
theorem isRun_of_lexDominates_of_int [Fintype V] [Finite E]
    {choice : ℕ → G.PositionalStrategy} {mean bias : ℕ → V → ℝ} {n : ℕ}
    (h : ∀ t ≤ n, IsMeanBias weight (choice t) (mean t) (bias t))
    (hlex : ∀ t < n, ∀ edge, edge ≠ (choice (t + 1) (G.source edge)).1 →
      LexDominates weight (choice t) (mean t) (bias t) (choice (t + 1) (G.source edge)).1 edge)
    (hstop : ∀ edge, edge ≠ (choice n (G.source edge)).1 →
      LexDominates weight (choice n) (mean n) (bias n) (choice n (G.source edge)).1 edge)
    (hne : ∀ t < n, choice (t + 1) ≠ choice t) (hQ : 0 < Q)
    (hint : ∀ e, ∃ z : ℤ, (Q : ℝ) * weight e = z) (hW : ∀ e, |weight e| ≤ W) (hW1 : 1 ≤ W)
    {discount : ℝ} (hpos : 0 < discount) (hlt : discount < 1)
    (hclose : (1 - discount) * (25 * Q * Fintype.card V ^ 3 * W) < 1) :
    DiscountedHoward.IsRun weight discount choice n ∧
      (∀ t < n, DiscountedHoward.IsForcedStep weight discount (choice t) (choice (t + 1))) ∧
      ∀ vertex, ¬DiscountedHoward.HasImprovingMove weight discount (choice n) vertex :=
  isRun_of_forall_discountedMoveValue_lt hpos hlt
    (fun t ht edge hedge => discountedMoveValue_lt_of_lexDominates_of_int (h t ht.le) hQ hint hW
      hW1 (hlex t ht edge hedge) hpos hlt hclose)
    (fun edge hedge => discountedMoveValue_lt_of_lexDominates_of_int (h n le_rfl) hQ hint hW hW1
      (hstop edge hedge) hpos hlt hclose) hne

end Discount

/-! ### An explicit perturbation -/

section Perturbation

variable {weight weight' : E → ℝ} {choice : G.PositionalStrategy} {mean bias mean' bias' : V → ℝ}
  {Q : ℕ} {X : ℝ}

/-- **An explicit perturbation breaks ties by its own appraisals.**  Let `η, x` be a mean–bias
pair for weights `w` in `(1/Q) ℤ` of a positional strategy on `N` vertices whose closed walks have
pairwise distinct means, and `η', x'` one for weights `χ` with `|χ| ≤ X`.  If the move `e` has a
larger key than `e'` for `w`, or the same key and a larger appraisal for `χ`, then `e`
lexicographically dominates `e'` for `w + δχ` and the pair `η + δη'`, `x + δx'`, for every
`δ > 0` with `δ · 6 Q N² X < 1`. -/
theorem lexDominates_add_smul_of_int [Fintype V] (h : IsMeanBias weight choice mean bias)
    (hdistinct : HasDistinctCycleMeans weight choice) (h' : IsMeanBias weight' choice mean' bias')
    (hQ : 0 < Q) (hint : ∀ e, ∃ z : ℤ, (Q : ℝ) * weight e = z) (hX : ∀ e, |weight' e| ≤ X)
    {δ : ℝ} (hδ : 0 < δ) (hsmall : δ * (6 * Q * Fintype.card V ^ 2 * X) < 1) {e e' : E}
    (hlex : lexKey G weight mean bias e' < lexKey G weight mean bias e ∨
      lexKey G weight mean bias e' = lexKey G weight mean bias e ∧
        appraisal G weight' mean' bias' e' < appraisal G weight' mean' bias' e) :
    LexDominates (fun f => weight f + δ * weight' f) choice
      (fun v => mean v + δ * mean' v) (fun v => bias v + δ * bias' v) e e' := by
  set N := Fintype.card V
  have hN : (1 : ℝ) ≤ N := by
    have : 0 < N := Fintype.card_pos_iff.2 ⟨G.target e⟩
    exact_mod_cast this
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hX0 : 0 ≤ X := (abs_nonneg _).trans (hX e)
  have happ : appraisal G weight mean bias e' + δ * appraisal G weight' mean' bias' e' <
      appraisal G weight mean bias e + δ * appraisal G weight' mean' bias' e →
      appraisal G (fun f => weight f + δ * weight' f) (fun v => mean v + δ * mean' v)
          (fun v => bias v + δ * bias' v) e' <
        appraisal G (fun f => weight f + δ * weight' f) (fun v => mean v + δ * mean' v)
          (fun v => bias v + δ * bias' v) e := fun hδ' => by
    rw [appraisal_add_smul, appraisal_add_smul]
    exact hδ'
  rcases hlex with hlt | ⟨heq, hχ⟩
  · rcases lexKey_lt_lexKey_iff.1 hlt with hmean | ⟨hmean, hlt'⟩
    · -- the means differ by at least `1 / (Q N²)`
      left
      have hgap := h.le_abs_mean_sub hQ hint hmean.ne'
      rw [abs_of_pos (sub_pos.2 hmean)] at hgap
      have h1 := abs_le.1 (h'.abs_mean_le hX (G.target e))
      have h2 := abs_le.1 (h'.abs_mean_le hX (G.target e'))
      have hkey : δ * (2 * X) < 1 / (Q * N ^ 2) := by
        rw [lt_div_iff₀ (by positivity)]
        have : δ * (2 * X) * (Q * N ^ 2) ≤ δ * (6 * Q * N ^ 2 * X) := by
          have : 0 ≤ δ * (Q * N ^ 2 * X) := by positivity
          nlinarith
        linarith
      have h3 : δ * (mean' (G.target e') - mean' (G.target e)) ≤ δ * (2 * X) :=
        mul_le_mul_of_nonneg_left (by linarith) hδ.le
      change mean (G.target e') + δ * mean' (G.target e') <
        mean (G.target e) + δ * mean' (G.target e)
      linarith
    · -- equal means: one basin, and the appraisals differ by at least `1 / (Q N)`
      have hbasin := h.sameBasin_of_hasDistinctCycleMeans hdistinct hmean.symm
      refine Or.inr ⟨hbasin, happ ?_⟩
      have hgap := h.le_abs_appraisal_sub hQ hint hbasin hlt'.ne'
      rw [abs_of_pos (sub_pos.2 hlt')] at hgap
      obtain ⟨m, hm, n, hn, hmn⟩ := hbasin.exists_lt_card
      have hb := abs_le.1 (h'.abs_bias_sub_le_of_iterate_eq hX hmn)
      have hmean' : mean' (G.target e) = mean' (G.target e') := h'.mean_eq_of_sameBasin hbasin
      have hmn' : (m + n : ℝ) ≤ 2 * N := by
        have : m + n ≤ 2 * N := by omega
        exact_mod_cast this
      have hc1 := abs_le.1 (hX e)
      have hc2 := abs_le.1 (hX e')
      have hc : appraisal G weight' mean' bias' e' - appraisal G weight' mean' bias' e ≤
          6 * N * X := by
        simp only [appraisal]
        rw [hmean']
        have : (m + n : ℝ) * (2 * X) ≤ 2 * N * (2 * X) := by
          have : (0 : ℝ) ≤ 2 * X := by positivity
          nlinarith
        nlinarith
      have hkey : δ * (6 * N * X) < 1 / (Q * N) := by
        rw [lt_div_iff₀ (by positivity)]
        have : δ * (6 * N * X) * (Q * N) = δ * (6 * Q * N ^ 2 * X) := by ring
        linarith
      have h3 : δ * (appraisal G weight' mean' bias' e' - appraisal G weight' mean' bias' e) ≤
          δ * (6 * N * X) := mul_le_mul_of_nonneg_left hc hδ.le
      linarith
  · -- a tie of the keys, broken by the appraisals for `χ`
    simp only [lexKey, toLex_inj, Prod.mk.injEq] at heq
    have hbasin := h.sameBasin_of_hasDistinctCycleMeans hdistinct heq.1.symm
    refine Or.inr ⟨hbasin, happ ?_⟩
    have : δ * appraisal G weight' mean' bias' e' < δ * appraisal G weight' mean' bias' e :=
      mul_lt_mul_of_pos_left hχ hδ
    linarith [heq.2]

end Perturbation

end Maths.HowardIteration

end
