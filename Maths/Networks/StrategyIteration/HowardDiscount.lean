/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.StrategyIteration.HowardIteration
public import Maths.Networks.StrategyIteration.DiscountedValue

/-!
# Discounts close to one and the mean–bias pair

Let `π` be a positional strategy on a finite directed multigraph with real weights, with a
mean–bias pair `η, x` (`Maths.HowardIteration.IsMeanBias`), and let `V_γ` be its discounted value
(`Maths.EdgeGraph.PositionalStrategy.discountedValue`).  The *remainder*
`V_γ(v) - η v / (1 - γ) - x v` solves the discounted equation with the weights
`-(1 - γ) x (next v)`, so it is bounded by any bound `M` of `|x|` for `0 ≤ γ < 1`
(`Maths.HowardIteration.abs_discountedValue_sub_le`), and its difference between two vertices
whose plays meet after `m` and `n` moves is at most `2 (m + n) M (1 - γ)`
(`Maths.HowardIteration.abs_sub_discountedValue_sub_le`).  This is the part of Blackwell's
expansion `V_γ = η / (1 - γ) + x + κ + O(1 - γ)`, with `κ` constant on each *basin*, that the
comparisons below need: the remainder is bounded, and constant on each basin up to `O(1 - γ)`.
Here two vertices lie in one basin when their plays meet (`Maths.HowardIteration.SameBasin`); the
existence of the limit `κ` is not proved.

The discounted value of a move `e` to `t` is therefore
`η t / (1 - γ) + appraisal e + O(1)`, and the `O(1)` term agrees, up to `O(1 - γ)`, on targets
in one basin.  So a move *lexicographically dominates* another
(`Maths.HowardIteration.LexDominates`) when its target has a larger mean, or the targets lie in
one basin and its appraisal (`Maths.HowardIteration.appraisal`) is larger; then its discounted
value is the larger one for every discount close enough to `1`
(`Maths.HowardIteration.eventually_discountedMoveValue_lt`).  When the closed walks of the
strategy have pairwise distinct means, targets of equal mean lie in one basin, and lexicographic
domination is the lexicographic order of `(target mean, appraisal)`
(`Maths.HowardIteration.IsMeanBias.lexDominates_of_hasDistinctCycleMeans`).  Finitely many
comparisons by lexicographic domination hold at once for all discounts close to `1`
(`Maths.HowardIteration.eventually_forall_discountedMoveValue_lt`), in particular for one
discount `γ ∈ (0, 1)` (`Maths.HowardIteration.exists_forall_discountedMoveValue_lt`).

**Lexicographic runs.**  If every strategy of a sequence takes, at every vertex, the move of the
next strategy, and that move lexicographically dominates every other move out of the vertex, the
last strategy dominating in the same way, then for every discount close enough to `1` the
sequence is a run of Howard's rule for the discounted problem, made of forced steps and stopping
at its last strategy (`Maths.HowardIteration.eventually_isRun_of_lexDominates`).

The two comparisons are explicit: for a bound `M` on the bias, targets of different means are
ordered once `(1 - γ) (|a - a'| + 2M + 1)` is below the gap of the means, where `a` and `a'` are
the appraisals (`Maths.HowardIteration.discountedMoveValue_lt_of_mean_lt`), and targets whose
plays meet after `m` and `n` moves once `(1 - γ) (2 (m + n) M + 2M + 1)` is below the gap of the
appraisals (`Maths.HowardIteration.discountedMoveValue_lt_of_sameBasin`).  The statements for
discounts close to `1` follow, and give no bound by themselves; bounds in terms of integer weights
are derived from the explicit comparisons in `Maths.Networks.StrategyIteration.HowardExplicit`.

## Main definitions

* `Maths.HowardIteration.SameBasin`: two vertices whose plays meet.
* `Maths.HowardIteration.LexDominates`: lexicographic domination of moves by target mean and
  appraisal.

## Main results

* `Maths.HowardIteration.abs_discountedValue_sub_le` and
  `Maths.HowardIteration.abs_sub_discountedValue_sub_le`: **the remainder of the discounted value
  near `γ = 1` is bounded, and nearly constant on each basin**.
* `Maths.HowardIteration.discountedMoveValue_lt_of_mean_lt` and
  `Maths.HowardIteration.discountedMoveValue_lt_of_sameBasin`: the two explicit comparisons, for
  `1 - γ` below a gap divided by a bound on the bias.
* `Maths.HowardIteration.eventually_discountedMoveValue_lt`: **lexicographic domination decides
  the discounted comparison for discounts close to `1`**.
* `Maths.HowardIteration.IsMeanBias.lexDominates_of_hasDistinctCycleMeans`: under distinct cycle
  means, lexicographic domination is the lexicographic order of target mean and appraisal.
* `Maths.HowardIteration.eventually_forall_discountedMoveValue_lt` and
  `Maths.HowardIteration.exists_forall_discountedMoveValue_lt`: finitely many comparisons at once.
* `Maths.HowardIteration.isRun_of_forall_discountedMoveValue_lt`: strict discounted comparisons
  along a sequence of strategies make a run of Howard's rule.
* `Maths.HowardIteration.eventually_isRun_of_lexDominates`: lexicographic runs are runs of
  Howard's rule for discounts close to `1`.

## References

* D. Blackwell, *Discrete dynamic programming*, Ann. Math. Statist. 33 (1962), 719-726.

## Tags

Blackwell expansion, Blackwell optimality, discounted problem, mean-payoff, gain, bias,
policy iteration, Howard's algorithm
-/

@[expose] public section

noncomputable section

namespace Maths.HowardIteration

open Filter Set Function EdgeGraph EdgeGraph.PositionalStrategy
open scoped Topology

universe uV uE

variable {V : Type uV} {E : Type uE} {G : EdgeGraph V E}

/-- Two vertices lie in the same *basin* of a positional strategy when their plays meet: some
vertex of the play from the first is a vertex of the play from the second. -/
def SameBasin (choice : G.PositionalStrategy) (vertex vertex' : V) : Prop :=
  ∃ m n, choice.next^[m] vertex = choice.next^[n] vertex'

variable (weight : E → ℝ)

/-- A move `edge` *lexicographically dominates* a move `edge'` for a mean–bias pair of a
positional strategy when the target of `edge` has a larger mean, or the two targets lie in one
basin and `edge` has a larger appraisal. -/
def LexDominates (choice : G.PositionalStrategy) (mean bias : V → ℝ) (edge edge' : E) : Prop :=
  mean (G.target edge') < mean (G.target edge) ∨
    SameBasin choice (G.target edge) (G.target edge') ∧
      appraisal G weight mean bias edge' < appraisal G weight mean bias edge

variable {weight}

/-- Vertices in one basin have the same mean. -/
theorem IsMeanBias.mean_eq_of_sameBasin {choice : G.PositionalStrategy} {mean bias : V → ℝ}
    (h : IsMeanBias weight choice mean bias) {vertex vertex' : V}
    (hbasin : SameBasin choice vertex vertex') : mean vertex = mean vertex' := by
  obtain ⟨m, n, hmn⟩ := hbasin
  rw [← h.mean_iterate m vertex, hmn, h.mean_iterate]

/-- **Distinct cycle means put targets of equal mean in one basin.**  If the closed walks of a
positional strategy have pairwise distinct means, two vertices of equal mean lie in one basin. -/
theorem IsMeanBias.sameBasin_of_hasDistinctCycleMeans [Fintype V] {choice : G.PositionalStrategy}
    {mean bias : V → ℝ} (h : IsMeanBias weight choice mean bias)
    (hdistinct : HasDistinctCycleMeans weight choice) {vertex vertex' : V}
    (hmean : mean vertex = mean vertex') : SameBasin choice vertex vertex' := by
  have hu := iterate_card_sub_one_mem_periodicPts choice.next vertex
  have hu' := iterate_card_sub_one_mem_periodicPts choice.next vertex'
  have hcycle : choice.cycleMean weight (choice.next^[Fintype.card V - 1] vertex) =
      choice.cycleMean weight (choice.next^[Fintype.card V - 1] vertex') := by
    rw [← h.mean_eq_cycleMean, ← h.mean_eq_cycleMean, h.mean_iterate, h.mean_iterate, hmean]
  obtain ⟨k, hk⟩ := hdistinct _ hu _ hu' hcycle
  exact ⟨k + (Fintype.card V - 1), Fintype.card V - 1, by rw [iterate_add_apply, hk]⟩

/-- Under distinct cycle means, lexicographic domination is the lexicographic order of
`(target mean, appraisal)`: a larger target mean, or an equal target mean and a larger
appraisal. -/
theorem IsMeanBias.lexDominates_of_hasDistinctCycleMeans [Fintype V]
    {choice : G.PositionalStrategy} {mean bias : V → ℝ} (h : IsMeanBias weight choice mean bias)
    (hdistinct : HasDistinctCycleMeans weight choice) {edge edge' : E}
    (hlex : mean (G.target edge') < mean (G.target edge) ∨
      mean (G.target edge') = mean (G.target edge) ∧
        appraisal G weight mean bias edge' < appraisal G weight mean bias edge) :
    LexDominates weight choice mean bias edge edge' :=
  hlex.imp_right fun ⟨hmean, happ⟩ =>
    ⟨h.sameBasin_of_hasDistinctCycleMeans hdistinct hmean.symm, happ⟩

/-! ### The expansion near `γ = 1` -/

section Expansion

variable [Finite V] {choice : G.PositionalStrategy} {mean bias : V → ℝ} {discount : ℝ}

/-- The remainder `V_γ(v) - η v / (1 - γ) - x v` solves the discounted equation with the weights
`-(1 - γ) x (next v)`. -/
theorem discountedValue_sub_eq (h : IsMeanBias weight choice mean bias)
    (hdiscount : |discount| < 1) (vertex : V) :
    choice.discountedValue weight discount vertex - mean vertex / (1 - discount) - bias vertex =
      discount * (choice.discountedValue weight discount (choice.next vertex) -
        mean (choice.next vertex) / (1 - discount) - bias (choice.next vertex)) +
        -((1 - discount) * bias (choice.next vertex)) := by
  have hne : 1 - discount ≠ 0 := by
    have := (abs_lt.1 hdiscount).2
    linarith
  rw [discountedValue_eq hdiscount choice vertex, h.bias_eq vertex, ← h.mean_next vertex]
  field_simp
  ring

/-- **The remainder is bounded.**  For `0 ≤ γ < 1` and a bound `M` of the bias, the remainder
`V_γ(v) - η v / (1 - γ) - x v` is at most `M` in absolute value. -/
theorem abs_discountedValue_sub_le (h : IsMeanBias weight choice mean bias)
    (hdiscount : 0 ≤ discount) (hdiscount' : discount < 1) {bound : ℝ}
    (hbound : ∀ vertex, |bias vertex| ≤ bound) (vertex : V) :
    |choice.discountedValue weight discount vertex - mean vertex / (1 - discount) -
      bias vertex| ≤ bound := by
  have habs : |discount| < 1 := by rwa [abs_of_nonneg hdiscount]
  have hpos : 0 < 1 - discount := by linarith
  have hle := abs_le_of_eq_mul_add (next := choice.next) habs
    (f := fun vertex => choice.discountedValue weight discount vertex -
      mean vertex / (1 - discount) - bias vertex)
    (g := fun vertex => -((1 - discount) * bias (choice.next vertex)))
    (bound := (1 - discount) * bound) (discountedValue_sub_eq h habs) (fun vertex => by
      rw [abs_neg, abs_mul, abs_of_pos hpos]
      exact mul_le_mul_of_nonneg_left (hbound _) hpos.le) vertex
  rwa [abs_of_nonneg hdiscount, mul_div_cancel_left₀ _ hpos.ne'] at hle

/-- Along the play, the remainder changes by at most `2 M (1 - γ)` per move. -/
theorem abs_discountedValue_sub_sub_iterate_le (h : IsMeanBias weight choice mean bias)
    (hdiscount : 0 ≤ discount) (hdiscount' : discount < 1) {bound : ℝ}
    (hbound : ∀ vertex, |bias vertex| ≤ bound) (k : ℕ) (vertex : V) :
    |(choice.discountedValue weight discount vertex - mean vertex / (1 - discount) -
      bias vertex) - (choice.discountedValue weight discount (choice.next^[k] vertex) -
        mean (choice.next^[k] vertex) / (1 - discount) - bias (choice.next^[k] vertex))| ≤
      k * (2 * bound * (1 - discount)) := by
  have habs : |discount| < 1 := by rwa [abs_of_nonneg hdiscount]
  have hpos : 0 < 1 - discount := by linarith
  set R : V → ℝ := fun vertex => choice.discountedValue weight discount vertex -
    mean vertex / (1 - discount) - bias vertex with hR
  have hstep : ∀ u, |R u - R (choice.next u)| ≤ 2 * bound * (1 - discount) := by
    intro u
    have heq : R u - R (choice.next u) =
        -((1 - discount) * (R (choice.next u) + bias (choice.next u))) := by
      have := discountedValue_sub_eq h habs u
      simp only [hR] at this ⊢
      rw [this]
      ring
    rw [heq, abs_neg, abs_mul, abs_of_pos hpos]
    have h1 := abs_discountedValue_sub_le h hdiscount hdiscount' hbound (choice.next u)
    have h2 := abs_add_le (R (choice.next u)) (bias (choice.next u))
    have h3 := hbound (choice.next u)
    nlinarith
  change |R vertex - R (choice.next^[k] vertex)| ≤ k * (2 * bound * (1 - discount))
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply']
    calc |R vertex - R (choice.next (choice.next^[k] vertex))|
        ≤ |R vertex - R (choice.next^[k] vertex)| +
          |R (choice.next^[k] vertex) - R (choice.next (choice.next^[k] vertex))| :=
          abs_sub_le _ _ _
      _ ≤ k * (2 * bound * (1 - discount)) + 2 * bound * (1 - discount) :=
          add_le_add ih (hstep _)
      _ = ((k + 1 : ℕ) : ℝ) * (2 * bound * (1 - discount)) := by
          push_cast
          ring

/-- **The remainder is nearly constant on a basin.**  If the plays from two vertices meet after
`m` and `n` moves, their remainders differ by at most `2 (m + n) M (1 - γ)`. -/
theorem abs_sub_discountedValue_sub_le (h : IsMeanBias weight choice mean bias)
    (hdiscount : 0 ≤ discount) (hdiscount' : discount < 1) {bound : ℝ}
    (hbound : ∀ vertex, |bias vertex| ≤ bound) {m n : ℕ} {vertex vertex' : V}
    (hmn : choice.next^[m] vertex = choice.next^[n] vertex') :
    |(choice.discountedValue weight discount vertex - mean vertex / (1 - discount) -
      bias vertex) - (choice.discountedValue weight discount vertex' -
        mean vertex' / (1 - discount) - bias vertex')| ≤
      (m + n) * (2 * bound * (1 - discount)) := by
  have h1 := abs_discountedValue_sub_sub_iterate_le h hdiscount hdiscount' hbound m vertex
  have h2 := abs_discountedValue_sub_sub_iterate_le h hdiscount hdiscount' hbound n vertex'
  rw [hmn] at h1
  rw [abs_sub_comm] at h2
  calc _ ≤ _ := abs_sub_le _ _ _
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by ring

omit [Finite V] in
/-- The discounted value of a move, as its target mean over `1 - γ`, plus its appraisal, plus
`γ` times the remainder at its target, minus `(1 - γ)` times the bias at its target. -/
theorem discountedMoveValue_eq (hdiscount : discount ≠ 1) (edge : E) :
    choice.discountedMoveValue weight discount edge =
      mean (G.target edge) / (1 - discount) + appraisal G weight mean bias edge +
        (discount * (choice.discountedValue weight discount (G.target edge) -
          mean (G.target edge) / (1 - discount) - bias (G.target edge)) -
          (1 - discount) * bias (G.target edge)) := by
  have hne : 1 - discount ≠ 0 := sub_ne_zero.2 (Ne.symm hdiscount)
  rw [discountedMoveValue, appraisal]
  field_simp
  ring

end Expansion

/-! ### Comparisons for discounts close to `1` -/

/-- A property holding on an interval `(1 - δ, 1)` of discounts in `(0, 1)` holds for all
discounts close enough to `1` from below. -/
private theorem eventually_nhdsLT_one {p : ℝ → Prop} {δ : ℝ} (hδ : 0 < δ)
    (hp : ∀ discount, 0 < discount → 1 - δ < discount → discount < 1 → p discount) :
    ∀ᶠ discount in 𝓝[<] 1, p discount := by
  have hmem : Ioo (max 0 (1 - δ)) 1 ∈ 𝓝[<] (1 : ℝ) :=
    Ioo_mem_nhdsLT (max_lt zero_lt_one (by linarith))
  filter_upwards [hmem] with discount hdiscount
  exact hp discount ((le_max_left _ _).trans_lt hdiscount.1)
    ((le_max_right _ _).trans_lt hdiscount.1) hdiscount.2

/-- A convex combination of two numbers bounded by `M` in absolute value, with the second
negated, is bounded by `M`. -/
private theorem abs_mul_sub_mul_le {discount a b bound : ℝ} (h0 : 0 ≤ discount)
    (h1 : discount ≤ 1) (ha : |a| ≤ bound) (hb : |b| ≤ bound) :
    |discount * a - (1 - discount) * b| ≤ bound := by
  have h1' : 0 ≤ 1 - discount := by linarith
  calc |discount * a - (1 - discount) * b| ≤ |discount * a| + |(1 - discount) * b| :=
        abs_sub _ _
    _ = discount * |a| + (1 - discount) * |b| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg h1']
    _ ≤ discount * bound + (1 - discount) * bound := by gcongr
    _ = bound := by ring

/-- **Targets of different means: the explicit comparison.**  Let `M` bound the bias.  If the
mean at the target of `e` exceeds the mean at the target of `e'` by more than
`(1 - γ) (|a - a'| + 2M + 1)`, where `a` and `a'` are the appraisals of the two moves, then `e`
has the larger discounted value at the discount `0 < γ < 1`. -/
theorem discountedMoveValue_lt_of_mean_lt [Finite V] {choice : G.PositionalStrategy}
    {mean bias : V → ℝ} (h : IsMeanBias weight choice mean bias) {bound : ℝ}
    (hbound : ∀ vertex, |bias vertex| ≤ bound) {discount : ℝ} (hpos : 0 < discount)
    (hlt : discount < 1) {edge edge' : E}
    (hclose : (1 - discount) * (|appraisal G weight mean bias edge -
        appraisal G weight mean bias edge'| + 2 * bound + 1) <
      mean (G.target edge) - mean (G.target edge')) :
    choice.discountedMoveValue weight discount edge' <
      choice.discountedMoveValue weight discount edge := by
  have hbound0 : 0 ≤ bound := (abs_nonneg _).trans (hbound (G.target edge))
  set K := |appraisal G weight mean bias edge - appraisal G weight mean bias edge'| +
    2 * bound + 1
  have hsub : 0 < 1 - discount := by linarith
  rw [discountedMoveValue_eq (mean := mean) (bias := bias) hlt.ne,
    discountedMoveValue_eq (mean := mean) (bias := bias) hlt.ne]
  have hE := abs_le.1 (abs_mul_sub_mul_le hpos.le hlt.le
    (abs_discountedValue_sub_le h hpos.le hlt hbound (G.target edge)) (hbound (G.target edge)))
  have hE' := abs_le.1 (abs_mul_sub_mul_le hpos.le hlt.le
    (abs_discountedValue_sub_le h hpos.le hlt hbound (G.target edge'))
    (hbound (G.target edge')))
  have hA := neg_abs_le (appraisal G weight mean bias edge - appraisal G weight mean bias edge')
  have hbig : K < (mean (G.target edge) - mean (G.target edge')) / (1 - discount) := by
    rw [lt_div_iff₀ hsub]
    linarith
  have hdiv : mean (G.target edge) / (1 - discount) - mean (G.target edge') / (1 - discount) =
      (mean (G.target edge) - mean (G.target edge')) / (1 - discount) := by ring
  linarith

/-- **Targets in one basin: the explicit comparison.**  Let `M` bound the bias, and let the plays
from the targets of `e` and `e'` meet after `m` and `n` moves.  If `e` has the larger appraisal,
by a gap `g`, then `e` has the larger discounted value for every discount `0 < γ < 1` with
`(1 - γ) (2 (m + n) M + 2M + 1) < g`. -/
theorem discountedMoveValue_lt_of_sameBasin [Finite V] {choice : G.PositionalStrategy}
    {mean bias : V → ℝ} (h : IsMeanBias weight choice mean bias) {bound : ℝ}
    (hbound : ∀ vertex, |bias vertex| ≤ bound) {discount : ℝ} (hpos : 0 < discount)
    (hlt : discount < 1) {edge edge' : E} {m n : ℕ}
    (hmn : choice.next^[m] (G.target edge) = choice.next^[n] (G.target edge'))
    (hclose : (1 - discount) * ((m + n : ℝ) * (2 * bound) + 2 * bound + 1) <
      appraisal G weight mean bias edge - appraisal G weight mean bias edge') :
    choice.discountedMoveValue weight discount edge' <
      choice.discountedMoveValue weight discount edge := by
  have hmean : mean (G.target edge) = mean (G.target edge') :=
    h.mean_eq_of_sameBasin ⟨m, n, hmn⟩
  have hsub : 0 < 1 - discount := by linarith
  rw [discountedMoveValue_eq (mean := mean) (bias := bias) hlt.ne,
    discountedMoveValue_eq (mean := mean) (bias := bias) hlt.ne, hmean]
  have hD := abs_sub_discountedValue_sub_le h hpos.le hlt hbound hmn
  rw [hmean] at hD
  set X := choice.discountedValue weight discount (G.target edge) -
    mean (G.target edge') / (1 - discount) - bias (G.target edge)
  set X' := choice.discountedValue weight discount (G.target edge') -
    mean (G.target edge') / (1 - discount) - bias (G.target edge')
  have hγD : |discount * (X - X')| ≤ (m + n) * (2 * bound * (1 - discount)) := by
    rw [abs_mul, abs_of_pos hpos]
    exact (mul_le_of_le_one_left (abs_nonneg _) hlt.le).trans hD
  have hx : |(1 - discount) * (bias (G.target edge) - bias (G.target edge'))| ≤
      (1 - discount) * (2 * bound) := by
    rw [abs_mul, abs_of_pos hsub]
    gcongr
    calc _ ≤ |bias (G.target edge)| + |bias (G.target edge')| := abs_sub _ _
      _ ≤ bound + bound := add_le_add (hbound _) (hbound _)
      _ = 2 * bound := by ring
  have hexpand : (1 - discount) * ((m + n : ℝ) * (2 * bound) + 2 * bound + 1) =
      (m + n) * (2 * bound * (1 - discount)) + (1 - discount) * (2 * bound) +
        (1 - discount) := by ring
  have e1 := abs_le.1 hγD
  have e2 := abs_le.1 hx
  have hring : discount * X - (1 - discount) * bias (G.target edge) -
      (discount * X' - (1 - discount) * bias (G.target edge')) =
      discount * (X - X') - (1 - discount) * (bias (G.target edge) -
        bias (G.target edge')) := by ring
  linarith

/-- **Lexicographic domination decides the discounted comparison.**  If a move lexicographically
dominates another for a mean–bias pair of a positional strategy, its discounted value is the
larger one for every discount close enough to `1`. -/
theorem eventually_discountedMoveValue_lt [Finite V] {choice : G.PositionalStrategy}
    {mean bias : V → ℝ} (h : IsMeanBias weight choice mean bias) {edge edge' : E}
    (hlex : LexDominates weight choice mean bias edge edge') :
    ∀ᶠ discount in 𝓝[<] 1, choice.discountedMoveValue weight discount edge' <
      choice.discountedMoveValue weight discount edge := by
  obtain ⟨bound, hbound⟩ := (Set.finite_range fun vertex => |bias vertex|).bddAbove
  replace hbound : ∀ vertex, |bias vertex| ≤ bound := fun vertex => hbound ⟨vertex, rfl⟩
  have hbound0 : 0 ≤ bound := (abs_nonneg _).trans (hbound (G.target edge))
  rcases hlex with hmean | ⟨⟨m, n, hmn⟩, happ⟩
  · set K := |appraisal G weight mean bias edge - appraisal G weight mean bias edge'| +
      2 * bound + 1
    have hK : 0 < K := by positivity
    refine eventually_nhdsLT_one (δ := (mean (G.target edge) - mean (G.target edge')) / K)
      (div_pos (sub_pos.2 hmean) hK) fun discount hpos hclose hlt => ?_
    refine discountedMoveValue_lt_of_mean_lt h hbound hpos hlt ?_
    rw [← lt_div_iff₀ hK]
    linarith
  · set C := (m + n : ℝ) * (2 * bound) + 2 * bound + 1
    have hC : 0 < C := by positivity
    refine eventually_nhdsLT_one
      (δ := (appraisal G weight mean bias edge - appraisal G weight mean bias edge') / C)
      (div_pos (sub_pos.2 happ) hC) fun discount hpos hclose hlt => ?_
    refine discountedMoveValue_lt_of_sameBasin h hbound hpos hlt hmn ?_
    rw [← lt_div_iff₀ hC]
    linarith

/-- **Finitely many comparisons at once.**  For finitely many positional strategies with
mean–bias pairs and pairs of moves, each lexicographically dominating for its strategy, all the
discounted comparisons hold for every discount close enough to `1`. -/
theorem eventually_forall_discountedMoveValue_lt [Finite V] {ι : Type*} [Finite ι]
    {choice : ι → G.PositionalStrategy} {mean bias : ι → V → ℝ}
    (h : ∀ i, IsMeanBias weight (choice i) (mean i) (bias i)) {edge edge' : ι → E}
    (hlex : ∀ i, LexDominates weight (choice i) (mean i) (bias i) (edge i) (edge' i)) :
    ∀ᶠ discount in 𝓝[<] 1, ∀ i, (choice i).discountedMoveValue weight discount (edge' i) <
      (choice i).discountedMoveValue weight discount (edge i) :=
  eventually_all.2 fun i => eventually_discountedMoveValue_lt (h i) (hlex i)

/-- **One discount for finitely many comparisons.**  Under the hypotheses of
`Maths.HowardIteration.eventually_forall_discountedMoveValue_lt`, some discount `γ ∈ (0, 1)`
satisfies all the discounted comparisons. -/
theorem exists_forall_discountedMoveValue_lt [Finite V] {ι : Type*} [Finite ι]
    {choice : ι → G.PositionalStrategy} {mean bias : ι → V → ℝ}
    (h : ∀ i, IsMeanBias weight (choice i) (mean i) (bias i)) {edge edge' : ι → E}
    (hlex : ∀ i, LexDominates weight (choice i) (mean i) (bias i) (edge i) (edge' i)) :
    ∃ discount ∈ Ioo (0 : ℝ) 1, ∀ i,
      (choice i).discountedMoveValue weight discount (edge' i) <
        (choice i).discountedMoveValue weight discount (edge i) :=
  ((eventually_forall_discountedMoveValue_lt h hlex).and
    (Ioo_mem_nhdsLT zero_lt_one)).exists.imp fun _ hdiscount => ⟨hdiscount.2, hdiscount.1⟩

/-! ### Lexicographic runs -/

/-- **A run at one discount.**  Let `choice 0, …, choice n` be positional strategies, consecutive
ones distinct, and let `0 < γ < 1` be a discount at which, for `t < n`, the move of
`choice (t + 1)` at every vertex has a larger discounted value for `choice t` than every other move
out of the vertex, and the move of `choice n` has the larger value for itself.  Then the strategies
form a run of Howard's rule for the discounted problem with `n` forced steps, and no vertex has an
improving move for `choice n`. -/
theorem isRun_of_forall_discountedMoveValue_lt [Finite V] [Finite E]
    {choice : ℕ → G.PositionalStrategy} {n : ℕ} {discount : ℝ} (hpos : 0 < discount)
    (hlt : discount < 1)
    (hcmp : ∀ t < n, ∀ edge, edge ≠ (choice (t + 1) (G.source edge)).1 →
      (choice t).discountedMoveValue weight discount edge <
        (choice t).discountedMoveValue weight discount (choice (t + 1) (G.source edge)).1)
    (hstop : ∀ edge, edge ≠ (choice n (G.source edge)).1 →
      (choice n).discountedMoveValue weight discount edge <
        (choice n).discountedMoveValue weight discount (choice n (G.source edge)).1)
    (hne : ∀ t < n, choice (t + 1) ≠ choice t) :
    DiscountedHoward.IsRun weight discount choice n ∧
      (∀ t < n, DiscountedHoward.IsForcedStep weight discount (choice t) (choice (t + 1))) ∧
      ∀ vertex, ¬DiscountedHoward.HasImprovingMove weight discount (choice n) vertex := by
  have habs : |discount| < 1 := by
    rw [abs_of_pos hpos]
    exact hlt
  have hstep : ∀ t < n, DiscountedHoward.IsStep weight discount (choice t) (choice (t + 1)) ∧
      DiscountedHoward.IsForcedStep weight discount (choice t) (choice (t + 1)) := fun t ht =>
    DiscountedHoward.isStep_and_isForcedStep_of_forall_lt habs (hcmp t ht) (hne t ht)
  exact ⟨fun t ht => (hstep t ht).1, fun t ht => (hstep t ht).2,
    DiscountedHoward.not_hasImprovingMove_of_forall_lt habs hstop⟩

/-- **Lexicographic runs are runs of Howard's rule for discounts close to `1`.**  Let
`choice 0, …, choice n` be positional strategies with mean–bias pairs, consecutive ones distinct,
such that for `t < n` the move of `choice (t + 1)` at every vertex lexicographically dominates,
for the pair of `choice t`, every other move out of the vertex, and the move of `choice n`
dominates in the same way for its own pair.  Then for every discount close enough to `1` the
strategies form a run of Howard's rule for the discounted problem with `n` forced steps, and no
vertex has an improving move for `choice n`. -/
theorem eventually_isRun_of_lexDominates [Finite V] [Finite E]
    {choice : ℕ → G.PositionalStrategy} {mean bias : ℕ → V → ℝ} {n : ℕ}
    (h : ∀ t ≤ n, IsMeanBias weight (choice t) (mean t) (bias t))
    (hlex : ∀ t < n, ∀ edge, edge ≠ (choice (t + 1) (G.source edge)).1 →
      LexDominates weight (choice t) (mean t) (bias t) (choice (t + 1) (G.source edge)).1 edge)
    (hstop : ∀ edge, edge ≠ (choice n (G.source edge)).1 →
      LexDominates weight (choice n) (mean n) (bias n) (choice n (G.source edge)).1 edge)
    (hne : ∀ t < n, choice (t + 1) ≠ choice t) :
    ∀ᶠ discount in 𝓝[<] 1, DiscountedHoward.IsRun weight discount choice n ∧
      (∀ t < n, DiscountedHoward.IsForcedStep weight discount (choice t) (choice (t + 1))) ∧
      ∀ vertex, ¬DiscountedHoward.HasImprovingMove weight discount (choice n) vertex := by
  -- The strategy whose moves are compared at time `t`: the next one, or the last one at `n`.
  set target : ℕ → G.PositionalStrategy := fun t => if t < n then choice (t + 1) else choice n
  have hcmp : ∀ i : Fin (n + 1) × E, ∀ᶠ discount in 𝓝[<] 1,
      i.2 ≠ (target i.1 (G.source i.2)).1 →
        (choice i.1).discountedMoveValue weight discount i.2 <
          (choice i.1).discountedMoveValue weight discount (target i.1 (G.source i.2)).1 := by
    rintro ⟨t, edge⟩
    by_cases hedge : edge ≠ (target t (G.source edge)).1
    · have hlex' : LexDominates weight (choice t) (mean t) (bias t)
          (target t (G.source edge)).1 edge := by
        by_cases ht : (t : ℕ) < n
        · simp only [target, ite_eq_left ht] at hedge ⊢
          exact hlex t ht edge hedge
        · have htn : (t : ℕ) = n := by omega
          simp only [target, ite_eq_right ht] at hedge ⊢
          rw [htn]
          exact hstop edge hedge
      exact (eventually_discountedMoveValue_lt (h t (Nat.lt_succ_iff.1 t.2)) hlex').mono
        fun _ hlt _ => hlt
    · exact Eventually.of_forall fun _ hne' => absurd hne' hedge
  filter_upwards [eventually_all.2 hcmp, Ioo_mem_nhdsLT zero_lt_one] with discount hall hdiscount
  refine isRun_of_forall_discountedMoveValue_lt hdiscount.1 hdiscount.2 (fun t ht edge hedge => ?_)
    (fun edge hedge => ?_) hne
  · have := hall (⟨t, by omega⟩, edge)
    simp only [target, ite_eq_left ht] at this
    exact this hedge
  · have := hall (⟨n, by omega⟩, edge)
    simp only [target, lt_irrefl, ite_false] at this
    exact this hedge

end Maths.HowardIteration
