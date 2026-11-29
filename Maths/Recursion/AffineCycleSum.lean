/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cycle sums of an affine recursion on a functional graph

Let `next : V → V` be a self-map of a finite set, read as a functional graph in which every
vertex `i` has the single successor `next i`, and let a real family `Δ` satisfy the affine
recursion

  `Δ i = δ i + B i * Δ (next i)`, with slopes `0 ≤ B i ≤ 1`.

Let `G` be the largest `|Δ i|` and `g` a bound for every `|δ i|`.  If `G` is much larger than `g`,
then following `next` from a vertex where `|Δ|` attains `G` reaches a periodic point `x`, and the
sum of the shifts `δ` once around its periodic orbit is comparable to `G` times the sum of the
losses `1 - B` there:

  `G / 2 * ∑ (1 - B) ≤ |∑ δ| ≤ G * ∑ (1 - B)`

(`Maths.AffineCycleSum.exists_half_mul_le_abs_cycleSum`).  So `G` is determined, up to a factor
`2`, by the ratio of two sums over a periodic orbit, which are simple cycles of the functional
graph.

The proof follows the deficits `D i = G - Δ i ≥ 0` after a sign change making `Δ = G` at the start.
The recursion gives `(1 - B i) * G + B i * D (next i) = D i + δ i`, and since `D ≤ 2 * G` this
forces `D (next i) ≤ 2 * (D i + g)` (`Maths.AffineCycleSum.sub_le_two_mul`), so along the first
`k` steps `D ≤ 2 ^ (k + 1) * g`.  A periodic point appears within `card V` steps, and when
`2 ^ (card V + 1) * g ≤ G` every vertex of its orbit has `Δ ≥ G / 2`.  Summing the recursion
once around the orbit, where the sum of `Δ (next i)` equals the sum of `Δ i`, gives
`∑ δ = ∑ (1 - B i) * Δ (next i)`, whose terms lie between `(1 - B i) * G / 2` and
`(1 - B i) * G`.

## Main definitions

* `Maths.AffineCycleSum.cycleSum`: the sum of a function once around the periodic orbit of a
  point.

## Main results

* `Maths.AffineCycleSum.sub_le_two_mul`: the deficit from the maximum at most doubles, up to the
  shift bound, along one step.
* `Maths.AffineCycleSum.exists_half_mul_le_cycleSum`: the signed cycle bounds from a vertex where
  `Δ` attains `G`.
* `Maths.AffineCycleSum.exists_half_mul_le_abs_cycleSum`: **the cycle bounds** from a vertex
  where `|Δ|` attains `G`.

## Tags

functional graph, affine recursion, periodic orbit, simple cycle, contraction, policy evaluation,
error propagation
-/

@[expose] public section

noncomputable section

open Finset Function

namespace Maths.AffineCycleSum

variable {V : Type*}

/-- The sum of `f` once around the periodic orbit of `x` under `next`: the sum of
`f (next^[t] x)` over `t` below the minimal period of `x`. -/
def cycleSum (next : V → V) (f : V → ℝ) (x : V) : ℝ :=
  ∑ t ∈ range (minimalPeriod next x), f (next^[t] x)

variable {next : V → V} {Δ δ B : V → ℝ} {G g : ℝ}

/-- **One step.**  If `Δ i = δ i + B i * Δ (next i)` with `0 ≤ B i ≤ 1`, `|Δ (next i)| ≤ G` and
`δ i ≤ g`, the deficit of `Δ (next i)` from `G` is at most twice the deficit of `Δ i` plus `g`. -/
theorem sub_le_two_mul {i : V} (hB0 : 0 ≤ B i) (hB1 : B i ≤ 1)
    (hrec : Δ i = δ i + B i * Δ (next i)) (hG : |Δ (next i)| ≤ G) (hg : δ i ≤ g) :
    G - Δ (next i) ≤ 2 * ((G - Δ i) + g) := by
  obtain ⟨hlo, hhi⟩ := abs_le.1 hG
  have h1 := mul_nonneg (sub_nonneg.2 hB1) (by linarith : 0 ≤ G + Δ (next i))
  have h2 := mul_nonneg hB0 (by linarith : 0 ≤ G - Δ (next i))
  rw [hrec]
  nlinarith

/-- **Signed cycle bounds.**  Let `Δ i = δ i + B i * Δ (next i)` with `0 ≤ B i ≤ 1` on a finite
set, `|Δ i| ≤ G` and `|δ i| ≤ g` everywhere, and `2 ^ (card V + 1) * g ≤ G`.  From a vertex `i₀`
with `Δ i₀ = G`, some iterate `x = next^[a] i₀` is a periodic point, and around its orbit
`G / 2 * ∑ (1 - B) ≤ ∑ δ ≤ G * ∑ (1 - B)`. -/
theorem exists_half_mul_le_cycleSum [Fintype V] (hB0 : ∀ i, 0 ≤ B i) (hB1 : ∀ i, B i ≤ 1)
    (hrec : ∀ i, Δ i = δ i + B i * Δ (next i)) (hG : ∀ i, |Δ i| ≤ G) (hg : ∀ i, |δ i| ≤ g)
    (hGg : 2 ^ (Fintype.card V + 1) * g ≤ G) {i₀ : V} (hi₀ : Δ i₀ = G) :
    ∃ a, next^[a] i₀ ∈ periodicPts next ∧
      G / 2 * cycleSum next (fun i => 1 - B i) (next^[a] i₀) ≤ cycleSum next δ (next^[a] i₀) ∧
      cycleSum next δ (next^[a] i₀) ≤ G * cycleSum next (fun i => 1 - B i) (next^[a] i₀) := by
  set n := Fintype.card V
  have hg0 : 0 ≤ g := (abs_nonneg _).trans (hg i₀)
  -- the deficits grow at most geometrically along the orbit of `i₀`
  have horbit : ∀ k, G - Δ (next^[k] i₀) ≤ 2 ^ (k + 1) * g - 2 * g := by
    intro k
    induction k with
    | zero => simp [hi₀]
    | succ k ih =>
      rw [iterate_succ_apply']
      have := sub_le_two_mul (hB0 _) (hB1 _) (hrec (next^[k] i₀)) (hG _)
        ((le_abs_self _).trans (hg _))
      rw [pow_succ]
      linarith
  -- a periodic point within `n` steps
  obtain ⟨a, b, hab, hbn, habx⟩ : ∃ a b : ℕ, a < b ∧ b ≤ n ∧ next^[a] i₀ = next^[b] i₀ := by
    obtain ⟨a, b, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun k : Fin (n + 1) => next^[k] i₀) (by simp [n])
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hne) with h | h
    · exact ⟨a, b, h, Nat.lt_succ_iff.1 b.2, heq⟩
    · exact ⟨b, a, h, Nat.lt_succ_iff.1 a.2, heq.symm⟩
  set x := next^[a] i₀ with hx
  have hper : IsPeriodicPt next (b - a) x := by
    change next^[b - a] (next^[a] i₀) = next^[a] i₀
    rw [← iterate_add_apply, Nat.sub_add_cancel hab.le, ← habx]
  have hba : 0 < b - a := Nat.sub_pos_of_lt hab
  refine ⟨a, mk_mem_periodicPts hba hper, ?_⟩
  set p := minimalPeriod next x with hp
  have hp0 : 0 < p := hper.minimalPeriod_pos hba
  have hpb : p ≤ b - a := hper.minimalPeriod_le hba
  have hpx : next^[p] x = x := iterate_minimalPeriod
  -- every vertex of the orbit of `x` has `Δ ≥ G / 2`
  have hhalf : ∀ t < p, G / 2 ≤ Δ (next^[t] x) := by
    intro t ht
    have h1 := horbit (t + a)
    rw [iterate_add_apply] at h1
    have h2 : (2 : ℝ) ^ (t + a + 1) * g ≤ 2 ^ n * g :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) hg0
    have h3 : (2 : ℝ) ^ (n + 1) * g = 2 * (2 ^ n * g) := by ring
    linarith
  have hhalf' : ∀ t < p, G / 2 ≤ Δ (next^[t + 1] x) := by
    intro t ht
    rcases Nat.lt_or_ge (t + 1) p with h | h
    · exact hhalf _ h
    · rw [show t + 1 = p by omega, hpx]
      simpa using hhalf 0 hp0
  -- summing the recursion once around the orbit
  have hshift : ∑ t ∈ range p, Δ (next^[t + 1] x) = ∑ t ∈ range p, Δ (next^[t] x) := by
    have h1 := Finset.sum_range_succ' (fun t => Δ (next^[t] x)) p
    have h2 := Finset.sum_range_succ (fun t => Δ (next^[t] x)) p
    simp only [iterate_zero, id_eq] at h1
    rw [hpx] at h2
    linarith
  have hstep : ∀ t, δ (next^[t] x) = Δ (next^[t] x) - B (next^[t] x) * Δ (next^[t + 1] x) :=
    fun t => by
      rw [iterate_succ_apply']
      linarith [hrec (next^[t] x)]
  have hcyc : cycleSum next δ x =
      ∑ t ∈ range p, (1 - B (next^[t] x)) * Δ (next^[t + 1] x) := by
    have e1 : cycleSum next δ x = ∑ t ∈ range p, Δ (next^[t] x) -
        ∑ t ∈ range p, B (next^[t] x) * Δ (next^[t + 1] x) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ => hstep t
    have e2 : ∑ t ∈ range p, (1 - B (next^[t] x)) * Δ (next^[t + 1] x) =
        ∑ t ∈ range p, Δ (next^[t + 1] x) -
          ∑ t ∈ range p, B (next^[t] x) * Δ (next^[t + 1] x) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring
    linarith
  refine ⟨?_, ?_⟩
  · rw [hcyc, cycleSum, ← hp, Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht => ?_
    have := mul_le_mul_of_nonneg_left (hhalf' t (Finset.mem_range.1 ht))
      (sub_nonneg.2 (hB1 (next^[t] x)))
    linarith
  · rw [hcyc, cycleSum, ← hp, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hG (next^[t + 1] x)))
      (sub_nonneg.2 (hB1 (next^[t] x)))
    linarith

/-- The cycle sum of a negated function is the negated cycle sum. -/
theorem cycleSum_neg (f : V → ℝ) (x : V) :
    cycleSum next (fun i => -f i) x = -cycleSum next f x := by
  simp [cycleSum]

/-- **Cycle bounds.**  Let `Δ i = δ i + B i * Δ (next i)` with `0 ≤ B i ≤ 1` on a finite set,
`|Δ i| ≤ G` and `|δ i| ≤ g` everywhere, and `2 ^ (card V + 1) * g ≤ G`.  From a vertex `i₀` with
`|Δ i₀| = G`, some iterate `x = next^[a] i₀` is a periodic point, and around its orbit
`G / 2 * ∑ (1 - B) ≤ |∑ δ| ≤ G * ∑ (1 - B)`. -/
theorem exists_half_mul_le_abs_cycleSum [Fintype V] (hB0 : ∀ i, 0 ≤ B i) (hB1 : ∀ i, B i ≤ 1)
    (hrec : ∀ i, Δ i = δ i + B i * Δ (next i)) (hG : ∀ i, |Δ i| ≤ G) (hg : ∀ i, |δ i| ≤ g)
    (hGg : 2 ^ (Fintype.card V + 1) * g ≤ G) {i₀ : V} (hi₀ : |Δ i₀| = G) :
    ∃ a, next^[a] i₀ ∈ periodicPts next ∧
      G / 2 * cycleSum next (fun i => 1 - B i) (next^[a] i₀) ≤
        |cycleSum next δ (next^[a] i₀)| ∧
      |cycleSum next δ (next^[a] i₀)| ≤ G * cycleSum next (fun i => 1 - B i) (next^[a] i₀) := by
  have hG0 : 0 ≤ G := hi₀ ▸ abs_nonneg _
  have hnn : ∀ x, 0 ≤ cycleSum next (fun i => 1 - B i) x := fun x =>
    Finset.sum_nonneg fun t _ => sub_nonneg.2 (hB1 _)
  rcases abs_eq hG0 |>.1 hi₀ with h | h
  · obtain ⟨a, hper, hlo, hhi⟩ := exists_half_mul_le_cycleSum hB0 hB1 hrec hG hg hGg h
    have hpos : 0 ≤ cycleSum next δ (next^[a] i₀) :=
      (mul_nonneg (by positivity) (hnn _)).trans hlo
    exact ⟨a, hper, by rwa [abs_of_nonneg hpos], by rwa [abs_of_nonneg hpos]⟩
  · obtain ⟨a, hper, hlo, hhi⟩ := exists_half_mul_le_cycleSum (next := next) (Δ := fun i => -Δ i)
      (δ := fun i => -δ i) hB0 hB1 (fun i => by linarith [hrec i])
      (fun i => by simpa using hG i) (fun i => by simpa using hg i) hGg (by rw [h, neg_neg])
    rw [cycleSum_neg] at hlo hhi
    have hpos : 0 ≤ -cycleSum next δ (next^[a] i₀) :=
      (mul_nonneg (by positivity) (hnn _)).trans hlo
    exact ⟨a, hper, by rwa [abs_of_nonpos (neg_nonneg.1 hpos)],
      by rwa [abs_of_nonpos (neg_nonneg.1 hpos)]⟩

end Maths.AffineCycleSum
