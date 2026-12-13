/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.Networks.ClampedMobiusResidual
public import Maths.Recursion.ParametricSearch

import Paper.Audit

/-!
# Exact least solutions of max-networks with fractional linear edges

The positivity reduction identifies the vertices where the least solution is positive.
Backward relaxation then decides whether a specified level bounds the least solution at a
vertex. Finite residuals act by adjugate matrices. Parametric search recovers a threshold from
its decision procedure, and adjugate products bound the heights of finite backward values and
of crossings. The operation counts for the fractional-linear implementation are in the paper.

## Main results

* `Maths.MobiusPaper.positive_support` and `Maths.MobiusPaper.reduced_solution`: Lemma 2.1.
* `Maths.MobiusPaper.level_oracle`: Theorem 2.2.
* `Maths.MobiusPaper.residual_guards` and `Maths.MobiusPaper.finite_residual`: Lemma 3.1.
* `Maths.MobiusPaper.parametric_search`: Theorem 3.2.
* `Maths.MobiusPaper.numeric_walk`, `Maths.MobiusPaper.numeric_height`, and
  `Maths.MobiusPaper.crossing_height`: Theorem 4.1.
-/

@[expose] public section

namespace Maths.MobiusPaper

open ConcaveCrossing MobiusField Transport
open scoped ENNReal

variable {V E : Type*} {G : EdgeGraph V E} {M : E → Matrix (Fin 2) (Fin 2) ℝ}
  {low high : E → ℝ≥0∞}

/-- The fractional-linear map of a matrix is its affine numerator divided by its affine
 denominator. -/
theorem def_mobius (A : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) :
    mobius A x = (A 0 0 * x + A 0 1) / (A 1 0 * x + A 1 1) := rfl

/-- A clamped edge applies the extended fractional-linear map between its two clamp values. -/
theorem def_clamped_edge (e : E) (x : ℝ≥0∞) :
    (clampedMobius G M low high).edgeMap e x = min (high e) (max (low e) (mobiusExt (M e) x)) :=
  rfl

/-- **Lemma 2.1** (`lem:support`), the positive support is the least positivity-closed set. -/
theorem positive_support (hM : ∀ e, IsNonnegMobius (M e)) (lower : V → ℝ≥0∞) :
    let T := clampedMobius G M low high
    IsLeast {S | T.IsPositivityClosed lower S} {v | 0 < T.leastLaxMajorant lower v} :=
  isLeast_setOf_pos_leastLaxMajorant isMonotone_clampedMobius
    (continuous_clampedMobius_edgeMap hM) (isSubhomogeneous_clampedMobius_edgeMap hM) lower

/-- **Lemma 2.1** (`lem:support`), the least solution on the induced transport is the restriction
of the original least solution, with incoming zero values added to the induced lower data. -/
theorem reduced_solution (hM : ∀ e, IsNonnegMobius (M e)) (lower : V → ℝ≥0∞) :
    let T := clampedMobius G M low high
    let S := {v | 0 < T.leastLaxMajorant lower v}
    ∀ v : S, (T.induce S).leastLaxMajorant (T.inducedLower lower S) v =
      T.leastLaxMajorant lower v :=
  leastLaxMajorant_induce isMonotone_clampedMobius
    (pos_or_eq_bot_of_isSubhomogeneous isMonotone_clampedMobius
      (continuous_clampedMobius_edgeMap hM) (isSubhomogeneous_clampedMobius_edgeMap hM))
    (positive_support (G := G) (low := low) (high := high) hM lower).1

/-- The residual is the supremum of source values whose lifted edge values are at most the
requested level. -/
theorem def_residual (e : E) (z : WithBot ℝ≥0∞) :
    clampedMobiusResidual G M low high e z =
      sSup {y | WithBot.map ((clampedMobius G M low high).edgeMap e) y ≤ z} := rfl

/-- **Theorem 2.2** (`thm:oracle`), below-level membership is equivalent to stabilization of
backward relaxation above the lower data. -/
theorem level_oracle [Fintype V] [DecidableEq V] (hM : ∀ e, IsNonnegMobius (M e))
    (lower : V → ℝ≥0∞)
    (hpos : ∀ v, 0 < (clampedMobius G M low high).leastLaxMajorant lower v)
    (finish : V) (z : ℝ≥0∞) :
    let U := backwardRelaxation (G := G) (Fiber := fun _ => WithBot ℝ≥0∞)
      (clampedMobiusResidual G M low high) finish z
    (clampedMobius G M low high).leastLaxMajorant lower finish ≤ z ↔
      ∃ k < Fintype.card V, U (k + 1) = U k ∧
        (fun v => (lower v : WithBot ℝ≥0∞)) ≤ U k :=
  leastLaxMajorant_le_iff_clampedMobius hM lower hpos finish z

/-- **Lemma 3.1** (`lem:branches`), the edge values at zero and infinity give the exact
residual guards. -/
theorem residual_guards {e : E} (hM : IsNonnegMobius (M e)) (z : ℝ≥0∞) :
    (clampedMobiusResidual G M low high e z = ⊥ ↔
      z < (clampedMobius G M low high).edgeMap e 0) ∧
    (clampedMobiusResidual G M low high e z = ⊤ ↔
      (clampedMobius G M low high).edgeMap e ⊤ ≤ z) :=
  ⟨clampedMobiusResidual_eq_bot_iff hM z, clampedMobiusResidual_eq_top_iff hM z⟩

/-- **Lemma 3.1** (`lem:branches`), the adjugate evaluates the finite branch of the residual
with positive denominator. -/
theorem finite_residual {e : E} (hM : IsNonnegMobius (M e)) {z y : ℝ≥0∞}
    (hz : z ≠ ⊤) (hy : y ≠ ⊤) (hres : clampedMobiusResidual G M low high e z = y) :
    0 < (M e).adjugate 1 0 * z.toReal + (M e).adjugate 1 1 ∧
      y.toReal = mobius (M e).adjugate z.toReal :=
  clampedMobiusResidual_eq_mobius hM hz hy hres

open ParametricSearch in
/-- **Theorem 3.2** (`thm:simulate`), symbolic execution recovers the threshold using at most
one numeric query per interior critical value. -/
theorem parametric_search {A S : Type*} [LinearOrder A] [DenselyOrdered A]
    (p : Program A S) {d : ℕ} (hd : ∀ s, (p.cuts s).length ≤ d) {ask : A → Bool} {t : A}
    (ha : ∀ x, ask x = true ↔ t ≤ x) (n : ℕ) (s : S) (w : Window A)
    (hw : w.lo < t ∧ t ≤ w.hi)
    (h : ∀ x, w.lo < x → x < w.hi → (decideAt p n s x = true ↔ t ≤ x)) :
    (simulate p ask n s w).hi = t ∧ (simulate p ask n s w).calls ≤ w.calls + n * d :=
  simulate_spec p hd ha n s w hw h

/-- A root of height `B` satisfies a nonzero integer quadratic with coefficients of absolute
value at most `B`. -/
theorem def_root_height (B : ℕ) (x : ℝ) :
    IsQuadRoot B x ↔ ∃ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
      |a| ≤ B ∧ |b| ≤ B ∧ |c| ≤ B ∧ (a : ℝ) * x ^ 2 + b * x + c = 0 := Iff.rfl

/-- **Theorem 4.1** (`thm:height`), a finite backward bound is an adjugate product with length
at most the number of rounds. -/
theorem numeric_walk [Finite E] [DecidableEq V] (hM : ∀ e, IsNonnegMobius (M e))
    (finish start : V) (k : ℕ) {z y : ℝ≥0∞} (hy : y ≠ ⊤)
    (hrelax : backwardRelaxation (G := G) (Fiber := fun _ => WithBot ℝ≥0∞)
      (clampedMobiusResidual G M low high) finish z k start = y) :
    ∃ walk : G.reverse.Walk finish start, walk.length ≤ k ∧
      0 < walkLabel (fun e => (M e).adjugate) walk 1 0 * z.toReal +
        walkLabel (fun e => (M e).adjugate) walk 1 1 ∧
      y.toReal = mobius (walkLabel (fun e => (M e).adjugate) walk) z.toReal :=
  backwardRelaxation_clampedMobius_eq_mobius hM finish start k hy hrelax

/-- **Theorem 4.1** (`thm:height`), finite bounds stay in the starting quadratic field, with
quadratic-root height at most `6 (2K)^(2k) B`. -/
theorem numeric_height [Finite E] [DecidableEq V] (hM : ∀ e, IsNonnegMobius (M e))
    {K B : ℕ} (hK : 1 ≤ K) (hB : 1 ≤ B) (hMint : ∀ e i j, ∃ n : ℤ, M e i j = n ∧ |n| ≤ K)
    (finish start : V) (k : ℕ) {z y : ℝ≥0∞} {r : ℚ}
    (hz : IsQuadRoot B z.toReal) (hzr : z.toReal ∈ quadraticSurds r) (hy : y ≠ ⊤)
    (hrelax : backwardRelaxation (G := G) (Fiber := fun _ => WithBot ℝ≥0∞)
      (clampedMobiusResidual G M low high) finish z k start = y) :
    IsQuadRoot (6 * ((2 * K) ^ k) ^ 2 * B) y.toReal ∧ y.toReal ∈ quadraticSurds r :=
  backwardRelaxation_clampedMobius_height hM hK hB hMint finish start k hz hzr hy hrelax

/-- **Theorem 4.1** (`thm:height`), a crossing of two nonidentical finite branches is a
root of height at most `4 (2K)^(2k)`. -/
theorem crossing_height {K k : ℕ} (hK : 1 ≤ K)
    (hMint : ∀ e i j, ∃ n : ℤ, M e i j = n ∧ |n| ≤ K)
    {s t s' t' : V} (left : G.reverse.Walk s t) (right : G.reverse.Walk s' t')
    (hl : left.length ≤ k) (hr : right.length ≤ k) {x : ℝ} :
    let A := walkLabel (fun e => (M e).adjugate) left
    let B := walkLabel (fun e => (M e).adjugate) right
    A 1 0 * x + A 1 1 ≠ 0 → B 1 0 * x + B 1 1 ≠ 0 → mobius A x = mobius B x →
      IsQuadRoot (4 * ((2 * K) ^ k) ^ 2) x ∨
        ∀ y, A 1 0 * y + A 1 1 ≠ 0 → B 1 0 * y + B 1 1 ≠ 0 → mobius A y = mobius B y :=
  isQuadRoot_or_mobius_adjugate_walkLabel_eq hK hMint left right hl hr

end Maths.MobiusPaper

/-- info: every declaration below Maths.MobiusPaper depends only on propext, Classical.choice
and Quot.sound -/
#guard_msgs (whitespace := lax) in
#audit_namespace Maths.MobiusPaper
