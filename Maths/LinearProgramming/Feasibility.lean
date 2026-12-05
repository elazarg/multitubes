/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Maths.LinearProgramming.FourierMotzkin
public import Mathlib.Data.Rat.Defs
public import Mathlib.Basic.Real.Basic
import Maths.LinearProgramming.FiniteInequality.Arithmetic

/-!
# Executable Fourier-Motzkin feasibility

Eliminate columns over the rationals and test the resulting constant inequalities. The
same Boolean decides feasibility over the reals for coefficientwise rational input.

## Main definitions

* `Maths.LinearProgramming.checkFeasible`: successive Fourier-Motzkin projections ending
  in comparisons with zero.

## Main results

* `Maths.LinearProgramming.checkFeasible_eq_true_iff`: correctness over the coefficient field.
* `Maths.LinearProgramming.checkFeasible_rat_iff_real`: correctness for real unknowns and
  rational coefficients.
-/

@[expose] public section

namespace Maths.LinearProgramming

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Decide feasibility by eliminating all columns and checking the remaining constants. -/
def checkFeasible {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (A : I → Fin n → K) (b : I → K) : Bool :=
  match n with
  | 0 => decide (∀ i, b i ≤ 0)
  | _ + 1 => checkFeasible (fmA A) (fmB A b)

/-- The Boolean test succeeds exactly when the system has a feasible point. -/
theorem checkFeasible_eq_true_iff {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (A : I → Fin n → K) (b : I → K) : checkFeasible A b = true ↔ IsFeasible A b := by
  induction n generalizing I with
  | zero =>
    simp only [checkFeasible, decide_eq_true_eq, IsFeasible, rowEval, Finset.univ_eq_empty,
      Finset.sum_empty]
    exact ⟨fun h => ⟨fun _ => 0, h⟩, fun ⟨_, h⟩ => h⟩
  | succ n ih =>
    rw [checkFeasible, ih]
    exact ⟨feasible_of_fm_feasible A b, fm_feasible_of_feasible A b⟩

/-- A rational input passes the executable test exactly when its inequalities admit a real
point. -/
theorem checkFeasible_rat_iff_real {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (A : I → Fin n → ℚ) (b : I → ℚ) : checkFeasible A b = true ↔
      IsFeasible (fun i j => (A i j : ℝ)) (fun i => (b i : ℝ)) := by
  rw [checkFeasible_eq_true_iff]
  exact FiniteInequality.exists_rationalPotential_iff_exists_realPotential A b

end Maths.LinearProgramming
