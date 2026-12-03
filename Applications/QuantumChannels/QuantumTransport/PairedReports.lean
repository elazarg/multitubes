/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import QuantumTransport.ReportSensitivity
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# A detector with paired hits

The first round sends the initial coordinates to opposite coordinates, hitting on
the first input coordinate. The second round hits on the second coordinate. Thus
the physical run hits either both reports or neither.

## Main results

* `QuantumTransport.PairedReports.sensitivity` gives the exact probability loss for
  suppressing either report.
-/

@[expose] public section

namespace QuantumTransport.PairedReports

open Matrix

/-- The first round swaps the coordinates and the second preserves them. Both
rounds split the two coordinates between hit and continue. -/
def operators (t : ℕ) (b : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  if t = 0 then
    if b then !![0, 0; 1, 0] else !![0, 1; 0, 0]
  else
    if b then !![0, 0; 0, 1] else !![1, 0; 0, 0]

/-- The input is the unit vector with real coordinates `3/5` and `4/5`. -/
noncomputable def input : Unit → Fin 2 → ℂ :=
  fun _ => ![((3 / 5 : ℝ) : ℂ), ((4 / 5 : ℝ) : ℂ)]

/-- Both coordinates are read out at the deadline. -/
def output : Fin 2 → Fin 2 → ℂ := fun i j => if i = j then 1 else 0

/-- The no-logged-hit probability at the second round. -/
noncomputable def survival (F : Finset ℕ) : ℝ :=
  reportSurvival (ι := fun _ => Fin 2) (κ := fun _ => Bool)
    operators (fun _ => id) (n := 2) F input output

/-- The run continues without a logged hit with certainty when both reports
are suppressed and with probability `16/25` otherwise. -/
theorem survival_eq (F : Finset ℕ) :
    survival F = if 0 ∈ F ∧ 1 ∈ F then 1 else 16 / 25 := by
  by_cases h0 : 0 ∈ F <;> by_cases h1 : 1 ∈ F <;>
    simp only [survival, reportSurvival, reportDensity, factorDensity, output, Fintype.sum_bool,
      Fintype.sum_unique, Matrix.trace, diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.zero_apply, Matrix.conjTranspose_apply, vecMulVec_apply,
      Pi.star_apply, id, Bool.false_eq_true, false_implies, true_implies, h0, h1, ite_true,
      ite_false, operators] <;>
    norm_num [input, ← Complex.ofReal_mul, ← Complex.ofReal_add]

/-- Each report has zero sensitivity alone and loses probability `9/25`
when the other report is suppressed. -/
theorem sensitivity (F : Finset ℕ) (i : Fin 2) (hi : (i : ℕ) ∉ F) :
    reportSensitivity (ι := fun _ => Fin 2) (κ := fun _ => Bool)
      operators (fun _ => id) F i input output =
        if 1 - (i : ℕ) ∈ F then 9 / 25 else 0 := by
  rw [reportSensitivity_eq_survival_sub]
  change survival (insert (i : ℕ) F) - survival F = _
  rw [survival_eq, survival_eq]
  fin_cases i
  · change 0 ∉ F at hi
    by_cases h : 1 ∈ F <;> norm_num [hi, h, Finset.mem_insert]
  · change 1 ∉ F at hi
    by_cases h : 0 ∈ F <;> norm_num [hi, h, Finset.mem_insert]

end QuantumTransport.PairedReports
