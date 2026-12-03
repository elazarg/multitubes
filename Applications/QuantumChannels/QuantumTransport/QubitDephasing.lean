/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import QuantumTransport.Instruments

import QuantumTransport.DensityState
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# Two incompatible qubit measurements

Forgetting the outcome of a projective measurement dephases a qubit in the measured basis.
The Pauli X and Z dephasing channels each fix a nonscalar observable. An observable fixed by
both is scalar.

## Main definitions

* `QuantumTransport.QubitDephasing.dephaseX` forgets a measurement in the Pauli X basis.
* `QuantumTransport.QubitDephasing.dephaseZ` forgets a measurement in the computational basis.

## Main results

* `QuantumTransport.QubitDephasing.fixed_iff_scalar` identifies the common fixed observables.
* `QuantumTransport.QubitDephasing.lax_iff_scalar` gives the same conclusion for two inequalities.
-/

@[expose] public section

namespace QuantumTransport.QubitDephasing

open Matrix Maths
open scoped CStarAlgebra ComplexOrder MatrixOrder Matrix.Norms.L2Operator

/-- The matrix algebra of a qubit. -/
abbrev QubitAlgebra := Matrix (Fin 2) (Fin 2) ℂ

/-- The total Heisenberg operation of two Kraus branches. -/
noncomputable def forgetTwo (p q : QubitAlgebra) : QubitAlgebra →CP QubitAlgebra where
  toLinearMap := (krausOperation p).toLinearMap + (krausOperation q).toLinearMap
  map_cstarMatrix_nonneg' _ _ hm :=
    add_nonneg ((krausOperation p).map_cstarMatrix_nonneg _ hm)
      ((krausOperation q).map_cstarMatrix_nonneg _ hm)

/-- Dephasing in the computational basis by its two orthogonal projections. -/
noncomputable def dephaseZ : Matrix (Fin 2) (Fin 2) ℂ →CP Matrix (Fin 2) (Fin 2) ℂ :=
  forgetTwo !![1, 0; 0, 0] !![0, 0; 0, 1]

/-- Dephasing in the Pauli X basis by its two orthogonal projections. -/
noncomputable def dephaseX : Matrix (Fin 2) (Fin 2) ℂ →CP Matrix (Fin 2) (Fin 2) ℂ :=
  forgetTwo !![1 / 2, 1 / 2; 1 / 2, 1 / 2] !![1 / 2, -1 / 2; -1 / 2, 1 / 2]

/-- Dephasing in Z keeps the two diagonal entries and erases the off-diagonal entries. -/
theorem dephaseZ_apply (a : QubitAlgebra) : dephaseZ a = !![a 0 0, 0; 0, a 1 1] := by
  change (star _ * a * _ + star _ * a * _ : QubitAlgebra) = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.star_eq_conjTranspose, conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-- Dephasing in X averages the diagonal entries and averages the off-diagonal entries. -/
theorem dephaseX_apply (a : QubitAlgebra) :
    dephaseX a = !![(a 0 0 + a 1 1) / 2, (a 0 1 + a 1 0) / 2;
      (a 0 1 + a 1 0) / 2, (a 0 0 + a 1 1) / 2] := by
  change (star _ * a * _ + star _ * a * _ : QubitAlgebra) = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.star_eq_conjTranspose, conjTranspose_apply, Matrix.mul_apply,
      Fin.sum_univ_two, map_ofNat] <;> ring

/-- The observables fixed by both dephasing channels are precisely the scalar matrices. -/
theorem fixed_iff_scalar (a : QubitAlgebra) :
    dephaseZ a = a ∧ dephaseX a = a ↔ ∃ c : ℂ, a = c • (1 : QubitAlgebra) := by
  constructor
  · rintro ⟨hz, hx⟩
    rw [dephaseZ_apply] at hz
    rw [dephaseX_apply] at hx
    have heq : a 0 0 = a 1 1 :=
      (congrFun (congrFun hx 0) 0).symm.trans (congrFun (congrFun hx 1) 1)
    refine ⟨a 0 0, ?_⟩
    conv_lhs => rw [← hz]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [heq]
  · rintro ⟨c, rfl⟩
    rw [dephaseZ_apply, dephaseX_apply]
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp

/-- The X channel fixes the nonscalar Pauli X observable. -/
theorem exists_nonscalar_fixed_dephaseX :
    ∃ a : QubitAlgebra, dephaseX a = a ∧ ¬ ∃ c : ℂ, a = c • (1 : QubitAlgebra) := by
  refine ⟨!![0, 1; 1, 0], ?_, ?_⟩
  · rw [dephaseX_apply]
    norm_num
  · rintro ⟨c, hc⟩
    simpa using congrFun (congrFun hc 0) 1

/-- The Z channel fixes the nonscalar projection onto the first coordinate. -/
theorem exists_nonscalar_fixed_dephaseZ :
    ∃ a : QubitAlgebra, dephaseZ a = a ∧ ¬ ∃ c : ℂ, a = c • (1 : QubitAlgebra) := by
  refine ⟨!![1, 0; 0, 0], ?_, ?_⟩
  · rw [dephaseZ_apply]
    rfl
  · rintro ⟨c, hc⟩
    have h₀ : (1 : ℂ) = c := by simpa using congrFun (congrFun hc 0) 0
    have h₁ : (0 : ℂ) = c := by simpa using congrFun (congrFun hc 1) 1
    exact one_ne_zero (h₀.trans h₁.symm)

/-- Both measurements preserve the trace when their outcome is forgotten. -/
theorem trace_dephase (a : QubitAlgebra) :
    (dephaseZ a).trace = a.trace ∧ (dephaseX a).trace = a.trace := by
  rw [dephaseZ_apply, dephaseX_apply]
  simp [Matrix.trace, Fin.sum_univ_two]

/-- An observable bounding its pullbacks under both dephasings is a scalar matrix. -/
theorem lax_iff_scalar (a : QubitAlgebra) :
    dephaseZ a ≤ a ∧ dephaseX a ≤ a ↔ ∃ c : ℂ, a = c • (1 : QubitAlgebra) := by
  rw [← fixed_iff_scalar]
  refine ⟨?_, fun ⟨hz, hx⟩ => ⟨hz.le, hx.le⟩⟩
  rintro ⟨hz, hx⟩
  let graph : EdgeGraph Unit Bool := ⟨fun _ => (), fun _ => ()⟩
  let channel : Bool → QubitAlgebra →CP QubitAlgebra := fun e => if e then dephaseX else dephaseZ
  have hstate : PreservesVertexStates graph (fun _ => QubitAlgebra) channel
      (fun _ => normalizedTraceState (I := Fin 2)) := by
    intro e x
    simp only [normalizedTraceState_toLinearMap_apply]
    cases e
    · rw [show channel false x = dephaseZ x from rfl, (trace_dephase x).1]
    · rw [show channel true x = dephaseX x from rfl, (trace_dephase x).2]
  have hlax : (cpPullback graph (fun _ => QubitAlgebra) channel).IsLaxSection (fun _ => a) := by
    rintro (_ | _)
    · exact hz
    · exact hx
  exact ⟨edge_eq_of_return_walk hstate hlax false .nil,
    edge_eq_of_return_walk hstate hlax true .nil⟩

end QuantumTransport.QubitDephasing
